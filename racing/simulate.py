"""Closed-lap performance evaluation. Run with python -m racing.simulate."""
import argparse
import csv
import hashlib
import json
import math
import sys
import xml.etree.ElementTree as ET
from pathlib import Path
import numpy as np
from .reference import load_reference, vehicle_xml

def track_data(path, step):
    root = ET.parse(path).getroot()
    if root.get("type") != "closed":
        raise ValueError("Only closed tracks are supported")
    data = root.find("data")
    length = float(root.findtext("header/track_length"))
    def numbers(tag):
        return np.fromstring(data.findtext(tag), sep=",")
    old = numbers("arclength")
    n = math.ceil(length/step)
    s = np.linspace(0,length,n,endpoint=False)
    def interp(tag):
        return np.interp(s,old,numbers(tag),period=length)
    return length,s,interp("yaw_dot"),interp("centerline/x"),interp("centerline/y")

def quasi_steady(p, track, step):
    """Conservative fixed-centerline speed-envelope approximation, not Fastest-lap.

    Tire friction circle, rear-wheel drive traction, longitudinal load transfer,
    aerodynamic drag, rolling loss, ideal torque-limited and power-limited drive,
    and fixed brake bias. No transient tire, lateral load transfer, gear changes,
    or detailed suspension dynamics. Forward/backward passes enforce periodic speed.
    """
    L,s,k,x,y=track_data(track,step)
    ds=L/len(s); m=p["mass_kg"]; g=9.81; mu=p["tire_mu"]; h=p["cg_mm"][2]/1000
    wb=p["wheelbase_m"]; rear=p["rear_weight_fraction"]; r=p["wheel_radius_m"]
    power=p["wheel_power_kw"]*1000
    drive_cap=p["engine_peak_torque_nm"]*p["ideal_total_drive_ratio"]*p["drivetrain_efficiency"]/r
    beta=p["front_brake_bias"]; brake_cap=2*p["unbiased_brake_torque_per_wheel_nm"]/r
    rho=p["air_density_kg_m3"]; drag=p["drag_area_m2"]; crr=p["rolling_resistance"]
    # Use constant mu and no downforce for this reference proxy.
    if p["downforce_area_m2"] != 0: raise ValueError("QSS backend only supports zero downforce")
    from scipy.optimize import brentq
    vtop=brentq(lambda v:min(drive_cap,power/max(v,0.1))-(0.5*rho*drag*v*v+crr*m*g),0.1,100)
    v2=np.minimum(vtop**2,mu*g/np.maximum(abs(k),1e-10))
    def limits(vsq,curv,brake=False):
        v=math.sqrt(max(vsq,0)); fy=m*vsq*abs(curv); resist=0.5*rho*drag*vsq+crr*m*g
        # Bisection on acceleration magnitude; combined tire capacity depends on load transfer.
        lo,hi=0.,mu*g+resist/m
        for _ in range(24):
            a=(lo+hi)/2
            fz_r=m*g*rear+(-1 if brake else 1)*m*a*h/wb
            fz_f=m*g-fz_r
            fx_r=math.sqrt(max(0,(mu*max(fz_r,0))**2-(fy*rear)**2))
            fx_f=math.sqrt(max(0,(mu*max(fz_f,0))**2-(fy*(1-rear))**2))
            if brake:
                available=min(brake_cap,fx_f/beta,fx_r/(1-beta))
                feasible=m*a <= available+resist and fy*rear <= mu*fz_r and fy*(1-rear) <= mu*fz_f
            else:
                available=min(drive_cap,power/max(v,0.1),fx_r)
                feasible=m*a+resist<=available and fy*rear <= mu*fz_r and fy*(1-rear)<=mu*fz_f
            if feasible:lo=a
            else:hi=a
        return lo
    for iteration in range(100):
        old=v2.copy()
        for i in range(len(s)):
            j=(i+1)%len(s); curv=max(abs(k[i]),abs(k[j]))
            v2[j]=min(v2[j],v2[i]+2*ds*limits(v2[i],curv))
        for i in range(len(s)-1,-1,-1):
            j=(i+1)%len(s); curv=max(abs(k[i]),abs(k[j]))
            v2[i]=min(v2[i],v2[j]+2*ds*limits(v2[j],curv,True))
        if np.max(abs(v2-old))<1e-6:break
    else:raise RuntimeError("Speed envelope did not converge")
    speed=np.sqrt(v2)
    t=float(np.sum(2*ds/(speed+np.roll(speed,-1))))
    return {"backend":"fsaegym-qss","lap_time_s":t,"track_length_m":L,
            "max_speed_kmh":float(max(speed)*3.6),"min_speed_kmh":float(min(speed)*3.6),
            "average_speed_kmh":L/t*3.6,"mesh_points":len(s),"iterations":iteration+1,
            "profile":dict(s_m=s.tolist(),speed_mps=speed.tolist(),x_m=x.tolist(),y_m=y.tolist())}

def fastest(p, track, step, xml_path, module_path):
    if module_path:sys.path.insert(0,str(module_path))
    import fastest_lap as fl
    fl.create_vehicle_from_xml("fsae",str(xml_path.resolve()))
    fl.create_track_from_xml("circuit",str(Path(track).resolve()))
    length=float(fl.track_download_length("circuit"))
    s=np.linspace(0,length,math.ceil(length/step),endpoint=False)
    # The upstream adapter reports the full default outputs, including scalar 'laptime'.
    # Hold brake balance and boost fixed to the XML values. Steering limited by the reference.
    steer=math.radians(p["steer_limit_deg"])
    options=f"""<options><output_variables><prefix>fsae-run/</prefix></output_variables>
      <print_level>4</print_level><closed_simulation>true</closed_simulation>
      <control_variables>
        <chassis.brake-bias optimal_control_type="dont optimize"/>
        <rear-axle.boost optimal_control_type="dont optimize"/>
      </control_variables>
      <variable_bounds><front-axle.steering-angle><lower>{-steer}</lower><upper>{steer}</upper></front-axle.steering-angle></variable_bounds>
      </options>"""
    # Control names vary across upstream versions; resolve them from the API.
    _,_,controls,_=fl.vehicle_type_get_names(fl.variable_type("fsae"))
    opts=ET.fromstring(options)
    cv=opts.find("control_variables")
    for child in list(cv):cv.remove(child)
    for name in controls:
        if ("brake" in name.lower() and "bias" in name.lower()) or "boost" in name.lower():
            ET.SubElement(cv,name,optimal_control_type="dont optimize")
    vb=opts.find("variable_bounds")
    steering=next((c for c in controls if "steering" in c.lower()),None)
    if steering is None:raise RuntimeError("Fastest-lap model exposes no steering control")
    vb[0].tag=steering
    # The stock F1 model assumes >=50 km/h. Do not impose that on a tight
    # Formula SAE track. Keep the positive 3 m/s floor for constant-power model.
    lower_speed = ET.SubElement(vb,"chassis.velocity.x")
    ET.SubElement(lower_speed,"lower").text="3.0"
    prefix,_=fl.optimal_laptime("fsae","circuit",s,ET.tostring(opts,encoding="unicode"))
    t=float(fl.download_scalar(prefix+"laptime"))
    ux=np.asarray(fl.download_vector(prefix+"chassis.velocity.x"))
    uy=np.asarray(fl.download_vector(prefix+"chassis.velocity.y"))
    speed=np.hypot(ux,uy)
    x=fl.download_vector(prefix+"chassis.position.x")
    y=fl.download_vector(prefix+"chassis.position.y")
    if not math.isfinite(t) or t <= 0 or len(speed)!=len(s) or not np.all(np.isfinite(speed)):
        raise RuntimeError("Invalid Fastest-lap result")
    return {"backend":"fastest-lap-f1-3dof","lap_time_s":t,"track_length_m":length,
            "max_speed_kmh":float(max(speed)*3.6),"min_speed_kmh":float(min(speed)*3.6),
            "average_speed_kmh":length/t*3.6,"mesh_points":len(s),
            "profile":dict(s_m=s.tolist(),speed_mps=speed.tolist(),x_m=list(x),y_m=list(y))}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--track",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--backend",choices=("qss","fastest-lap"),default="fastest-lap")
    ap.add_argument("--step-m",type=float,default=4)
    ap.add_argument("--fastest-module",type=Path)
    args=ap.parse_args()
    if not math.isfinite(args.step_m) or args.step_m<=0:ap.error("step-m must be positive")
    p=load_reference()
    args.out.mkdir(parents=True,exist_ok=True)
    (args.out/"vehicle.json").write_text(json.dumps(p,indent=2)+"\n")
    xp=args.out/"vehicle.xml"; vehicle_xml(p).write(xp,encoding="utf-8",xml_declaration=True)
    result=(quasi_steady(p,args.track,args.step_m) if args.backend=="qss" else
            fastest(p,args.track,args.step_m,xp,args.fastest_module))
    profile=result.pop("profile")
    result.update(track=args.track.name,track_sha256=hashlib.sha256(args.track.read_bytes()).hexdigest(),
                  step_m=args.step_m,model_status=p["model_status"])
    (args.out/"result.json").write_text(json.dumps(result,indent=2)+"\n")
    with (args.out/"profile.csv").open("w",newline="") as f:
        writer=csv.writer(f);writer.writerow(profile);writer.writerows(zip(*profile.values()))
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
