"""Convert the committed FSAEGym reference car to numerical simulation inputs."""
import csv
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def load_reference():
    # These scripts are trusted, repository-owned reference-car calculations.
    frame_dir = ROOT / "examples/car-frame"
    sys.path.insert(0, str(frame_dir))
    try:
        import mass as M
        import brakes as B
    finally:
        sys.path.remove(str(frame_dir))
    items = M.items() + [("driver", *M.DRIVER)]
    mass, cg, rear = M.summary(items)
    # Wheel/unsprung masses are aggregated by axle by mass.py. Reconstruct their
    # lateral positions for the point-mass inertia estimate.
    points = []
    for name, m, p in items:
        cat = name.rsplit(" (", 1)[0]
        if (cat in M.CORNERS or cat == "rod ends and spherical bearings") and name.endswith((" (front)", " (rear)")):
            for c in ("FL", "FR") if name.endswith(" (front)") else ("RL", "RR"):
                points.append((m/2, M.W[c]))
        else:
            points.append((m, p))
    I = [sum(m * sum(((p[k] - cg[k]) / 1000)**2 for k in range(3) if k != i)
             for m, p in points) for i in range(3)]
    with (ROOT/"inputs/engines.csv").open() as f:
        engines = {r["item"]:r for r in csv.DictReader(f)}
    selected = next(r for r in M.PARTS if r["category"] == "engine")
    engine = engines[selected["item"]]
    with (ROOT/"inputs/estimates_design.csv").open() as f:
        estimates = {r["id"]:r["value"] for r in csv.DictReader(f)}
    # Constant power proxy (wheel power after an assumed 90% efficiency).
    peak_power = float(engine["restricted_power_kw"])
    peak_torque = float(engine["restricted_torque_nm"])
    lock = B.lock()
    # Full pedal, before front/rear bias; Fastest-lap multiplies per-wheel torque
    # by the bias in axle_car_3dof.hpp.
    brake_torque = (B.DRIVER_FORCE*B.PEDAL_RATIO / B.MC_AREA
                    *2*B.MU_PAD*B.PISTON_AREA*B.R_EFF/1000)
    return {
        "name":"FSAEGym US$20k IC reference",
        "model_status":"uncalibrated simulation proxy",
        "mass_kg":mass, "mass_without_driver_kg":mass-M.DRIVER[0],
        "driver_mass_kg":M.DRIVER[0], "cg_mm":list(cg),
        "rear_weight_fraction":rear,
        "front_axle_from_cg_m":(M.W["FL"][0]-cg[0])/1000,
        "rear_axle_from_cg_m":(M.W["RL"][0]-cg[0])/1000,
        "wheelbase_m":(M.W["FL"][0]-M.W["RL"][0])/1000,
        "front_track_m":(M.W["FL"][1]-M.W["FR"][1])/1000,
        "rear_track_m":(M.W["RL"][1]-M.W["RR"][1])/1000,
        "wheel_radius_m":M.LAY["wheels"]["FL"]["radius"]/1000,
        "tire_width_m":M.LAY["wheels"]["FL"]["width"]/1000,
        "inertia_diagonal_kgm2":I,
        "engine":engine["item"], "engine_peak_power_kw":peak_power,
        "engine_peak_torque_nm":peak_torque,
        "drivetrain_efficiency":0.90, "wheel_power_kw":0.90*peak_power,
        "tire_mu":float(estimates["E-MU"]),
        "front_brake_bias":lock["bias"],
        "unbiased_brake_torque_per_wheel_nm":brake_torque,
        "steer_limit_deg":float(estimates["E-STEER"]),
        "air_density_kg_m3":1.2, "drag_area_m2":0.80, "downforce_area_m2":0.0,
        "rolling_resistance":0.015,
        "ideal_total_drive_ratio":10.5,
        "front_roll_balance":0.50, "differential_stiffness_nm_s_rad":10.0,
        "tire_peak_slip_ratio":0.10, "tire_peak_slip_angle_deg":8.0,
        "tire_reference_loads_n":[400,1200],
        "tire_shape_factor":1.9,
        "sources":{
          "geometry":"examples/car-layout/layout.json; wheel centers, radius and width",
          "mass_and_cg":"examples/car-frame/mass.py; BOM and tube lengths with existing tagged estimates",
          "inertia":"point-mass estimate using mass.py item centers; no component self-inertia; axle masses split across wheels; Fastest-lap uses only diagonal Izz and centers CG laterally",
          "powertrain":"inputs/engines.csv, selected engine from parts_list.csv; estimated restricted peak figures",
          "tire_mu":"inputs/estimates_design.csv E-MU; no tire test data",
          "brakes":"examples/car-frame/brakes.py; existing 500 N pedal / caliper assumptions",
          "steering":"inputs/estimates_design.csv E-STEER",
          "assumptions":"90% drivetrain efficiency, 0.80 m2 CdA, no downforce (repository E-AERO), 0.015 Crr, 10.5 overall ratio proxy, 50% roll balance, 10 Nm s/rad differential stiffness; synthetic Pacejka slip and load reference values, constant mu, diagonal inertia"
        }
    }

def vehicle_xml(p):
    """Minimal complete f1-3dof XML. Not a calibrated Formula SAE model."""
    r = ET.Element("vehicle", type="f1-3dof")
    def put(path, value):
        node = r
        for tag in path.split("/"):
            child = node.find(tag)
            if child is None:
                child = ET.SubElement(node, tag)
            node = child
        node.text = str(value)
    for ax in ("front", "rear"):
        name = ax+"-axle"
        if ax == "front":
            ET.SubElement(r,name,model="axle-car")
        put(name+"/track",p[ax+"_track_m"])
        put(name+"/inertia",0)
        put(name+"/smooth_throttle_coeff",1e-5)
        put(name+"/brakes/max_torque",p["unbiased_brake_torque_per_wheel_nm"])
    put("rear-axle/differential_stiffness",p["differential_stiffness_nm_s_rad"])
    put("rear-axle/engine/maximum-power",p["wheel_power_kw"])
    put("rear-axle/boost/maximum-power",0)
    put("chassis/mass",p["mass_kg"])
    for i,a in enumerate("xyz"):
        for j,b in enumerate("xyz"):
            put("chassis/inertia/I"+a+b,p["inertia_diagonal_kgm2"][i] if i==j else 0)
    for name,val in {"rho":p["air_density_kg_m3"],"area":1,"cd":p["drag_area_m2"],"cl":p["downforce_area_m2"]}.items():
        put("chassis/aerodynamics/"+name,val)
    # Fastest-lap convention: z is positive down, origin on ground at CG projection.
    for name, vector in {
        "com":(0,0,-p["cg_mm"][2]/1000),
        "front_axle":(p["front_axle_from_cg_m"],0,-p["wheel_radius_m"]),
        "rear_axle":(p["rear_axle_from_cg_m"],0,-p["wheel_radius_m"]),
        "pressure_center":(0,0,-p["cg_mm"][2]/1000)}.items():
        for a,v in zip("xyz",vector):put(f"chassis/{name}/{a}",v)
    put("chassis/brake_bias",p["front_brake_bias"])
    put("chassis/roll_balance_coefficient",p["front_roll_balance"])
    put("chassis/Fz_max_ref2",1)
    for ax in ("front","rear"):
        name = ax+"-tire"
        ET.SubElement(r,name,model="tire-pacejka-simple",type="normal")
        for k,v in {"radius":p["wheel_radius_m"],"radial-stiffness":0,"radial-damping":0,
            "Fz-max-ref2":1,"reference-load-1":p["tire_reference_loads_n"][0],
            "reference-load-2":p["tire_reference_loads_n"][1],
            "mu-x-max-1":p["tire_mu"],"mu-x-max-2":p["tire_mu"],
            "mu-y-max-1":p["tire_mu"],"mu-y-max-2":p["tire_mu"],
            "kappa-max-1":p["tire_peak_slip_ratio"],"kappa-max-2":p["tire_peak_slip_ratio"],
            "lambda-max-1":p["tire_peak_slip_angle_deg"],"lambda-max-2":p["tire_peak_slip_angle_deg"],
            "Qx":p["tire_shape_factor"],"Qy":p["tire_shape_factor"]}.items():
            put(name+"/"+k,v)
    ET.indent(r)
    return ET.ElementTree(r)
