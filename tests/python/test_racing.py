"""Smoke and numerical regression tests for the experimental racing package."""
import math
import xml.etree.ElementTree as ET
import pytest
np = pytest.importorskip("numpy")
pytest.importorskip("scipy")
from racing.reference import load_reference, vehicle_xml
from racing.simulate import quasi_steady

@pytest.fixture
def circle(tmp_path):
    rad=25
    n=360
    L=2*math.pi*rad
    a=np.linspace(0,2*math.pi,n,endpoint=False)
    root=ET.Element("circuit",type="closed")
    ET.SubElement(ET.SubElement(root,"header"),"track_length").text=str(L)
    d=ET.SubElement(root,"data")
    c=ET.SubElement(d,"centerline")
    for parent,tag,values in [(d,"arclength",rad*a),(d,"yaw_dot",np.full(n,1/rad)),(c,"x",rad*np.cos(a)),(c,"y",rad*np.sin(a))]:
        ET.SubElement(parent,tag).text=", ".join(map(str,values))
    path=tmp_path/"circle.xml"
    ET.ElementTree(root).write(path)
    return path

def test_reference_geometry_and_mass():
    p=load_reference()
    assert p["mass_kg"] == pytest.approx(328.6235961)
    assert p["mass_without_driver_kg"]+p["driver_mass_kg"]==pytest.approx(p["mass_kg"])
    assert p["wheelbase_m"]==pytest.approx(1.89)
    assert p["front_axle_from_cg_m"]-p["rear_axle_from_cg_m"]==pytest.approx(p["wheelbase_m"])
    assert p["rear_weight_fraction"]==pytest.approx(p["front_axle_from_cg_m"]/p["wheelbase_m"])
    assert p["wheel_power_kw"]==pytest.approx(55.8)
    assert 0 < p["front_brake_bias"] < 1

def test_xml_maps_reference_and_removes_f1_boost():
    p=load_reference()
    root=vehicle_xml(p).getroot()
    assert root.attrib["type"]=="f1-3dof"
    assert float(root.findtext("chassis/mass"))==p["mass_kg"]
    assert float(root.findtext("rear-axle/boost/maximum-power"))==0
    assert float(root.findtext("chassis/aerodynamics/cl"))==0
    assert float(root.findtext("rear-axle/engine/maximum-power"))==p["wheel_power_kw"]
    assert float(root.findtext("front-tire/radius"))==p["wheel_radius_m"]

def test_circle_and_grip_sensitivity(circle):
    p=load_reference()
    a=quasi_steady(p,circle,2)
    expected=2*math.pi*25/math.sqrt(p["tire_mu"]*9.81*25)
    assert a["lap_time_s"]==pytest.approx(expected,rel=1e-4)
    b=quasi_steady(dict(p,tire_mu=1.1),circle,2)
    assert b["lap_time_s"]>a["lap_time_s"]
    assert a["max_speed_kmh"]>=a["min_speed_kmh"]>0
