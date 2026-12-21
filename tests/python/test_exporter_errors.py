"""Every way the tagged Fusion model can be wrong must stop the export with a
message that says what to fix. Nothing is written when any problem exists."""

import pytest

import framegen
from adsk import fusion
from fsae_export import fusion_adapter, tagging
from fsae_export.core import ExportError, export_text
from helpers import STAMP


def problems(fb, certificates=None):
    with pytest.raises(ExportError) as e:
        export_text(fusion_adapter.collect(fb.design), certificates, exported_at=STAMP)
    return "\n".join(e.value.problems)


def base():
    fb = framegen.FrameBuilder()
    tagging.set_vehicle(fb.design, "EV")
    return fb


def line(fb, a, b, sketch=None):
    sk = sketch or fb.sketches[0]
    return sk.addLine(fb.point(sk, a), fb.point(sk, b))


def tag(curves, **over):
    attrs = dict(member="T1", role="structural", material="steel", shape="round", od="25.4", wall="1.65")
    attrs.update(over)
    for c in curves:
        for k, v in attrs.items():
            if v is not None:
                c.attributes.add("fsae", k, v)


def test_minimal_valid_export():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    text, warnings = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert '"powertrain": "EV"' in text
    assert warnings == ['member "T1" start (node N1) is a free end: it touches no other tube',
                        'member "T1" end (node N2) is a free end: it touches no other tube']


def test_missing_powertrain():
    fb = framegen.FrameBuilder()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    assert "set attribute fsae.powertrain on the design" in problems(fb)


@pytest.mark.parametrize("name, value, expect", [
    ("powertrain", "Hybrid", "use IC or EV"),
    ("construction", "monocoque", "only tubeFrame is supported"),
    ("colour", "red", "fsae.colour is not part of the contract"),
])
def test_bad_design_attrs(name, value, expect):
    fb = base()
    fb.design.attributes.add("fsae", name, value)
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    assert expect in problems(fb)


def test_nothing_tagged():
    assert "no tube centrelines are tagged" in problems(base())


@pytest.mark.parametrize("over, expect", [
    (dict(role="mainhoop"), 'fsae.role is "mainhoop"'),
    (dict(material="titanium"), 'fsae.material is "titanium"'),
    (dict(shape="oval"), 'fsae.shape is "oval"'),
    (dict(od="25.4mm"), "fsae.od: '25.4mm' is not a plain decimal"),
    (dict(wall="-1"), "fsae.wall: '-1' is not a plain decimal"),
    (dict(member="main hoop"), 'member id "main hoop" must be 1-64 characters'),
    (dict(member="x" * 65), "must be 1-64 characters"),
    (dict(wall=None), "missing attribute fsae.wall"),
    (dict(rol="mainHoop"), "attribute fsae.rol is not allowed on a tube"),
    (dict(ref="wheel"), "has both fsae.member and fsae.ref"),
])
def test_bad_member_tags(over, expect):
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))], **over)
    assert expect in problems(fb)


def test_untagged_member_attribute_only():
    fb = base()
    line(fb, (0, 0, 0), (500, 0, 0)).attributes.add("fsae", "role", "structural")
    assert "neither fsae.member nor fsae.ref" in problems(fb)


def test_layout_bodies_are_left_to_the_layout_export():
    fb = base()
    body = fusion.BRepBody()
    fb.sketches[0].curves.append(body)
    for k, v in dict(layout="box", role="pedalBox", note="pedals").items():
        body.attributes.add("fsae", k, v)
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    text, _ = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert '"members"' in text and "pedalBox" not in text


def test_layout_tag_does_not_hide_a_member_tag():
    fb = base()
    body = fusion.BRepBody()
    fb.sketches[0].curves.append(body)
    tag([body], layout="box")
    tag([line(fb, (0, 0, 0), (500, 0, 0))], member="T2")
    assert "tagged fsae.member but it is a adsk::fusion::BRepBody" in problems(fb)


def test_tagged_body_instead_of_curve():
    fb = base()
    body = fusion.BRepBody()
    fb.sketches[0].curves.append(body)  # make it discoverable by findAttributes
    tag([body])
    tag([line(fb, (0, 0, 0), (500, 0, 0))], member="T2")
    assert "tagged fsae.member but it is a adsk::fusion::BRepBody" in problems(fb)


def test_sketch_outside_root_component():
    fb = base()
    sk = fb.design.addComponent("sub").addSketch("Elsewhere")
    tag([line(fb, (0, 0, 0), (500, 0, 0), sketch=sk)])
    assert "must be sketched in the root component" in problems(fb)


def test_inconsistent_member_attributes():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    tag([line(fb, (500, 0, 0), (900, 0, 0))], od="25.40", wall="2.4", role="mainHoop")
    msg = problems(fb)
    assert 'fsae.role differs between its curves ("structural" vs "mainHoop")' in msg
    assert "fsae.wall differs between its curves (1.65 vs 2.4)" in msg
    assert "fsae.od differs" not in msg  # 25.4 and 25.40 are the same length


def test_near_miss_endpoints():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    tag([line(fb, (500.2, 0, 0), (900, 0, 0))], member="T2")
    assert "are 0.2000 mm apart" in problems(fb)


def test_endpoints_within_merge_tolerance_are_merged():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    tag([line(fb, (500.0005, 0, 0), (500, 400, 0))], member="T2")
    text, _ = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert text.count('"id": "N') == 3


def test_chain_of_merges_wider_than_tolerance():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    tag([line(fb, (500.0009, 0, 0), (500, 400, 0))], member="T2")
    tag([line(fb, (500.0018, 0, 0), (500, -400, 0))], member="T3")
    assert "joined through a chain of nearly coincident points" in problems(fb)


def test_branching_member():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0)), line(fb, (500, 0, 0), (900, 0, 0)),
         line(fb, (500, 0, 0), (500, 400, 0))])
    assert 'member "T1": branches at node(s)' in problems(fb)


def test_closed_loop_member():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0)), line(fb, (500, 0, 0), (500, 400, 0)),
         line(fb, (500, 400, 0), (0, 0, 0))])
    assert 'member "T1": forms a closed loop' in problems(fb)


def test_disconnected_member():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0)), line(fb, (600, 0, 0), (900, 0, 0))])
    assert "separate pieces that do not connect" in problems(fb)


def test_zero_length_curve():
    fb = base()
    tag([line(fb, (0, 0, 0), (0, 0, 0.0004))])
    assert "starts and ends at node N1 (zero length or closed)" in problems(fb)


def test_kinked_member_is_rejected():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0)), line(fb, (500, 0, 0), (900, 300, 0))])
    msg = problems(fb)
    assert "kink of about 36.8699 degrees between segments 0 and 1" in msg


def test_section_out_of_range_names_units():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))], od="2.54", wall="0.165")
    assert 'members[0] ("T1").section: od 2.54 mm, wall 0.165 mm out of range' in problems(fb)


def test_wall_too_thick():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))], od="25", wall="12.5")
    assert "out of range" in problems(fb)


def test_coordinates_out_of_range():
    fb = base()
    tag([line(fb, (0, 0, 0), (20000, 0, 0))])
    assert "position out of range" in problems(fb)


def test_wheels_must_be_all_four():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    for pos in ("FL", "FR", "RL"):
        tagging.tag_wheel(fb.circle((0, 0, 0), (0, 1, 0), 228.6), pos, "177.8")
    assert "tag all four wheels or none (missing RR)" in problems(fb)


def test_duplicate_wheel_and_steering_tags():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    for pos in ("FL", "FL", "RL", "RR"):
        tagging.tag_wheel(fb.circle((0, 0, 0), (0, 1, 0), 228.6), pos, "177.8")
    tagging.tag_steering_wheel(fb.circle((0, 0, 0), (1, 0, 0), 130))
    tagging.tag_steering_wheel(fb.circle((0, 0, 0), (1, 0, 0), 130))
    msg = problems(fb)
    assert "2 circles are tagged fsae.wheel=FL" in msg
    assert "2 circles are tagged fsae.ref=steeringWheel" in msg


@pytest.mark.parametrize("attrs, expect", [
    ({"ref": "seat"}, 'fsae.ref is "seat"'),
    ({"ref": "wheel", "wheel": "FX", "width": "177.8"}, 'fsae.wheel is "FX"'),
    ({"ref": "wheel", "wheel": "FL"}, "missing attribute fsae.width"),
    ({"ref": "steeringWheel", "width": "1"}, "fsae.width is not allowed on a steeringWheel"),
])
def test_bad_ref_tags(attrs, expect):
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    c = fb.circle((0, 0, 0), (0, 1, 0), 228.6)
    for k, v in attrs.items():
        c.attributes.add("fsae", k, v)
    assert expect in problems(fb)


def test_ref_on_a_line():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    line(fb, (0, 0, 100), (100, 0, 100)).attributes.add("fsae", "ref", "steeringWheel")
    assert "must be on a sketch circle (got a line)" in problems(fb)


def test_wheel_radius_in_wrong_units():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    for pos in ("FL", "FR", "RL", "RR"):
        tagging.tag_wheel(fb.circle((0, 0, 0), (0, 1, 0), 22.86), pos, "177.8")
    assert "out of range" in problems(fb)


def test_orphan_attribute_is_a_warning_not_an_error():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    from adsk.core import Attribute, Attributes
    a = Attribute(Attributes(None), "fsae", "member", "GONE")
    a._orphan = True
    fb.design.orphans.append(a)
    _, warnings = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert warnings[0] == "ignored attribute on a deleted entity: member=GONE"


def test_design_attributes_not_returned_by_find_attributes():
    fb = base()
    fb.design.include_design_attrs_in_find = False
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    text, _ = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert '"powertrain": "EV"' in text


@pytest.mark.parametrize("cert, expect", [
    ({"rule": "F.8.8.2.a", "quantity": "peakG", "value": 38.2, "unit": "furlong", "source": "x"}, "is not one of"),
    ({"rule": "F.8.8.2.a", "quantity": "peakG", "value": "lots", "unit": "g", "source": "x"}, "is not a number"),
    ({"rule": "F.8.8.2.a", "quantity": "peakG", "value": 38.2, "unit": "g"}, "missing keys ['source']"),
    ({"rule": "F.8.8.2.a", "quantity": "peakG", "value": True, "unit": "g", "source": "x"}, "expected a number"),
    ({"rule": "F88", "quantity": "peakG", "value": 38.2, "unit": "g", "source": "x"}, "certificates[0]: invalid"),
    ({"rule": "F.8.8.2.a", "quantity": "peak G", "value": 38.2, "unit": "g", "source": "x"}, "certificates[0]: invalid"),
    ({"rule": "F.8.8.2.a", "quantity": "peakG", "value": 38.2, "unit": "g", "source": ""}, "certificates[0]: invalid"),
])
def test_bad_certificates(cert, expect):
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    assert expect in problems(fb, [cert])


def test_good_certificate_is_exact(lean):
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    certs = [{"rule": "F.8.8.2.a", "quantity": "peakDeceleration", "value": 38.2, "unit": "g",
              "source": "IAD report 2026 rev B", "subject": "attenuator"}]
    text, _ = export_text(fusion_adapter.collect(fb.design), certs, exported_at=STAMP)
    import json
    code, out, err = lean(text, canonical=True)
    assert code == 0, err
    assert json.loads(out)["certificates"][0]["value"] == "191/5"


def test_tagging_helpers_validate_before_writing():
    fb = base()
    c = line(fb, (0, 0, 0), (500, 0, 0))
    for bad in [dict(role="nope"), dict(od_mm="1e3"), dict(member="")]:
        args = dict(member="T1", role="structural", material="steel", shape="round", od_mm="25.4", wall_mm="1.65")
        args.update(bad)
        with pytest.raises(ValueError):
            tagging.tag_member([c], **args)
        assert c.attributes.itemsByGroup("fsae") == []
    tagging.tag_member([c], "T1", "structural", "steel", "round", 25.4, 1.65)
    assert {a.name: a.value for a in c.attributes.itemsByGroup("fsae")}["od"] == "25.4"
    tagging.tag_member([c], "T9", "mainHoop", "steel", "round", "25.4", "2.4")  # retag replaces
    assert {a.name: a.value for a in c.attributes.itemsByGroup("fsae")}["member"] == "T9"


# ---------------------------------------------------------------- driver template (F.5.6.5)

def template_circles(fb, parts=("hip", "shoulder", "head"), y=0.0, radius=None, normal=(0, 1, 0)):
    from fsae_export import contract as C, drawing
    centres = drawing.driver_template_centres((487.5, 200.0), 40.0, 15.0, y)
    out = {}
    for p in parts:
        c = fb.circle(centres[p], normal, radius or float(C.TEMPLATE_RADII[p]))
        tagging.tag_driver_template(c, p)
        out[p] = c
    return centres, out


def test_driver_template_is_exported():
    import json
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    centres, _ = template_circles(fb, y=12.5)
    text, _ = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    t = json.loads(text)["driverTemplate"]
    for p in ("hip", "shoulder", "head"):
        assert [t[p][k] for k in "xyz"] == pytest.approx(centres[p], abs=1e-6)


def test_no_template_is_fine():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    text, _ = export_text(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert "driverTemplate" not in text


@pytest.mark.parametrize("kw, expect", [
    (dict(parts=("hip", "shoulder")), "driver template: 0 circles are tagged fsae.part=head"),
    (dict(parts=("hip", "hip", "shoulder", "head")), "driver template: 2 circles are tagged fsae.part=hip"),
    (dict(radius=101.0, parts=("hip",)), "the driver template's hip circle must have radius 100 mm"),
    (dict(normal=(1, 0, 0)), "must be drawn in a side-view plane (normal along y)"),
    (dict(normal=(0, 1, 1e-6)), "must be drawn in a side-view plane (normal along y)"),
])
def test_bad_driver_template(kw, expect):
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    template_circles(fb, **kw)
    assert expect in problems(fb)


def test_driver_template_circles_in_different_planes():
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    from fsae_export import contract as C
    template_circles(fb, parts=("hip", "shoulder"))
    c = fb.circle((100.0, 5.0, 846.0), (0, 1, 0), float(C.TEMPLATE_RADII["head"]))
    tagging.tag_driver_template(c, "head")
    assert "driver template: its circles must share one side-view plane" in problems(fb)


@pytest.mark.parametrize("attrs, expect", [
    ({"ref": "driverTemplate"}, "missing attribute fsae.part"),
    ({"ref": "driverTemplate", "part": "neck"}, 'fsae.part is "neck"'),
])
def test_bad_driver_template_tags(attrs, expect):
    fb = base()
    tag([line(fb, (0, 0, 0), (500, 0, 0))])
    c = fb.circle((0, 0, 500), (0, 1, 0), 100)
    for k, v in attrs.items():
        c.attributes.add("fsae", k, v)
    assert expect in problems(fb)


def test_tag_driver_template_rejects_unknown_part():
    fb = base()
    c = fb.circle((0, 0, 500), (0, 1, 0), 100)
    with pytest.raises(tagging.TagError):
        tagging.tag_driver_template(c, "neck")
    assert c.attributes.itemsByGroup("fsae") == []
