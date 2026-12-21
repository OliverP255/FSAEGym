import Lean.Data.Json
import Chassis.Design

/-!
# Canonical printing

Prints a parsed design back out in the `design.json` shape, but with every
number as an exact rational string (`"127/5"`), so tests can compare what Lean
parsed against what the exporter meant, with no floating point in between.
-/

open Lean

namespace Chassis.Canonical

def rat (q : Rat) : Json := Json.str (toString q)

def vec (v : Vec3) : Json := Json.mkObj [("x", rat v.x), ("y", rat v.y), ("z", rat v.z)]

abbrev Fields := List (String × Json)

def str (s : String) : Json := Json.str s

def segment (d : Design) : Segment → Json
  | .line a b => Json.mkObj ([("kind", str "line"), ("from", str (d.nodeName a)),
      ("to", str (d.nodeName b))] : Fields)
  | .arc a v b => Json.mkObj ([("kind", str "arc"), ("from", str (d.nodeName a)), ("via", vec v),
      ("to", str (d.nodeName b))] : Fields)

def member (d : Design) (m : Member) : Json :=
  Json.mkObj ([("id", str m.id), ("role", str m.role.toString),
    ("material", str m.material.toString),
    ("section", Json.mkObj ([("shape", str m.profile.shape.toString), ("od", rat m.profile.od),
      ("wall", rat m.profile.wall)] : Fields)),
    ("segments", Json.arr (m.segments.map (segment d)).toArray),
    ("sourceIds", Json.arr (m.sourceIds.map str).toArray)] : Fields)

def wheel (w : Wheel) : Json :=
  Json.mkObj ([("position", str w.position.toString), ("center", vec w.center),
    ("axis", vec w.axis), ("radius", rat w.radius), ("width", rat w.width)] : Fields)

def certificate (c : Certificate) : Json :=
  Json.mkObj (([("rule", str c.rule), ("quantity", str c.quantity), ("value", rat c.value),
    ("unit", str c.unit.toString), ("source", str c.source)] : Fields) ++
    (match c.subject with | some s => [("subject", str s)] | none => []))

def node (n : Node) : Json :=
  Json.mkObj ([("id", str n.id), ("x", rat n.pos.x), ("y", rat n.pos.y), ("z", rat n.pos.z)] : Fields)

def design (d : Design) : Json :=
  Json.mkObj (([
    ("format", str "fsae-chassis-design-canonical"),
    ("formatVersion", Json.num 1),
    ("source", Json.mkObj ([("tool", str d.source.tool), ("document", str d.source.document),
      ("exporter", str d.source.exporter), ("exportedAt", str d.source.exportedAt)] : Fields)),
    ("vehicle", Json.mkObj ([("powertrain", str d.vehicle.powertrain.toString),
      ("construction", str d.vehicle.construction.toString)] : Fields)),
    ("nodes", Json.arr (d.nodes.map node).toArray),
    ("members", Json.arr (d.members.map (member d)).toArray),
    ("wheels", Json.arr (d.wheels.map wheel).toArray),
    ("certificates", Json.arr (d.certificates.map certificate).toArray)] : Fields) ++
    (match d.steeringWheel with
     | some s => [("steeringWheel", Json.mkObj ([("center", vec s.center), ("normal", vec s.normal),
         ("outerRadius", rat s.outerRadius)] : Fields))]
     | none => []) ++
    (match d.driverTemplate with
     | some t => [("driverTemplate", Json.mkObj ([("hip", vec t.hip), ("shoulder", vec t.shoulder),
         ("head", vec t.head)] : Fields))]
     | none => []))

end Chassis.Canonical
