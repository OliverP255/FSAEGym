import Chassis.Design
import Chassis.Exact.Interval

/-!
# Tube section properties (F.3.4.1)

Second moment of area and cross-section area of a tube, enclosed in rational
intervals (round tubes involve π). Square tubes are exact. For a square tube
the second moment is the same about every centroidal axis, so "about the weakest
axis" (F.1.16) needs no extra care.
-/

namespace Chassis

namespace Section

/-- Inside diameter (round) or inside width (square). -/
def inner (s : Section) : Rat := s.od - 2 * s.wall

/-- od⁴ − id⁴. -/
def quartic (s : Section) : Rat := s.od ^ 4 - s.inner ^ 4

/-- od² − id². -/
def quadratic (s : Section) : Rat := s.od ^ 2 - s.inner ^ 2

/-- Second moment of area (mm⁴): π(od⁴ − id⁴)/64 round, (od⁴ − id⁴)/12 square. -/
def secondMoment (s : Section) : Interval :=
  match s.shape with
  | .round => Interval.scale (s.quartic / 64) Interval.pi
  | .square => Interval.exact (s.quartic / 12)

/-- Cross-section area (mm²): π(od² − id²)/4 round, od² − id² square. -/
def area (s : Section) : Interval :=
  match s.shape with
  | .round => Interval.scale (s.quadratic / 4) Interval.pi
  | .square => Interval.exact s.quadratic

end Section

/-- Steel tube sizes of F.3.4.1. -/
inductive Size where
  | A | B | C | D
  deriving DecidableEq, Repr, Inhabited

namespace Size

/-- Minimum second moment of area (mm⁴). -/
def minI : Size → Rat
  | .A => 11320 | .B => 8509 | .C => 6695 | .D => 18015

/-- Minimum cross-section area (mm²). -/
def minArea : Size → Rat
  | .A => 173 | .B => 114 | .C => 91 | .D => 126

/-- Minimum outside diameter or square width (mm). -/
def minOD : Size → Rat
  | .A => 25 | .B => 25 | .C => 25 | .D => 35

/-- Minimum wall thickness (mm). -/
def minWall : Size → Rat
  | .A => 2 | .B => 6 / 5 | .C => 6 / 5 | .D => 6 / 5

def toString : Size → String
  | .A => "A" | .B => "B" | .C => "C" | .D => "D"

end Size

/-- F.3.4.1: "A tube must have all four minimum requirements for each Size specified". -/
def meetsSizeTri (s : Section) (z : Size) : Tri :=
  ((s.secondMoment.geTri z.minI).and (s.area.geTri z.minArea)).and
    ((Tri.ofBool (decide (z.minOD ≤ s.od))).and (Tri.ofBool (decide (z.minWall ≤ s.wall))))

/-- F.3.2.1 table: required steel size for each row. -/
def f321Size : Char → Option Size
  | 'a' => some .B | 'b' => some .C | 'c' => some .A | 'd' => some .B | 'e' => some .B
  | 'f' => some .D | 'g' => some .A | 'h' => some .B | 'i' => some .C | 'j' => some .B
  | 'k' => some .A | 'l' => some .C | 'm' => some .B | 'n' => some .C | 'o' => some .C
  | _ => none

/-- F.3.2.1 table: is aluminium tubing permitted for the row? -/
def f321Aluminum : Char → Bool
  | 'g' | 'h' | 'k' => false
  | _ => true

end Chassis
