import Fsae.Exact.Fixed
import Fsae.Vec3

/-!
# Where a car on springs and tyres rolls over

Seen along the car, tilted by `θ`, with the downhill side at +y. The body leans downhill by the angle of sine `s`. On each axle the
uphill tyre carries the part `x` of the axle's load and the downhill one the rest, each with side force in the same proportion. That
settles everything else: the wheels' travels from the springs, the anti-roll bar, the links and the stops; the tyres' squash and
sideways give; so the place of the CG, and the moment of the weight and the tyres about the ground.

The car **stands** at `θ` when there is such a lean at which

* `off`: neither uphill tyre is pressed any harder than its part `x` says, and
* `mom`: the moment still turns the car back uphill.

Between level and that lean the moment changes sign, so the car has come to rest before it. When there is no such lean, at every lean
the weight turns the car over: it **rolls**. The checker proves either with intervals. `FsaeProofs/Rules/Tilt.lean` has the statement.
-/

namespace Fsae
namespace Tilt

/-- What one axle brings, in mm and N. `a`: from the CG across to the downhill wheel. `load`: the axle's weight. `unsprung`: one
wheel's. `kw`, `kb`: wheel rate, and the anti-roll bar's force for each mm between the wheels. `jLo`, `jHi`: sideways movement of a
wheel for each mm of its travel, `2 rc / track`. Stops: droop and bump travel, downhill and uphill. -/
structure Axle where
  track : Rat
  a : Rat
  load : Rat
  unsprung : Rat
  kw : Rat
  kb : Rat
  jLo : Rat
  jHi : Rat
  droopD : Rat
  bumpD : Rat
  droopU : Rat
  bumpU : Rat
  deriving Repr, Inhabited, DecidableEq

/-- `h`: the CG's height. `kt`, `kl`: a tyre's vertical and lateral stiffness. `pLo`, `pHi`: how far, at 60°, the centre
of a tyre's load is downhill of the middle of its contact patch. `wf`: the front axle's part of the weight. -/
structure Car where
  front : Axle
  rear : Axle
  wf : Rat
  h : Rat
  kt : Rat
  kl : Rat
  pLo : Rat
  pHi : Rat
  deriving Repr, Inhabited, DecidableEq

namespace Axle
/-- Load of each tyre on level ground. -/
def restD (A : Axle) : Rat := A.load * (A.track - A.a) / A.track
def restU (A : Axle) : Rat := A.load * A.a / A.track
/-- Each spring's squash on level ground. -/
def sagD (A : Axle) : Rat := (A.restD - A.unsprung) / A.kw
def sagU (A : Axle) : Rat := (A.restU - A.unsprung) / A.kw

/-- What the proofs need of the numbers. -/
def Good (A : Axle) : Prop := 0 < A.track ∧ 0 < A.a ∧ A.a < A.track ∧ 0 < A.load ∧ 0 < A.kw ∧ 0 ≤ A.kb ∧ A.jLo ≤ A.jHi ∧
  0 ≤ A.droopD ∧ 0 ≤ A.bumpD ∧ 0 ≤ A.droopU ∧ 0 ≤ A.bumpU
instance (A : Axle) : Decidable A.Good := by unfold Good; infer_instance
end Axle

def Car.Good (C : Car) : Prop := C.front.Good ∧ C.rear.Good ∧ 0 ≤ C.wf ∧ C.wf ≤ 1 ∧ 0 < C.kt ∧ 0 < C.kl ∧ C.pLo ≤ C.pHi
instance (C : Car) : Decidable C.Good := by unfold Car.Good; infer_instance

/-- `c`, `sn`: cosine and sine of the tilt. `s`, `cs`: sine and cosine of the lean. `td`, `tu`: travel of the downhill and uphill
wheel, up being positive. -/
inductive V where
  | c | sn | s | cs | x | td | tu | j | p
  | track | a | load | unsprung | restD | restU | h | ikt | ikl | nu
  deriving DecidableEq

section
open V
private abbrev F := Fm V
/-- Force along each wheel's travel that the spring and the bar must hold. -/
def qd : F := ((1 - x) * load - unsprung) * (c * (cs - j * s) - sn * (j * cs + s))
def qu : F := (x * load - unsprung) * (c * (cs + j * s) + sn * (j * cs - s))
/-- How much further the downhill tyre is squashed than at rest. -/
def squash : F := ((1 - x) * load * c - restD) * ikt
/-- Height of the uphill wheel above the lowest place where its tyre carries no more than `x` of the load. -/
def off : F := (tu - td) * cs + (track + j * (td + tu)) * s - squash - (restU - x * load * c) * ikt
/-- The body's place: of the point that was on the ground under the CG. -/
def bodyY : F := a + (1 - x) * load * sn * ikl - (a + j * td) * cs - td * s
def bodyZ : F := (a + j * td) * s - squash - td * cs
/-- How far the two wheels, together, have moved from their places on the body. -/
def wheelsY : F := j * (td - tu) * cs + (td + tu) * s
def wheelsZ : F := (td + tu) * cs - j * (td - tu) * s
/-- The load's shift: none on level ground, `p` at 60°. -/
def shift : F := p * (2 - 2 * c)
/-- The moment that turns the car back, about the ground under the CG, for each N on the axle. -/
def mom : F := c * (a + shift) - x * c * track - c * bodyY - sn * bodyZ - h * (c * s + sn * cs) - nu * (c * wheelsY + sn * wheelsZ)
end

/-- The constants of an axle, once for each way of reading. -/
def consts (C : Car) (A : Axle) : V → Rat
  | .track => A.track | .a => A.a | .load => A.load | .unsprung => A.unsprung | .restD => A.restD | .restU => A.restU
  | .h => C.h | .ikt => 1 / C.kt | .ikl => 1 / C.kl | .nu => A.unsprung / A.load
  | _ => 0

/-- One wheel's spring, bar and stops. -/
structure WheelK where
  kw : Rat
  kb : Rat
  sag : Rat
  droop : Rat
  bump : Rat
  /-- `1 / (kw + kb)`, `kw sag / (kw + kb)`, `kb / (kw + kb)`, `1 / kb`, and `-sag`, `-droop`, `bump`. -/
  inv : Iv
  off : Iv
  share : Iv
  barInv : Iv
  nsag : Iv
  low : Iv
  top : Iv

def wheelK (kw kb sag droop bump : Rat) : WheelK :=
  { kw, kb, sag, droop, bump, inv := .ofRat (1 / (kw + kb)), off := .ofRat (kw * sag / (kw + kb)), share := .ofRat (kb / (kw + kb)),
    barInv := .ofRat (1 / kb), nsag := .ofRat (-sag), low := .ofRat (-droop), top := .ofRat bump }
def Axle.wheelD (A : Axle) : WheelK := wheelK A.kw A.kb A.sagD A.droopD A.bumpD
def Axle.wheelU (A : Axle) : WheelK := wheelK A.kw A.kb A.sagU A.droopU A.bumpU

/-- Bounds of the wheel's travel, from bounds of the force `q` along it and of the other wheel's travel. -/
def WheelK.travel (w : WheelK) (q other : Iv) : Iv :=
  let lin := ((q.mul w.inv).sub w.off).add (w.share.mul other)
  let slack := other.add (q.mul w.barInv)
  let hi := if w.kb = 0 then (if q.hi < 0 then w.low.hi else max w.low.hi lin.hi) else max w.low.hi (min lin.hi slack.hi)
  let lo := if w.nsag.hi < lin.lo then min w.top.lo lin.lo
    else if w.kb = 0 then w.low.lo else min w.top.lo (min lin.lo slack.lo)
  ⟨max w.low.lo lo, hi⟩

/-- An axle ready for the interval reading. -/
structure Ready where
  A : Axle
  const : V → Iv
  j : Iv
  p : Iv
  d : WheelK
  u : WheelK
  /-- How often to tighten the travels: a stiff bar ties the two wheels together, and then it takes longer. -/
  rounds : Nat

def ready (C : Car) (A : Axle) : Ready :=
  let t := Iv.ofRat A.track; let a := Iv.ofRat A.a; let l := Iv.ofRat A.load; let m := Iv.ofRat A.unsprung
  let rd := Iv.ofRat A.restD; let ru := Iv.ofRat A.restU; let h := Iv.ofRat C.h
  let kt := Iv.ofRat (1 / C.kt); let kl := Iv.ofRat (1 / C.kl); let nu := Iv.ofRat (A.unsprung / A.load)
  { A, j := ⟨(Iv.ofRat A.jLo).lo, (Iv.ofRat A.jHi).hi⟩, p := ⟨(Iv.ofRat C.pLo).lo, (Iv.ofRat C.pHi).hi⟩, d := A.wheelD, u := A.wheelU,
    rounds := if A.kb = 0 then 1 else min 300 (4 + (8 * (A.kw + A.kb) / A.kw).ceil.toNat),
    const := fun | .track => t | .a => a | .load => l | .unsprung => m | .restD => rd | .restU => ru | .h => h | .ikt => kt | .ikl => kl
                 | .nu => nu | _ => ⟨0, 0⟩ }

/-- The tilt and the lean: `c`, `sn`, `s`, `cs`. -/
structure Pose where
  c : Iv
  sn : Iv
  s : Iv
  cs : Iv

def env (R : Ready) (P : Pose) (x td tu : Iv) : V → Iv
  | .c => P.c | .sn => P.sn | .s => P.s | .cs => P.cs | .x => x | .td => td | .tu => tu | .j => R.j | .p => R.p | v => R.const v

/-- Both travels, tightened `n` times. -/
def travels (R : Ready) (q r : Iv) : Nat → Iv × Iv
  | 0 => (⟨R.d.low.lo, R.d.top.hi⟩, ⟨R.u.low.lo, R.u.top.hi⟩)
  | n + 1 => let t := travels R q r n; let td := R.d.travel q t.2; (td, R.u.travel r td)

/-- Bounds of `off` and `mom`, for these travels. -/
def look (R : Ready) (P : Pose) (x td tu : Iv) : Iv × Iv :=
  let e := env R P x td tu
  (off.iv e, mom.iv e)

/-- Bounds of the travels when the uphill tyre has the part `x` of the load. -/
def settle (R : Ready) (P : Pose) (x : Iv) : Iv × Iv :=
  let e := env R P x ⟨0, 0⟩ ⟨0, 0⟩
  travels R (qd.iv e) (qu.iv e) R.rounds

/-! ## A guess, with floating point

Nothing rests on this part: a wrong guess can only leave the answer undetermined. -/

structure AxleF where
  track : Float
  a : Float
  load : Float
  unsprung : Float
  kw : Float
  kb : Float
  jLo : Float
  jHi : Float
  droopD : Float
  bumpD : Float
  droopU : Float
  bumpU : Float
  restD : Float
  restU : Float
  sagD : Float
  sagU : Float
  h : Float
  kt : Float
  kl : Float
  pLo : Float
  pHi : Float

def axleF (C : Car) (A : Axle) : AxleF :=
  let f := ratToFloat
  { track := f A.track, a := f A.a, load := f A.load, unsprung := f A.unsprung, kw := f A.kw, kb := f A.kb, jLo := f A.jLo, jHi := f A.jHi,
    droopD := f A.droopD, bumpD := f A.bumpD, droopU := f A.droopU, bumpU := f A.bumpU, restD := f A.restD, restU := f A.restU,
    sagD := f A.sagD, sagU := f A.sagU, h := f C.h, kt := f C.kt, kl := f C.kl, pLo := f C.pLo, pHi := f C.pHi }

@[inline] def travelF (kw kb sag droop bump q other : Float) : Float :=
  let q := q + kb * other
  let t := if q ≤ -kb * sag then (if kb == 0 then -droop else q / kb) else (q - kw * sag) / (kw + kb)
  max (-droop) (min bump t)

/-- `off` and `mom` at one pose, with the roll centre's `j` and the load shift `p`. -/
def lookF (A : AxleF) (c sn s cs x j p : Float) : Float × Float := Id.run do
  let qd := ((1 - x) * A.load - A.unsprung) * (c * (cs - j * s) - sn * (j * cs + s))
  let qu := (x * A.load - A.unsprung) * (c * (cs + j * s) + sn * (j * cs - s))
  let mut td := travelF A.kw A.kb A.sagD A.droopD A.bumpD qd 0
  let mut tu := travelF A.kw A.kb A.sagU A.droopU A.bumpU qu td
  if A.kb > 0 then
    for _ in [0:200] do
      let old := tu
      td := travelF A.kw A.kb A.sagD A.droopD A.bumpD qd tu
      tu := travelF A.kw A.kb A.sagU A.droopU A.bumpU qu td
      if (tu - old).abs < 1e-9 then break
  let squash := ((1 - x) * A.load * c - A.restD) / A.kt
  let off := (tu - td) * cs + (A.track + j * (td + tu)) * s - squash - (A.restU - x * A.load * c) / A.kt
  let y := A.a + (1 - x) * A.load * sn / A.kl - (A.a + j * td) * cs - td * s
  let z := (A.a + j * td) * s - squash - td * cs
  let wy := j * (td - tu) * cs + (td + tu) * s
  let wz := (td + tu) * cs - j * (td - tu) * s
  return (off, c * (A.a + p * (2 - 2 * c)) - x * c * A.track - c * y - sn * z - A.h * (c * s + sn * cs) - A.unsprung / A.load * (c * wy + sn * wz))

/-- The least part `x` of the load for which the uphill tyre is clear at this lean, whichever of `js` it is; `none` when there is none. -/
def leastX (A : AxleF) (c sn s cs : Float) (js : List Float) : Option Float := Id.run do
  let ok (x : Float) : Bool := js.all fun j => (lookF A c sn s cs x j 0).1 > 0
  if ok 0 then return some 0
  if !ok 1 then return none
  let mut lo := 0.0
  let mut hi := 1.0
  for _ in [0:34] do
    let m := (lo + hi) / 2
    if ok m then hi := m else lo := m
  return some hi

/-- The axle's moment for each N, in mm, and the tyre's least part of the load. `hard`: with the worst values in the ranges, else the best. -/
def tryAxle (A : AxleF) (hard : Bool) (c sn s cs : Float) : Option (Float × Float) :=
  let at_ (j p : Float) (x : Float) := (lookF A c sn s cs x j p).2
  if hard then (leastX A c sn s cs [A.jLo, A.jHi]).map fun x => (min (at_ A.jLo A.pLo x) (at_ A.jHi A.pLo x), x)
  else match (leastX A c sn s cs [A.jLo]).map fun x => (at_ A.jLo A.pHi x, x), (leastX A c sn s cs [A.jHi]).map fun x => (at_ A.jHi A.pHi x, x) with
    | some a, some b => some (if a.1 < b.1 then b else a)
    | some a, none => some a
    | none, b => b

/-- The best lean found: moment, sine of the lean, and the two parts of the load. -/
def bestLean (hard : Bool) (wf : Float) (f r : AxleF) (c : Float) : Option (Float × Float × Float × Float) := Id.run do
  let sn := (1 - c * c).sqrt
  let mut best : Option (Float × Float × Float × Float) := none
  let mut mid := 0.25
  let mut step := 0.0125
  let mut n := 20
  for _ in [0:8] do
    let from_ := mid
    for k in [0 : 2 * n + 1] do
      let s := from_ + (Float.ofNat k - Float.ofNat n) * step
      if s ≥ 0 && s ≤ 0.5 then
        let cs := (1 - s * s).sqrt
        if let (some a, some b) := (tryAxle f hard c sn s cs, tryAxle r hard c sn s cs) then
          let m := wf * a.1 + (1 - wf) * b.1
          if (best.map (·.1)).getD (-1e300) < m then
            best := some (m, s, a.2, b.2)
            mid := s
    n := 5
    step := step / 4
  return best

def Car.best (C : Car) (hard : Bool) (c : Rat) : Option (Float × Float × Float × Float) :=
  bestLean hard (ratToFloat C.wf) (axleF C C.front) (axleF C C.rear) (ratToFloat c)

/-- `x` as a fraction of 2^40, for a float between 0 and 1. -/
def ratOf (x : Float) : Rat := mkRat (Int.ofNat (x * 1099511627776).toUInt64.toNat) 1099511627776

/-- The lean to try, and parts of the load a little above the least, so that a third of the moment is given up for clear tyres. -/
def Car.guess (C : Car) : Rat → Option (Rat × Rat × Rat) :=
  let f := axleF C C.front
  let r := axleF C C.rear
  let wf := ratToFloat C.wf
  fun c => match bestLean true wf f r (ratToFloat c) with
    | some (m, s, xf, xr) =>
      let more (x track : Float) := ratOf (min 1 (x + m / (3 * ratToFloat c * track)))
      if m > 0 then some (ratOf s, more xf f.track, more xr r.track) else none
    | none => none

/-! ## The two proofs by intervals -/

/-- `√(1 - q²)` for every `q` between `a` and `b`. -/
def root (a b : Rat) : Iv := ⟨(Iv.ofInterval (Interval.sqrt (1 - b ^ 2))).lo, (Iv.ofInterval (Interval.sqrt (1 - a ^ 2))).hi⟩
def span (a b : Rat) : Iv := ⟨(Iv.ofRat a).lo, (Iv.ofRat b).hi⟩

/-- The moment of the whole car for each N, from the two axles' own. -/
def both (wf wr a b : Iv) : Iv := (wf.mul a).add (wr.mul b)

/-- For every tilt whose cosine is between `c₁` and `c₂`, the lean `s` with the parts `xf`, `xr` shows that the car stands. -/
def Shows (f r : Ready) (wf : Rat) (c₁ c₂ s xf xr : Rat) : Bool :=
  decide (0 ≤ s ∧ s ≤ 1 / 2 ∧ 0 ≤ xf ∧ xf ≤ 1 ∧ 0 ≤ xr ∧ xr ≤ 1) &&
    let P : Pose := ⟨span c₁ c₂, root c₁ c₂, .ofRat s, root s s⟩
    let tf := settle f P (.ofRat xf)
    let tr := settle r P (.ofRat xr)
    let F := look f P (.ofRat xf) tf.1 tf.2
    let R := look r P (.ofRat xr) tr.1 tr.2
    decide (0 ≤ F.1.lo ∧ 0 ≤ R.1.lo ∧ 0 < (both (.ofRat wf) (.ofRat (1 - wf)) F.2 R.2).lo)

/-- Stands at every tilt whose cosine is between `c₁` and `c₂`: shown whole, or in halves. -/
def standsOn (f r : Ready) (guess : Rat → Option (Rat × Rat × Rat)) (wf : Rat) : Nat → Rat → Rat → Bool
  | 0, _, _ => false
  | n + 1, c₁, c₂ =>
    match guess c₁ with
    | none => false
    | some (s, xf, xr) =>
      Shows f r wf c₁ c₂ s xf xr ||
        (standsOn f r guess wf n c₁ ((c₁ + c₂) / 2) && standsOn f r guess wf n ((c₁ + c₂) / 2) c₂)

/-- At least `m`, and at least the moment if the uphill tyre can be clear. -/
def clearMom (R : Ready) (P : Pose) (x td tu : Iv) (m : Int) : Int :=
  let l := look R P x td tu
  if l.1.hi < 0 ∨ l.2.hi ≤ m then m else l.2.hi

/-- A sixteenth of a mm. -/
def fine : Int := Iv.one / 16

/-- `clearMom` over every travel of the uphill wheel between `lo` and `hi`. A wheel that hangs between its loose spring and its stop can be
anywhere there, so that range is cut into fine pieces. -/
def overTravel (R : Ready) (P : Pose) (x td : Iv) : Nat → Int → Int → Int → Int
  | 0, lo, hi, m => clearMom R P x td ⟨lo, hi⟩ m
  | n + 1, lo, hi, m =>
    let v := clearMom R P x td ⟨lo, hi⟩ m
    if v ≤ m ∨ hi - lo ≤ fine then v else
      overTravel R P x td n ((lo + hi) / 2) hi (overTravel R P x td n lo ((lo + hi) / 2) m)

/-- `clearMom` over every part of the load between `x₁` and `x₂`. -/
def most (R : Ready) (P : Pose) : Nat → Rat → Rat → Int → Int
  | 0, x₁, x₂, m =>
    let t := settle R P (span x₁ x₂)
    overTravel R P (span x₁ x₂) t.1 10 t.2.lo t.2.hi m
  | n + 1, x₁, x₂, m =>
    let t := settle R P (span x₁ x₂)
    let v := clearMom R P (span x₁ x₂) t.1 t.2 m
    if v ≤ m then v else most R P n ((x₁ + x₂) / 2) x₂ (most R P n x₁ ((x₁ + x₂) / 2) m)

/-- At 60°, no lean whose sine is between `s₁` and `s₂` lets the weight turn the car back. -/
def rollsOn (f r : Ready) (wf wr c sn : Iv) : Nat → Nat → Rat → Rat → Bool
  | 0, _, _, _ => false
  | n + 1, k, s₁, s₂ =>
    let P : Pose := ⟨c, sn, span s₁ s₂, root s₁ s₂⟩
    let a := most f P k 0 1 (-10000 * Iv.one)
    let b := most r P k 0 1 (-10000 * Iv.one)
    decide ((both wf wr ⟨a, a⟩ ⟨b, b⟩).hi ≤ 0) ||
      (rollsOn f r wf wr c sn n (k + 1) s₁ ((s₁ + s₂) / 2) && rollsOn f r wf wr c sn n (k + 1) ((s₁ + s₂) / 2) s₂)

/-! ## Ranges -/

/-- The car with the wider of its two roll centre ranges cut in halves; `none` when each is a single value. The load shift needs no
cutting: it stands once in `mom`, so its interval is exact. -/
def Car.halves (C : Car) : Option (Car × Car) :=
  let f := C.front.jHi - C.front.jLo
  let r := C.rear.jHi - C.rear.jLo
  if f ≤ 0 ∧ r ≤ 0 then none
  else if r ≤ f then
    let m := (C.front.jLo + C.front.jHi) / 2
    some ({ C with front := { C.front with jHi := m } }, { C with front := { C.front with jLo := m } })
  else
    let m := (C.rear.jLo + C.rear.jHi) / 2
    some ({ C with rear := { C.rear with jHi := m } }, { C with rear := { C.rear with jLo := m } })

/-- `f` holds for the whole of the ranges, or for each half, and so on. -/
def Car.each (f : Car → Bool) : Nat → Car → Bool
  | 0, C => f C
  | n + 1, C => f C || match C.halves with
    | none => false
    | some (a, b) => a.each f n && b.each f n

/-- Stands at every tilt from 0 to 60°, whichever of its values the car has. -/
def Car.stands : Car → Bool := Car.each (fun C =>
  decide C.Good && standsOn (ready C C.front) (ready C C.rear) C.guess C.wf 20 (1 / 2) 1) 7
/-- Rolls over at 60°, whichever of its values the car has. The guess only saves the work of a proof that cannot succeed. -/
def Car.rolls : Car → Bool := Car.each (fun C =>
  decide C.Good && (match C.best false (1 / 2) with | some (m, _) => m < 0 | none => true) &&
    rollsOn (ready C C.front) (ready C C.rear) (.ofRat C.wf) (.ofRat (1 - C.wf)) (.ofRat (1 / 2)) (root (1 / 2) (1 / 2)) 14 2 0 (1 / 2)) 7

end Tilt
end Fsae
