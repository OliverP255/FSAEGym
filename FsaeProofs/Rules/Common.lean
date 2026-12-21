import FsaeProofs.Bridge.Surface
import FsaeProofs.Bridge.Angle

/-!
# Shared statements and combinators for the rule proofs
-/

namespace Fsae

open Interval

/-- `match` on a member's two ends, for checks. -/
def pairTri (l : List Vec3) (f : Vec3 → Vec3 → Tri) (other : Tri) : Tri :=
  match l with
  | [p, q] => f p q
  | _ => other

/-- `match` on a member's two ends, for statements. -/
def PairP (l : List Vec3) (P : Vec3 → Vec3 → Prop) (other : Prop) : Prop :=
  match l with
  | [p, q] => P p q
  | _ => other

theorem Decides.pair {l : List Vec3} {f : Vec3 → Vec3 → Tri} {P : Vec3 → Vec3 → Prop} {t : Tri} {Q : Prop}
    (h : ∀ p q, Decides (f p q) (P p q)) (ho : Decides t Q) :
    Decides (match l with | [p, q] => f p q | _ => t) (PairP l P Q) := by
  match l with
  | [] => exact ho
  | [_] => exact ho
  | [p, q] => exact h p q
  | _ :: _ :: _ :: _ => exact ho

theorem Decides.no_false : Decides .no False := ⟨(fun h => nomatch h), (fun _ h => h)⟩
theorem Decides.yes_true : Decides .yes True := ⟨(fun _ => trivial), (fun h => nomatch h)⟩

theorem Decides.ofBoolDecide {P : Prop} [Decidable P] : Decides (Tri.ofBool (decide P)) P :=
  Decides.ofDecide P

/-- Weakening a `no` to `unknown` keeps correctness. -/
theorem Decides.softenNo {t : Tri} {P : Prop} (h : Decides t P) (c : Bool) : Decides (t.softenNo c) P := by
  cases t <;> cases c <;> first | exact h | exact Decides.unknown P

/-- Turning anything but `yes` into `unknown` keeps correctness. -/
theorem Decides.onlyYes {t : Tri} {P : Prop} (h : Decides t P) : Decides t.onlyYes P := by
  cases t with
  | yes => exact h
  | no => exact Decides.unknown P
  | unknown => exact Decides.unknown P

/-- `if P then yes else if Q then no else unknown` decides `P` when `Q` rules `P` out. -/
theorem Decides.tri3 {P Q : Prop} [Decidable P] [Decidable Q] (hq : Q → ¬P) :
    Decides (if decide P then Tri.yes else if decide Q then Tri.no else Tri.unknown) P := by
  by_cases hp : P
  · simp only [decide_eq_true hp, ↓reduceIte]; exact ⟨fun _ => hp, (fun e => nomatch e)⟩
  · by_cases hqq : Q
    · simp only [decide_eq_false hp, decide_eq_true hqq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(fun e => nomatch e), fun _ => hp⟩
    · simp only [decide_eq_false hp, decide_eq_false hqq, Bool.false_eq_true, ↓reduceIte]
      exact Decides.unknown _

/-- `if P then yes else unknown` decides `P`: only passes are claimed. -/
theorem Decides.yesOr {P : Prop} [Decidable P] :
    Decides (if decide P then Tri.yes else Tri.unknown) P := by
  by_cases hp : P
  · simp only [decide_eq_true hp, ↓reduceIte]; exact ⟨fun _ => hp, (fun e => nomatch e)⟩
  · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]; exact Decides.unknown _

/-- A check made `onlyYes` that answers `yes` answered `yes` before. -/
theorem onlyYes_eq_yes {t : Tri} (h : t.onlyYes = .yes) : t = .yes := by cases t <;> simp_all [Tri.onlyYes]

/-- On side `sd` as a real statement. -/
def Side.hasP (sd : Side) (p : Vec3) : Prop := sd.has p = true

end Fsae
