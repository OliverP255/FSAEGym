import Fsae.Details
import FsaeProofs.Decides

/-! # `Cond.eval` is right about `Cond.Holds`, for every condition -/

namespace Fsae

theorem cmp_decides {p : Rat → Rat → Bool} {P : Rat → Rat → Prop} (h : ∀ x y, p x y = true ↔ P x y) (a b : Option Rat) :
    Decides (cmp p a b) (∃ x y, a = some x ∧ b = some y ∧ P x y) := by
  cases a with
  | none => exact Decides.unknown _
  | some x => cases b with
    | none => exact Decides.unknown _
    | some y => exact (Decides.ofBool (h x y)).congr (by simp)

theorem Cond.decides (c : Cond) : ∀ e : Env, Decides (c.eval e) (c.Holds e) := by
  induction c with
  | le a b => exact fun e => cmp_decides (P := (· ≤ ·)) (by simp) _ _
  | lt a b => exact fun e => cmp_decides (P := (· < ·)) (by simp) _ _
  | word n good bad =>
    intro e
    simp only [Cond.eval, Cond.Holds]
    cases wordOf e.item n with
    | none => exact Decides.unknown _
    | some s =>
      by_cases hg : s ∈ good
      · exact ⟨fun _ => ⟨s, rfl, hg⟩, fun h => by simp [hg] at h⟩
      · refine ⟨fun h => ?_, fun _ ⟨t, ht, hm⟩ => hg (by cases ht; exact hm)⟩
        by_cases hb : s ∈ bad <;> simp [hg, hb] at h
  | flag n w =>
    intro e
    simp only [Cond.eval, Cond.Holds]
    cases flagOf e.item n with
    | none => exact Decides.unknown _
    | some b => exact Decides.ofBool (by simp)
  | and a b iha ihb => exact fun e => (iha e).and (ihb e)
  | or a b iha ihb => exact fun e => (iha e).or (ihb e)
  | imp a b iha ihb => exact fun e => (iha e).imp (ihb e)
  | all s c ih =>
    intro e
    simp only [Cond.eval, Cond.Holds]
    cases e.sect s with
    | none => exact Decides.unknown _
    | some l => exact (Decides.all fun i _ => ih (e.with i)).congr (by simp)
  | any s c ih =>
    intro e
    simp only [Cond.eval, Cond.Holds]
    cases e.sect s with
    | none => exact Decides.unknown _
    | some l => exact (Decides.any fun i _ => ih (e.with i)).congr (by simp)

end Fsae
