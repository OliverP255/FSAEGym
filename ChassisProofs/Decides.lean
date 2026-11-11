import ChassisProofs.Prelude

/-!
# `Decides t P`: a three-valued answer `t` is correct about the proposition `P`

`yes` must imply `P`, `no` must imply `¬P`; `unknown` promises nothing. Every
rule check in `Chassis` returns a `Tri`, and each rule's proof is a
`Decides (check d) (Spec d)`, built from the combinators below.
-/

namespace Chassis

structure Decides (t : Tri) (P : Prop) : Prop where
  yes : t = .yes → P
  no : t = .no → ¬P

namespace Decides

theorem unknown (P : Prop) : Decides .unknown P := ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem ofBool {b : Bool} {P : Prop} (h : b = true ↔ P) : Decides (Tri.ofBool b) P := by
  constructor
  · intro e; cases b
    · simp [Tri.ofBool] at e
    · exact h.mp rfl
  · intro e hp; cases b
    · simp at h; exact h hp
    · simp [Tri.ofBool] at e

theorem ofDecide (P : Prop) [Decidable P] : Decides (Tri.ofBool (decide P)) P :=
  ofBool (by simp)

theorem congr {t : Tri} {P Q : Prop} (h : Decides t P) (e : P ↔ Q) : Decides t Q :=
  ⟨fun ht => e.mp (h.yes ht), fun ht hq => h.no ht (e.mpr hq)⟩

theorem _root_.Chassis.Tri.and_eq_yes {s t : Tri} : s.and t = .yes ↔ s = .yes ∧ t = .yes := by
  cases s <;> cases t <;> decide
theorem _root_.Chassis.Tri.and_eq_no {s t : Tri} : s.and t = .no ↔ s = .no ∨ t = .no := by
  cases s <;> cases t <;> decide
theorem _root_.Chassis.Tri.or_eq_yes {s t : Tri} : s.or t = .yes ↔ s = .yes ∨ t = .yes := by
  cases s <;> cases t <;> decide
theorem _root_.Chassis.Tri.or_eq_no {s t : Tri} : s.or t = .no ↔ s = .no ∧ t = .no := by
  cases s <;> cases t <;> decide
theorem _root_.Chassis.Tri.not_eq_yes {t : Tri} : t.not = .yes ↔ t = .no := by cases t <;> decide
theorem _root_.Chassis.Tri.not_eq_no {t : Tri} : t.not = .no ↔ t = .yes := by cases t <;> decide

theorem and {s t : Tri} {P Q : Prop} (hs : Decides s P) (ht : Decides t Q) :
    Decides (s.and t) (P ∧ Q) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Tri.and_eq_yes.mp h
    exact ⟨hs.yes h1, ht.yes h2⟩
  · intro h ⟨hp, hq⟩
    rcases Tri.and_eq_no.mp h with h1 | h2
    · exact hs.no h1 hp
    · exact ht.no h2 hq

theorem or {s t : Tri} {P Q : Prop} (hs : Decides s P) (ht : Decides t Q) :
    Decides (s.or t) (P ∨ Q) := by
  constructor
  · intro h
    rcases Tri.or_eq_yes.mp h with h1 | h2
    · exact Or.inl (hs.yes h1)
    · exact Or.inr (ht.yes h2)
  · intro h hpq
    obtain ⟨h1, h2⟩ := Tri.or_eq_no.mp h
    rcases hpq with hp | hq
    · exact hs.no h1 hp
    · exact ht.no h2 hq

theorem not {t : Tri} {P : Prop} (h : Decides t P) : Decides t.not (¬P) :=
  ⟨fun e => h.no (Tri.not_eq_yes.mp e), fun e hn => hn (h.yes (Tri.not_eq_no.mp e))⟩

theorem imp {s t : Tri} {P Q : Prop} (hs : Decides s P) (ht : Decides t Q) :
    Decides (Tri.imp s t) (P → Q) :=
  (or hs.not ht).congr ⟨fun h hp => h.resolve_left (not_not.mpr hp), fun h => by
    by_cases hp : P
    · exact Or.inr (h hp)
    · exact Or.inl hp⟩

theorem all {l : List α} {f : α → Tri} {P : α → Prop} (h : ∀ x ∈ l, Decides (f x) (P x)) :
    Decides (Tri.all l f) (∀ x ∈ l, P x) := by
  induction l with
  | nil => exact ⟨fun _ => by simp, fun h => by simp [Tri.all] at h⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    have := and hx hxs
    exact this.congr (by simp)

theorem any {l : List α} {f : α → Tri} {P : α → Prop} (h : ∀ x ∈ l, Decides (f x) (P x)) :
    Decides (Tri.any l f) (∃ x ∈ l, P x) := by
  induction l with
  | nil => exact ⟨fun h => by simp [Tri.any] at h, by simp⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    have := or hx hxs
    exact this.congr (by simp)

/-- `if c then s else t` decides `if c then P else Q`. -/
theorem ite {c : Prop} [Decidable c] {s t : Tri} {P Q : Prop} (hs : c → Decides s P)
    (ht : ¬c → Decides t Q) : Decides (if c then s else t) (if c then P else Q) := by
  by_cases h : c
  · simpa [h] using hs h
  · simpa [h] using ht h

end Decides

end Chassis
