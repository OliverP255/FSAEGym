import FsaeProofs.Rules.Aero
import FsaeProofs.Rules.Exhaust
import FsaeProofs.Rules.CockpitTemplates
import Fsae.RealParts

/-!
# Real parts: a verdict on the bounds holds for the parts

`Fsae/RealParts.lean` runs a rule's own check on designs whose boxes are the outer or inner bounds of the real parts. Here `Easier us d₂ d₁`
says that `d₂` is `d₁` with every keep-out part cut down and every part that must be there grown. Each `carry` theorem shows that a rule's
statement passes from `d₁` to such a `d₂`. So a pass on the outer bounds holds for the parts themselves, given as any finite set of boxes
(points are boxes too) between the bounds, and a fail on the known points holds for them as well.
-/

namespace Fsae

/-! ## The relation -/

/-- `p` is `q` with a box inside `q`'s. -/
structure InsideOf (p q : Part) : Prop where
  same : p = { q with min := p.min, max := p.max }
  x1 : q.min.x ≤ p.min.x
  x2 : p.max.x ≤ q.max.x
  y1 : q.min.y ≤ p.min.y
  y2 : p.max.y ≤ q.max.y
  z1 : q.min.z ≤ p.min.z
  z2 : p.max.z ≤ q.max.z

theorem InsideOf.refl (p : Part) : InsideOf p p := ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Parts whose boxes are the same in both designs. -/
def kept (us : Uses) (p : Part) : Bool :=
  moves p || p.role == .jackingPoint || (useOf us p.role != .clear && useOf us p.role != .solid)

structure Easier (us : Uses) (d₂ d₁ : Design) : Prop where
  rest : d₂ = { d₁ with parts := d₂.parts }
  keep : d₂.parts.filter (kept us) = d₁.parts.filter (kept us)
  down : ∀ p ∈ d₂.parts, useOf us p.role ≠ .solid → ∃ q ∈ d₁.parts, InsideOf p q
  some : ∀ q ∈ d₁.parts, useOf us q.role ≠ .solid → ∃ p ∈ d₂.parts, p = { q with min := p.min, max := p.max }
  full : ∀ p ∈ d₂.parts, p.min.x ≤ p.max.x
  up : ∀ q ∈ d₁.parts, useOf us q.role = .solid → ∃ p ∈ d₂.parts, InsideOf q p

namespace InsideOf
variable {p q : Part} (h : InsideOf p q)
include h
theorem role : p.role = q.role := by rw [h.same]
theorem material : p.material = q.material := by rw [h.same]
theorem construction : p.construction = q.construction := by rw [h.same]
theorem fuel : p.fuelComponent = q.fuelComponent := by rw [h.same]
theorem catchSystem : p.catchSystem = q.catchSystem := by rw [h.same]

theorem inR {x y z : ℝ} (hb : InBoxR (pedalBoxOf p) x y z) : InBoxR (pedalBoxOf q) x y z := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hb
  have e1 : (q.min.x : ℝ) ≤ p.min.x := by exact_mod_cast h.x1
  have e2 : (p.max.x : ℝ) ≤ q.max.x := by exact_mod_cast h.x2
  have e3 : (q.min.y : ℝ) ≤ p.min.y := by exact_mod_cast h.y1
  have e4 : (p.max.y : ℝ) ≤ q.max.y := by exact_mod_cast h.y2
  have e5 : (q.min.z : ℝ) ≤ p.min.z := by exact_mod_cast h.z1
  have e6 : (p.max.z : ℝ) ≤ q.max.z := by exact_mod_cast h.z2
  exact ⟨e1.trans a1, a2.trans e2, e3.trans a3, a4.trans e4, e5.trans a5, a6.trans e6⟩

theorem inV {v : RV} (hb : InBoxV p.min p.max v) : InBoxV q.min q.max v := h.inR (x := v.x) (y := v.y) (z := v.z) hb

theorem inPlan {x y : ℝ} (hb : InPlanR p x y) : InPlanR q x y := by
  obtain ⟨a1, a2, a3, a4⟩ := hb
  have e1 : (q.min.x : ℝ) ≤ p.min.x := by exact_mod_cast h.x1
  have e2 : (p.max.x : ℝ) ≤ q.max.x := by exact_mod_cast h.x2
  have e3 : (q.min.y : ℝ) ≤ p.min.y := by exact_mod_cast h.y1
  have e4 : (p.max.y : ℝ) ≤ q.max.y := by exact_mod_cast h.y2
  exact ⟨e1.trans a1, a2.trans e2, e3.trans a3, a4.trans e4⟩

theorem gap2 {a b : Part} (h' : InsideOf a b) : boxGap2 q b ≤ boxGap2 p a := by
  have m : ∀ {l1 h1 l2 h2 l1' h1' l2' h2' : ℚ}, l1' ≤ l1 → h1 ≤ h1' → l2' ≤ l2 → h2 ≤ h2' →
      ivGap l1' h1' l2' h2' ^ 2 ≤ ivGap l1 h1 l2 h2 ^ 2 := by
    intro l1 h1 l2 h2 l1' h1' l2' h2' a1 a2 a3 a4
    have : ivGap l1' h1' l2' h2' ≤ ivGap l1 h1 l2 h2 := by
      unfold ivGap; exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))
    exact pow_le_pow_left₀ (le_max_left _ _) this 2
  unfold boxGap2
  exact add_le_add (add_le_add (m h.x1 h.x2 h'.x1 h'.x2) (m h.y1 h.y2 h'.y1 h'.y2)) (m h.z1 h.z2 h'.z1 h'.z2)
end InsideOf

namespace Easier
variable {us : Uses} {d₂ d₁ : Design} (h : Easier us d₂ d₁)
include h

/-- Of parts chosen by something the box does not affect, each in `d₂` is inside one of `d₁`. -/
theorem pick {f : Part → Bool} (hf : ∀ p q, InsideOf p q → f p = f q) (hs : ∀ p, f p = true → useOf us p.role ≠ .solid)
    {p : Part} (hp : p ∈ d₂.parts.filter f) : ∃ q ∈ d₁.parts.filter f, InsideOf p q := by
  obtain ⟨hp, hfp⟩ := List.mem_filter.mp hp
  obtain ⟨q, hq, hw⟩ := h.down p hp (hs p hfp)
  exact ⟨q, List.mem_filter.mpr ⟨hq, by rw [← hf p q hw]; exact hfp⟩, hw⟩

theorem ne {f : Part → Bool} (hf : ∀ (q : Part) a b, f { q with min := a, max := b } = f q)
    (hs : ∀ p, f p = true → useOf us p.role ≠ .solid) (hne : d₁.parts.filter f ≠ []) : d₂.parts.filter f ≠ [] := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hq, hfq⟩ := List.mem_filter.mp hq
  obtain ⟨p, hp, e⟩ := h.some q hq (hs q hfq)
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp, by rw [e, hf]; exact hfq⟩)

theorem with_kept (r : PartRole) (hr : ∀ p : Part, p.role = r → kept us p = true) : partsWith d₂ r = partsWith d₁ r := by
  have e : ∀ l : List Part, l.filter (·.role == r) = (l.filter (kept us)).filter (·.role == r) := fun l => by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases hp : p.role = r
    · simp [hp, hr p hp]
    · simp [hp]
  unfold partsWith
  rw [e, e d₁.parts, h.keep]

theorem part_kept (r : PartRole) (hr : ∀ p : Part, p.role = r → kept us p = true) : d₂.part? r = d₁.part? r := by
  have := h.with_kept r hr
  unfold partsWith at this
  unfold Design.part?
  rw [← List.head?_filter, ← List.head?_filter, this]

end Easier

/-- A pedal box, control or steering rack keeps its box. -/
theorem kept_pedal (us : Uses) (p : Part) (h : p.role = .pedalBox) : kept us p = true := by simp [kept, moves, h]
theorem kept_jack (us : Uses) (p : Part) (h : p.role = .jackingPoint) : kept us p = true := by simp [kept, h]
/-- A role read by its extent, space or tops. -/
theorem kept_use {us : Uses} {r : PartRole} (hu : (useOf us r != .clear && useOf us r != .solid) = true) (p : Part) (h : p.role = r) :
    kept us p = true := by
  unfold kept; rw [h, hu]; simp

theorem useOf_nil (r : PartRole) : useOf [] r ≠ .solid := by simp [useOf]

variable {d₂ d₁ : Design} {us : Uses}

/-- A rule that asks something of every part of some roles. -/
theorem Easier.every (h : Easier us d₂ d₁) {f : Part → Bool} (hf : ∀ p q, InsideOf p q → f p = f q)
    (hs : ∀ p, f p = true → useOf us p.role ≠ .solid) {A : Part → Prop} (hA : ∀ p q, InsideOf p q → A q → A p)
    (H : ∀ q ∈ d₁.parts.filter f, A q) : ∀ p ∈ d₂.parts.filter f, A p := fun p hp => by
  obtain ⟨q, hq, hw⟩ := h.pick hf hs hp
  exact hA p q hw (H q hq)

theorem Easier.clear (h : Easier us d₂ d₁) {keep : Part → Bool} {S : Set RV} (hk : ∀ p q, InsideOf p q → keep p = keep q)
    (hs : ∀ p, keep p = true → useOf us p.role ≠ .solid) (H : Clear d₁ keep S) : Clear d₂ keep S := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨?_, fun p hp hkp q hq => ?_, ?_⟩
  · rw [h.rest]; exact h1
  · obtain ⟨p', hp', hw⟩ := h.down p hp (hs p hkp)
    exact h2 p' hp' (by rw [← hk p p' hw]; exact hkp) q (hw.inV hq)
  · rw [h.rest]; exact h3

end Fsae
