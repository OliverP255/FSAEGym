import FsaeProofs.RealParts.Basic

/-!
# Real parts: what a part is, given its bounds

`Pieces us p r B`: the boxes `B` are a way the part `p` can really be, given its entry `r` in `parts.json`: every box of `B` is in a cover box,
every listed point and every filled box is in one of `B`. Points are boxes too, so any finite set of the part's points can be in `B`.
-/

namespace Fsae

def BoxIn (b c : Box) : Prop :=
  (c.lo.x ≤ b.lo.x ∧ b.hi.x ≤ c.hi.x) ∧ (c.lo.y ≤ b.lo.y ∧ b.hi.y ≤ c.hi.y) ∧ c.lo.z ≤ b.lo.z ∧ b.hi.z ≤ c.hi.z

theorem BoxIn.trans {a b c : Box} (h : BoxIn a b) (h' : BoxIn b c) : BoxIn a c :=
  ⟨⟨h'.1.1.trans h.1.1, h.1.2.trans h'.1.2⟩, ⟨h'.2.1.1.trans h.2.1.1, h.2.1.2.trans h'.2.1.2⟩, h'.2.2.1.trans h.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem BoxIn.part {b c : Box} (h : BoxIn b c) (p : Part) : InsideOf (p.withBox b) (p.withBox c) :=
  ⟨rfl, h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-- What the parser checks of an entry. -/
structure RealOK (r : RealPart) : Prop where
  covered : ∀ c ∈ r.cover, BoxIn c r.extent
  point : r.points ≠ []
  cover_full : ∀ c ∈ r.cover, c.lo.x ≤ c.hi.x
  extent_full : r.extent.lo.x ≤ r.extent.hi.x
  filled_full : ∀ c ∈ r.filled, c.lo.x ≤ c.hi.x
  role : r.role ≠ .jackingPoint

structure Pieces (us : Uses) (p : Part) (r : RealPart) (B : List Box) : Prop where
  fixed : kept us p = true → B = boxesFor .pass (useOf us p.role) p r
  covered : kept us p = false → ∀ b ∈ B, ∃ c ∈ r.cover, BoxIn b c
  points : ∀ v ∈ r.points, kept us p = false → ∃ b ∈ B, BoxIn (pointBox r.name v) b
  filled : ∀ f ∈ r.filled, kept us p = false → ∃ b ∈ B, BoxIn f b
  full : kept us p = false → ∀ b ∈ B, b.lo.x ≤ b.hi.x

/-- `Easier`, for lists of parts. -/
structure Cut (us : Uses) (l₂ l₁ : List Part) : Prop where
  keep : l₂.filter (kept us) = l₁.filter (kept us)
  down : ∀ p ∈ l₂, useOf us p.role ≠ .solid → ∃ q ∈ l₁, InsideOf p q
  some : ∀ q ∈ l₁, useOf us q.role ≠ .solid → ∃ p ∈ l₂, p = { q with min := p.min, max := p.max }
  full : ∀ p ∈ l₂, p.min.x ≤ p.max.x
  up : ∀ q ∈ l₁, useOf us q.role = .solid → ∃ p ∈ l₂, InsideOf q p

namespace Cut
variable {us : Uses}

theorem nil : Cut us [] [] := ⟨rfl, by simp, by simp, by simp, by simp⟩

theorem refl {l : List Part} (h : ∀ p ∈ l, p.min.x ≤ p.max.x) : Cut us l l :=
  ⟨rfl, fun p hp _ => ⟨p, hp, .refl p⟩, fun p hp _ => ⟨p, hp, rfl⟩, h, fun p hp _ => ⟨p, hp, .refl p⟩⟩

theorem append {a₂ a₁ b₂ b₁ : List Part} (a : Cut us a₂ a₁) (b : Cut us b₂ b₁) : Cut us (a₂ ++ b₂) (a₁ ++ b₁) := by
  refine ⟨by rw [List.filter_append, List.filter_append, a.keep, b.keep], ?_, ?_, ?_, ?_⟩
  · intro p hp hs
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, h⟩ := a.down p hp hs; exact ⟨q, List.mem_append_left _ hq, h⟩
    · obtain ⟨q, hq, h⟩ := b.down p hp hs; exact ⟨q, List.mem_append_right _ hq, h⟩
  · intro p hp hs
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, h⟩ := a.some p hp hs; exact ⟨q, List.mem_append_left _ hq, h⟩
    · obtain ⟨q, hq, h⟩ := b.some p hp hs; exact ⟨q, List.mem_append_right _ hq, h⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact a.full p hp
    · exact b.full p hp
  · intro p hp hs
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, h⟩ := a.up p hp hs; exact ⟨q, List.mem_append_left _ hq, h⟩
    · obtain ⟨q, hq, h⟩ := b.up p hp hs; exact ⟨q, List.mem_append_right _ hq, h⟩

theorem flatMap {α : Type} {F G : α → List Part} : ∀ {l : List α}, (∀ x ∈ l, Cut us (F x) (G x)) → Cut us (l.flatMap F) (l.flatMap G)
  | [], _ => nil
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact append (h x List.mem_cons_self) (flatMap fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem easier {d₂ d₁ : Design} (h : Cut us d₂.parts d₁.parts) (hr : d₂ = { d₁ with parts := d₂.parts }) : Easier us d₂ d₁ :=
  { rest := hr, keep := h.keep, down := h.down, some := h.some, full := h.full, up := h.up }

theorem kept_box (p : Part) (b : Box) : kept us (p.withBox b) = kept us p := rfl

/-- Boxes of one part that is not kept. -/
theorem boxes {p : Part} {B C : List Box} (hk : kept us p = false)
    (hd : useOf us p.role ≠ .solid → (∀ b ∈ B, ∃ c ∈ C, BoxIn b c) ∧ B ≠ []) (hu : useOf us p.role = .solid → ∀ c ∈ C, ∃ b ∈ B, BoxIn c b)
    (hf : ∀ b ∈ B, b.lo.x ≤ b.hi.x) : Cut us (B.map p.withBox) (C.map p.withBox) := by
  have none : ∀ D : List Box, (D.map p.withBox).filter (kept us) = [] := fun D =>
    List.filter_eq_nil_iff.mpr fun q hq => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
      rw [kept_box, hk]; exact Bool.false_ne_true
  refine ⟨by rw [none, none], ?_, ?_, ?_, ?_⟩
  · intro q hq hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨c, hc, h⟩ := (hd hs).1 b hb
    exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, h.part p⟩
  · intro q hq hs
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hd hs).2
    exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact hf b hb
  · intro q hq hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    obtain ⟨b, hb, h⟩ := hu hs c hc
    exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, h.part p⟩

end Cut

/-! ## The bounds of one part against its pieces -/

variable {us : Uses} {p : Part} {r : RealPart} {B : List Box}

theorem not_kept (h : kept us p = false) : moves p = false ∧ (useOf us p.role = .clear ∨ useOf us p.role = .solid) := by
  unfold kept at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
  exact ⟨h.1.1, h.2⟩

/-- A kept part has the same boxes on every side. -/
theorem kept_same (hj : p.role ≠ .jackingPoint) (h : kept us p = true) (s t : Side2) :
    boxesFor s (useOf us p.role) p r = boxesFor t (useOf us p.role) p r := by
  unfold boxesFor
  split
  · rfl
  · rename_i hm
    have hu : useOf us p.role ≠ .clear ∧ useOf us p.role ≠ .solid := by
      simp only [kept, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      rcases h with (h | h) | h
      · exact absurd h hm
      · exact absurd h hj
      · exact h
    revert hu
    cases useOf us p.role <;> simp

theorem kept_full (ho : RealOK r) (hp : p.min.x ≤ p.max.x) (h : kept us p = true) (hj : p.role ≠ .jackingPoint) (s : Side2) :
    ∀ b ∈ boxesFor s (useOf us p.role) p r, b.lo.x ≤ b.hi.x := by
  have hh : (hullBox p r.extent).lo.x ≤ (hullBox p r.extent).hi.x := (min_le_left _ _).trans (hp.trans (le_max_left _ _))
  rw [kept_same hj h s .pass]
  intro b hb
  unfold boxesFor at hb
  split at hb
  · rw [List.mem_singleton.mp hb]; exact hh
  · split at hb
    · rw [List.mem_singleton.mp hb]; exact hh
    · rw [List.mem_singleton.mp hb]; exact ho.extent_full
    · rcases List.mem_append.mp hb with hb | hb
      · exact ho.filled_full b hb
      · exact ho.cover_full b hb
    · rw [List.mem_singleton.mp hb]; exact ho.extent_full
    all_goals first
      | exact absurd ‹Side2.pass = _› (by simp)
      | exact ho.filled_full b hb

theorem Pieces.nonempty (h : Pieces us p r B) (ho : RealOK r) (hk : kept us p = false) : B ≠ [] := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ ho.point
  obtain ⟨b, hb, _⟩ := h.points v hv hk
  exact List.ne_nil_of_mem hb

/-- The pieces are easier than the outer bounds. -/
theorem Pieces.pass (h : Pieces us p r B) (ho : RealOK r) (hp : p.min.x ≤ p.max.x) (hj : p.role ≠ .jackingPoint) {s : Side2}
    (hs : ∀ k, s ≠ .fail k) : Cut us (B.map p.withBox) ((boxesFor s (useOf us p.role) p r).map p.withBox) := by
  by_cases hk : kept us p = true
  · rw [h.fixed hk, kept_same hj hk .pass s]
    refine Cut.refl fun q hq => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact kept_full ho hp hk hj s b hb
  · have hk : kept us p = false := by simpa using hk
    obtain ⟨hm, hu⟩ := not_kept hk
    refine Cut.boxes hk (fun hsol => ⟨fun b hb => ?_, h.nonempty ho hk⟩) (fun hsol f hf => ?_) (h.full hk)
    · obtain ⟨c, hc, hbc⟩ := h.covered hk b hb
      have hu := hu.resolve_right hsol
      simp only [boxesFor, hm, hu, Bool.false_eq_true, ↓reduceIte]
      cases s with
      | pass => exact ⟨_, List.mem_singleton.mpr rfl, hbc.trans (ho.covered c hc)⟩
      | passFine f =>
        dsimp only
        split
        · exact ⟨c, hc, hbc⟩
        · exact ⟨_, List.mem_singleton.mpr rfl, hbc.trans (ho.covered c hc)⟩
      | fail k => exact absurd rfl (hs k)
    · refine h.filled f ?_ hk
      simp only [boxesFor, hm, hsol, Bool.false_eq_true, ↓reduceIte] at hf
      cases s with
      | pass => exact hf
      | passFine g => exact hf
      | fail k => exact absurd rfl (hs k)

/-- The inner bounds are easier than the pieces. -/
theorem Pieces.fail (h : Pieces us p r B) (ho : RealOK r) (hp : p.min.x ≤ p.max.x) (hj : p.role ≠ .jackingPoint) (k : Pick) :
    Cut us ((boxesFor (.fail k) (useOf us p.role) p r).map p.withBox) (B.map p.withBox) := by
  by_cases hk : kept us p = true
  · rw [h.fixed hk, kept_same hj hk .pass (.fail k)]
    refine Cut.refl fun q hq => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact kept_full ho hp hk hj (.fail k) b hb
  · have hk : kept us p = false := by simpa using hk
    obtain ⟨hm, hu⟩ := not_kept hk
    refine Cut.boxes hk (fun hsol => ?_) (fun hsol c hc => ?_) (fun b hb => ?_)
    · have hu := hu.resolve_right hsol
      simp only [boxesFor, hm, hu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun b hb => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        refine h.points v ?_ hk
        split at hv
        · exact hv
        · exact List.mem_of_mem_take hv
      · have := ho.point
        split
        · simpa using this
        · cases hr : r.points with
          | nil => exact absurd hr this
          | cons v vs => simp
    · simp only [boxesFor, hm, hsol, Bool.false_eq_true, ↓reduceIte]
      exact h.covered hk c hc
    · rcases hu with hu | hu <;> simp only [boxesFor, hm, hu, Bool.false_eq_true, ↓reduceIte] at hb
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        exact le_rfl
      · exact ho.cover_full b hb

/-! ## The whole design -/

/-- The design with the pieces `F` of each box that has a real part, and the pieces `G` of the parts without a box. -/
def withPieces (R ex : List RealPart) (d : Design) (F : Part → List Box) (G : RealPart → List Box) : Design :=
  { d with parts :=
      (d.parts.flatMap fun p => match realOf R p with | none => [p] | some _ => (F p).map p.withBox) ++
        ex.flatMap fun r => (G r).map r.asPart.withBox }

/-- `T` is the design with every box that has a real part replaced by pieces of that part, and the parts without a box added. -/
structure Real (R ex : List RealPart) (us : Uses) (d T : Design) : Prop where
  ok : ∀ r ∈ R ++ ex, RealOK r
  parts : ∀ p ∈ d.parts, p.min.x ≤ p.max.x
  truth : ∃ (F : Part → List Box) (G : RealPart → List Box),
    T = withPieces R ex d F G ∧
    (∀ p ∈ d.parts, ∀ r, realOf R p = some r → Pieces us p r (F p)) ∧ ∀ r ∈ ex, Pieces us r.asPart r (G r)

theorem realOf_mem {R : List RealPart} {p : Part} {r : RealPart} (h : realOf R p = some r) : r ∈ R ∧ p.role ≠ .jackingPoint := by
  unfold realOf at h
  split at h
  · exact nomatch h
  · rename_i hj; exact ⟨List.mem_of_find?_eq_some h, hj⟩

theorem Real.pass {R ex : List RealPart} {d T : Design} (h : Real R ex us d T) {s : Side2} (hs : ∀ k, s ≠ .fail k) :
    Easier us T (reshape R ex us s d) := by
  obtain ⟨F, G, rfl, hF, hG⟩ := h.truth
  refine Cut.easier ?_ rfl
  refine Cut.append (Cut.flatMap fun p hp => ?_) (Cut.flatMap fun r hr => ?_)
  · unfold reshapePart
    cases hr : realOf R p with
    | none => exact Cut.refl fun q hq => by rw [List.mem_singleton.mp hq]; exact h.parts p hp
    | some r => exact (hF p hp r hr).pass (h.ok r (List.mem_append_left _ (realOf_mem hr).1)) (h.parts p hp) (realOf_mem hr).2 hs
  · have ho := h.ok r (List.mem_append_right _ hr)
    exact (hG r hr).pass ho ho.extent_full ho.role hs

theorem Real.fail {R ex : List RealPart} {d T : Design} (h : Real R ex us d T) (k : Pick) : Easier us (reshape R ex us (.fail k) d) T := by
  obtain ⟨F, G, rfl, hF, hG⟩ := h.truth
  refine Cut.easier ?_ rfl
  refine Cut.append (Cut.flatMap fun p hp => ?_) (Cut.flatMap fun r hr => ?_)
  · unfold reshapePart
    cases hr : realOf R p with
    | none => exact Cut.refl fun q hq => by rw [List.mem_singleton.mp hq]; exact h.parts p hp
    | some r => exact (hF p hp r hr).fail (h.ok r (List.mem_append_left _ (realOf_mem hr).1)) (h.parts p hp) (realOf_mem hr).2 k
  · have ho := h.ok r (List.mem_append_right _ hr)
    exact (hG r hr).fail ho ho.extent_full ho.role k

end Fsae
