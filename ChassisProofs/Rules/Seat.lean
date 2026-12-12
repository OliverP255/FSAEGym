import ChassisProofs.Rules.Envelope

/-!
# T.1.5.1: statement and proof

"The lowest structural tube" is read among the tubes under the seat, each
measured only where it is under the seat: over its solid points (within the
radius of the centreline, normal to it) whose x lies in the seat's x range.
Only passes are claimed: a seat failing (a) is reported undetermined, because
(b), a side impact size tube under the seat, is not formalised.
-/

namespace Chassis

/-- The solid points of `m` that lie over the seat in side view. -/
def UnderSet (d : Design) (seat : Part) (m : Member) : Set RV :=
  {q | ∃ s ∈ m.segments, ∃ p ∈ pieceSet d s, ∃ w : RV, 0 ≤ (m.r : ℝ) ∧
    w.x * (tangentR d s p).x + w.y * (tangentR d s p).y + w.z * (tangentR d s p).z = 0 ∧
    w.x ^ 2 + w.y ^ 2 + w.z ^ 2 ≤ (m.r : ℝ) ^ 2 ∧ q = p + w ∧ (seat.min.x : ℝ) ≤ q.x ∧ q.x ≤ seat.max.x}

/-- `m` reaches as low under the seat as any tube in `ms` does there. -/
def LowestIn (d : Design) (seat : Part) (ms : List Member) (m : Member) : Prop :=
  ∀ m' ∈ ms, ∀ q' ∈ UnderSet d seat m', ∃ q ∈ UnderSet d seat m, q.z ≤ q'.z

/-- (a): for every seat, the lowest structural tube under it is nowhere above its bottom where it
is under it: every tube that is lowest is, or (when tubes tie for the lowest point) one that is
lowest is. -/
def T_1_5_1.Spec (d : Design) : Prop :=
  ∀ seat ∈ partsWith d .seat,
    (∀ m ∈ underSeat d seat, LowestIn d seat (underSeat d seat) m → ∀ s ∈ m.segments, SeatSegP d seat m s) ∨
    (∃ m ∈ underSeat d seat, LowestIn d seat (underSeat d seat) m ∧ ∀ s ∈ m.segments, SeatSegP d seat m s)

/-! ## Lists -/

theorem foldl_min_le_init (l : List ℚ) (i : ℚ) : l.foldl min i ≤ i := by
  induction l generalizing i with
  | nil => exact le_refl _
  | cons x xs ih => exact le_trans (ih _) (min_le_left _ _)

theorem foldl_min_le (l : List ℚ) (i : ℚ) : ∀ x ∈ l, l.foldl min i ≤ x := by
  induction l generalizing i with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (foldl_min_le_init _ _) (min_le_right _ _)
    · exact ih _ x hx

theorem foldl_min_mem (l : List ℚ) (i : ℚ) : l.foldl min i = i ∨ l.foldl min i ∈ l := by
  induction l generalizing i with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min i y) with h | h
    · rw [h]; rcases min_choice i y with h' | h' <;> simp [h']
    · right; right; exact h

theorem optMin_le {l : List ℚ} {v : ℚ} (h : optMin l = some v) : ∀ x ∈ l, v ≤ x := by
  cases l with
  | nil => simp [optMin] at h
  | cons y ys =>
    simp only [optMin, Option.some.injEq] at h
    subst h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact foldl_min_le_init _ _
    · exact foldl_min_le _ _ x hx

theorem optMin_mem {l : List ℚ} {v : ℚ} (h : optMin l = some v) : v ∈ l := by
  cases l with
  | nil => simp [optMin] at h
  | cons y ys =>
    simp only [optMin, Option.some.injEq] at h
    subst h
    rcases foldl_min_mem ys y with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

theorem mapM_some {f : α → Option β} {l : List α} {bs : List β} (h : l.mapM f = some bs) :
    ∀ x ∈ l, ∃ y ∈ bs, f x = some y := by
  induction l generalizing bs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys =>
        simp [hx, hxs] at h
        subst h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨y, List.mem_cons_self, hx⟩
        · obtain ⟨w, hw, hfw⟩ := ih hxs z hz
          exact ⟨w, List.mem_cons_of_mem _ hw, hfw⟩

/-! ## Clipping a centreline to an x window -/

theorem clipT_spec (a b : Vec3) (lo hi : ℚ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h1 : (lo : ℝ) ≤ a.x + t * (b.x - a.x)) (h2 : (a.x : ℝ) + t * (b.x - a.x) ≤ hi) :
    ∃ l h : ℚ, clipT a b lo hi = some (l, h) ∧ (l : ℝ) ≤ t ∧ t ≤ h := by
  unfold clipT
  by_cases hdx : b.x - a.x = 0
  · have hdx' : ((b.x : ℝ) - a.x) = 0 := by exact_mod_cast hdx
    rw [hdx'] at h1 h2
    simp only [mul_zero, add_zero] at h1 h2
    have c : lo ≤ a.x ∧ a.x ≤ hi := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    simp only [hdx, ↓reduceIte, c, and_self]
    exact ⟨0, 1, rfl, by simpa using t0, by simpa using t1⟩
  · simp only [hdx, ↓reduceIte]
    set dx := b.x - a.x
    have hdxe : ((dx : ℚ) : ℝ) = (b.x : ℝ) - a.x := by simp [dx]
    have key : min (((lo - a.x) / dx : ℚ) : ℝ) (((hi - a.x) / dx : ℚ) : ℝ) ≤ t ∧
        t ≤ max (((lo - a.x) / dx : ℚ) : ℝ) (((hi - a.x) / dx : ℚ) : ℝ) := by
      push_cast
      rw [hdxe]
      rcases lt_or_gt_of_ne (show (b.x : ℝ) - a.x ≠ 0 by rw [← hdxe]; exact_mod_cast hdx) with hn | hp
      · constructor
        · exact le_trans (min_le_right _ _) (by rw [div_le_iff_of_neg hn]; linarith)
        · exact le_trans (by rw [le_div_iff_of_neg hn]; linarith) (le_max_left _ _)
      · constructor
        · exact le_trans (min_le_left _ _) (by rw [div_le_iff₀ hp]; linarith)
        · exact le_trans (by rw [le_div_iff₀ hp]; linarith) (le_max_right _ _)
    have hl : ((max 0 (min ((lo - a.x) / dx) ((hi - a.x) / dx)) : ℚ) : ℝ) ≤ t := by
      push_cast; exact max_le t0 (by push_cast at key; exact key.1)
    have hh : t ≤ ((min 1 (max ((lo - a.x) / dx) ((hi - a.x) / dx)) : ℚ) : ℝ) := by
      push_cast; exact le_min t1 (by push_cast at key; exact key.2)
    have hle : max 0 (min ((lo - a.x) / dx) ((hi - a.x) / dx)) ≤ min 1 (max ((lo - a.x) / dx) ((hi - a.x) / dx)) := by
      exact_mod_cast le_trans hl hh
    exact ⟨_, _, by simp only [hle, ↓reduceIte], hl, hh⟩

theorem zAt_min_le (a b : Vec3) {l h : ℚ} {t : ℝ} (hl : (l : ℝ) ≤ t) (hh : t ≤ h) :
    ((min (zAt a b l) (zAt a b h) : ℚ) : ℝ) ≤ a.z + t * (b.z - a.z) := by
  simp only [zAt]
  push_cast
  rcases le_total 0 ((b.z : ℝ) - a.z) with hs | hs
  · exact le_trans (min_le_left _ _) (by nlinarith)
  · exact le_trans (min_le_right _ _) (by nlinarith)

/-! ## The tube solid within its surface extremes -/

theorem solid_le_seg (d : Design) (e : Dir) (s : Segment) (ρ : ℚ) {p w : RV} (hp : p ∈ pieceSet d s)
    (hr : 0 ≤ (ρ : ℝ)) (hperp : w.x * (tangentR d s p).x + w.y * (tangentR d s p).y + w.z * (tangentR d s p).z = 0)
    (hw : w.x ^ 2 + w.y ^ 2 + w.z ^ 2 ≤ (ρ : ℝ) ^ 2) : e.dotR (p + w) ≤ (pairsSupI d e [(ρ, s)]).hi := by
  have hv : edgeR e ((ρ : ℚ) : ℝ) p (tangentR d s p) ∈ pairsVals d e [(ρ, s)] := ⟨(ρ, s), by simp, p, hp, rfl⟩
  have h1 := le_pairsSupI_hi d e _ hv
  have h2 := dotR_w_le e (tangentR d s p) w _ hr hperp hw
  rw [dotR_add]
  simp only [edgeR] at h1
  linarith

/-! ## Bounds under the seat -/

/-- A witness: a point of the tube's solid over the seat at the reported height. -/
theorem segUnderHi_witness (d : Design) (seat : Part) (m : Member) {s : Segment} (hs : s ∈ m.segments) {hv : ℚ}
    (h : segUnderHi d seat m s = some hv) : ∃ q ∈ UnderSet d seat m, q.z = hv := by
  cases s with
  | arc i v j => simp [segUnderHi] at h
  | line i j =>
    simp only [segUnderHi] at h
    split at h
    · simp at h
    · rename_i l hh _
      generalize (if zAt (d.pos i) (d.pos j) l ≤ zAt (d.pos i) (d.pos j) hh then l else hh) = t at h
      set a := d.pos i
      set b := d.pos j
      by_cases hc : 0 ≤ t ∧ t ≤ 1 ∧ seat.min.x ≤ a.x + t * (b.x - a.x) ∧ a.x + t * (b.x - a.x) ≤ seat.max.x ∧ 0 ≤ m.r
      · simp only [hc, decide_true, and_self, ↓reduceIte, Option.some.injEq] at h
        obtain ⟨t0, t1, x1, x2, hr⟩ := hc
        have hr' : (0 : ℝ) ≤ m.r := by exact_mod_cast hr
        have hp : (⟨(a.x : ℝ) + t * (b.x - a.x), (a.y : ℝ) + t * (b.y - a.y), (a.z : ℝ) + t * (b.z - a.z)⟩ : RV) ∈
            pieceSet d (.line i j) :=
          ⟨t, by exact_mod_cast t0, by exact_mod_cast t1, by ext <;> simp [RV.smul, Segment.a, Segment.b, Segment.start, Segment.stop, a, b]⟩
        have htan : tangentR d (.line i j) ⟨(a.x : ℝ) + t * (b.x - a.x), (a.y : ℝ) + t * (b.y - a.y),
            (a.z : ℝ) + t * (b.z - a.z)⟩ = ⟨(b.x : ℝ) - a.x, (b.y : ℝ) - a.y, (b.z : ℝ) - a.z⟩ := by
          ext <;> simp [tangentR, Segment.a, Segment.b, Segment.start, Segment.stop, Vec3.toR, a, b]
        by_cases hlev : a.z = b.z
        · refine ⟨_, ⟨.line i j, hs, _, hp, ⟨0, 0, -(m.r : ℝ)⟩, hr', ?_, ?_, rfl, ?_, ?_⟩, ?_⟩
          · rw [htan]; have : (b.z : ℝ) - a.z = 0 := by rw [hlev]; ring
            simp [this]
          · simp
          · simp; exact_mod_cast x1
          · simp; exact_mod_cast x2
          · rw [← h]; simp [zAt, hlev]; ring
        · refine ⟨_, ⟨.line i j, hs, _, hp, ⟨0, 0, 0⟩, hr', by simp, by simp; positivity, rfl, ?_, ?_⟩, ?_⟩
          · simp; exact_mod_cast x1
          · simp; exact_mod_cast x2
          · rw [← h]; simp [zAt, hlev]
      · simp [hc] at h

theorem underHi_witness (d : Design) (seat : Part) (m : Member) {hv : ℚ} (h : underHi d seat m = some hv) :
    ∃ q ∈ UnderSet d seat m, q.z = hv := by
  have hm := optMin_mem h
  obtain ⟨s, hs, hsv⟩ := List.mem_filterMap.mp hm
  exact segUnderHi_witness d seat m hs hsv

theorem underLo_le (d : Design) (seat : Part) (m : Member) {lo : ℚ} (h : underLo d seat m = some lo) :
    ∀ q ∈ UnderSet d seat m, (lo : ℝ) ≤ q.z := by
  unfold underLo at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i bs hbs
      have hlo := optMin_le h
      rintro q ⟨s, hs, p, hp, w, hr', hperp, hw, rfl, qx1, qx2⟩
      obtain ⟨o, ho, hso⟩ := mapM_some hbs s hs
      have hwx := abs_le_of_sq w.x _ hr' (by nlinarith [sq_nonneg w.y, sq_nonneg w.z])
      have hwz := abs_le_of_sq w.z _ hr' (by nlinarith [sq_nonneg w.x, sq_nonneg w.y])
      cases s with
      | line i j =>
        obtain ⟨t, t0, t1, rfl⟩ := hp
        simp only [RV.smul, Segment.a, Segment.b, Segment.start, Segment.stop, Vec3.toR, RV.add_x, RV.add_z, RV.sub_x, RV.sub_z] at qx1 qx2 ⊢
        obtain ⟨l, hh, hclip, hl, hh'⟩ := clipT_spec (d.pos i) (d.pos j) (seat.min.x - m.r) (seat.max.x + m.r) t0 t1
          (by push_cast; linarith) (by push_cast; linarith)
        simp only [segUnderLo, hclip, Option.some.injEq] at hso
        subst hso
        have hle := hlo _ (List.mem_filterMap.mpr ⟨_, ho, rfl⟩)
        have hz := zAt_min_le (d.pos i) (d.pos j) hl hh'
        have : (lo : ℝ) ≤ ((min (zAt (d.pos i) (d.pos j) l) (zAt (d.pos i) (d.pos j) hh) - m.r : ℚ) : ℝ) := by
          exact_mod_cast hle
        push_cast at this hz
        linarith [min_le_left ((zAt (d.pos i) (d.pos j) l : ℚ) : ℝ) ((zAt (d.pos i) (d.pos j) hh : ℚ) : ℝ)]
      | arc i v j =>
        simp only [segUnderLo] at hso
        split at hso
        · simp at hso
        · rename_i hmeets
          exfalso
          have hf := solid_le_seg d .fwd (.arc i v j) m.r hp hr' hperp hw
          have hb := solid_le_seg d .back (.arc i v j) m.r hp hr' hperp hw
          simp only [Dir.dotR, Dir.fwd, Dir.back, Bool.false_eq_true, ite_false, ite_true] at hf hb
          simp only [arcXMeets, decide_eq_true_eq, not_and_or, not_le] at hmeets
          rcases hmeets with hm | hm
          · have : ((seat.max.x : ℚ) : ℝ) < ((-(pairsSupI d Dir.back [(m.r, .arc i v j)]).hi : ℚ) : ℝ) := by
              exact_mod_cast hm
            push_cast at this; simp only [Dir.back, RV.add_x] at this qx2 hb; linarith
          · have : (((pairsSupI d Dir.fwd [(m.r, .arc i v j)]).hi : ℚ) : ℝ) < ((seat.min.x : ℚ) : ℝ) := by
              exact_mod_cast hm
            simp only [Dir.fwd, RV.add_x] at this qx1 hf; linarith

/-! ## The check -/

theorem seatMember_yes (d : Design) (seat : Part) (m : Member) (h : seatMemberTri d seat m = .yes) :
    LowestIn d seat (underSeat d seat) m → ∀ s ∈ m.segments, SeatSegP d seat m s := by
  unfold seatMemberTri at h
  intro hl s hs
  split at h
  · rename_i hm
    exfalso
    simp only [Bool.not_eq_true', mayBeLowest] at hm
    split at hm
    · simp at hm
    · rename_i lo hlo
      simp only [Bool.not_eq_false', List.any_eq_true] at hm
      obtain ⟨m', hm', hcmp⟩ := hm
      split at hcmp
      · rename_i hv hhi
        simp only [decide_eq_true_eq] at hcmp
        obtain ⟨q', hq', hq'z⟩ := underHi_witness d seat m' hhi
        obtain ⟨q, hq, hqz⟩ := hl m' hm' q' hq'
        have := underLo_le d seat m hlo q hq
        have hlt : (hv : ℝ) < lo := by exact_mod_cast hcmp
        rw [hq'z] at hqz
        linarith
      · simp at hcmp
  · exact seatSeg_yes d seat m s (Tri.all_yes h s hs)

theorem shownLowest_spec (d : Design) (seat : Part) {ms : List Member} {m : Member}
    (h : shownLowest d seat ms m = true) : LowestIn d seat ms m := by
  unfold shownLowest at h
  split at h
  · simp at h
  · rename_i hv hhi
    intro m' hm' q' hq'
    obtain ⟨q, hq, hqz⟩ := underHi_witness d seat m hhi
    have hm'' := List.all_eq_true.mp h m' hm'
    split at hm''
    · rename_i lo hlo
      simp only [decide_eq_true_eq] at hm''
      have := underLo_le d seat m' hlo q' hq'
      have hle : (hv : ℝ) ≤ lo := by exact_mod_cast hm''
      exact ⟨q, hq, by rw [hqz]; linarith⟩
    · simp at hm''

theorem seatTri_yes (d : Design) (seat : Part) (h : seatTri d seat = .yes) :
    (∀ m ∈ underSeat d seat, LowestIn d seat (underSeat d seat) m → ∀ s ∈ m.segments, SeatSegP d seat m s) ∨
    (∃ m ∈ underSeat d seat, LowestIn d seat (underSeat d seat) m ∧ ∀ s ∈ m.segments, SeatSegP d seat m s) := by
  unfold seatTri at h
  split at h
  · simp at h
  · split at h
    · rename_i hany
      obtain ⟨m, hm, hp⟩ := List.any_eq_true.mp hany
      simp only [lowestPasses, Bool.and_eq_true, beq_iff_eq] at hp
      exact Or.inr ⟨m, hm, shownLowest_spec d seat hp.1,
        fun s hs => seatSeg_yes d seat m s (Tri.all_yes hp.2 s hs)⟩
    · exact Or.inl fun m hm => seatMember_yes d seat m (Tri.all_yes h m hm)

theorem T_1_5_1.decides (d : Design) : Decides (T_1_5_1.decide d) (T_1_5_1.Spec d) := by
  show Decides (if (partsWith d .seat).isEmpty then .unknown else (seatATri d).softenNo true) _
  split
  · exact Decides.unknown _
  · exact Decides.ofYes fun h seat hs => seatTri_yes d seat (Tri.all_yes h seat hs)

end Chassis
