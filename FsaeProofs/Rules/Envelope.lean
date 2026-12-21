import ChassisProofs.Rules.Cockpit

/-!
# IC.1.2: statement and proof

The Tire Surface Envelope in each view is the convex hull of the Main Hoop's
solid tube and the tyres (discs in side view, rectangles in front view), as
sets in ℝ². A pass is proved from triangles of points that lie in the envelope;
a fail from a line separating a corner from every point of the envelope.
-/

namespace Chassis

def P2.toR (p : P2) : ℝ × ℝ := ((p.u : ℝ), (p.v : ℝ))

/-- The Main Hoop's solid tube: centreline points `p` plus `w` normal to the
centreline there, with `|w| ≤ od/2`. -/
def HoopSolid (d : Design) : Set RV :=
  {q | ∃ m ∈ mainHoops d, ∃ s ∈ m.segments, ∃ p ∈ pieceSet d s, ∃ w : RV, 0 ≤ (m.r : ℝ) ∧
    w.x * (tangentR d s p).x + w.y * (tangentR d s p).y + w.z * (tangentR d s p).z = 0 ∧
    w.x ^ 2 + w.y ^ 2 + w.z ^ 2 ≤ (m.r : ℝ) ^ 2 ∧ q = p + w}

/-- A tyre in side view: the disc of its outer circle (axle along y). -/
def tyreSide (w : Wheel) : Set (ℝ × ℝ) :=
  {q | (q.1 - w.center.x) ^ 2 + (q.2 - w.center.z) ^ 2 ≤ (w.radius : ℝ) ^ 2}

/-- A tyre in front view: width by diameter. -/
def tyreFront (w : Wheel) : Set (ℝ × ℝ) :=
  {q | (w.center.y : ℝ) - w.width / 2 ≤ q.1 ∧ q.1 ≤ w.center.y + w.width / 2 ∧
       (w.center.z : ℝ) - w.radius ≤ q.2 ∧ q.2 ≤ w.center.z + w.radius}

def SideEnv (d : Design) : Set (ℝ × ℝ) :=
  {q | (∃ w ∈ d.wheels, q ∈ tyreSide w) ∨ ∃ h ∈ HoopSolid d, q = (h.x, h.z)}

def FrontEnv (d : Design) : Set (ℝ × ℝ) :=
  {q | (∃ w ∈ d.wheels, q ∈ tyreFront w) ∨ ∃ h ∈ HoopSolid d, q = (h.y, h.z)}

/-- The rectangle `lo..hi` lies in the convex hull of `S`. -/
def RectIn (S : Set (ℝ × ℝ)) (lo hi : P2) : Prop :=
  ∀ u v : ℝ, (lo.u : ℝ) ≤ u → u ≤ hi.u → (lo.v : ℝ) ≤ v → v ≤ hi.v → (u, v) ∈ convexHull ℝ S

/-- Every part tagged airIntake or fuelSystem is inside the Tire Surface Envelope in
side view (x, z) and in front view (y, z). -/
def IC_1_2.Spec (d : Design) : Prop :=
  mainHoops d ≠ [] → wheelsAlongY d = true → ∀ p ∈ envelopeItems d,
    p.min.x ≤ p.max.x → p.min.y ≤ p.max.y → p.min.z ≤ p.max.z →
    RectIn (SideEnv d) ⟨p.min.x, p.min.z⟩ ⟨p.max.x, p.max.z⟩ ∧
    RectIn (FrontEnv d) ⟨p.min.y, p.min.z⟩ ⟨p.max.y, p.max.z⟩

/-! ## Small facts -/

theorem unitPts_norm (n : ℕ) : ∀ x ∈ unitPts n, x.1 ^ 2 + x.2 ^ 2 = 1 := by
  intro x hx
  simp only [unitPts, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨k, _, hx⟩ := hx
  have h : (1 + ((k : ℚ) / n) ^ 2) ≠ 0 := by positivity
  rcases hx with rfl | rfl | rfl | rfl <;> (field_simp; ring)

theorem foldl_max_ge_init (l : List ℚ) (i : ℚ) : i ≤ l.foldl max i := by
  induction l generalizing i with
  | nil => exact le_refl _
  | cons x xs ih => exact le_trans (le_max_left _ _) (ih _)

theorem le_foldl_max (l : List ℚ) (i : ℚ) : ∀ x ∈ l, x ≤ l.foldl max i := by
  induction l generalizing i with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init _ _)
    · exact ih _ x hx

theorem mul_le_max {w lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : w * x ≤ max (w * lo) (w * hi) := by
  rcases le_total 0 w with hw | hw
  · exact le_trans (mul_le_mul_of_nonneg_left h2 hw) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

theorem boxMax_ge (w : P2) (b : Bounds) {x y : ℝ} (hx1 : (b.lo.u : ℝ) ≤ x) (hx2 : x ≤ b.hi.u)
    (hy1 : (b.lo.v : ℝ) ≤ y) (hy2 : y ≤ b.hi.v) : (w.u : ℝ) * x + w.v * y ≤ (boxMax w b : ℚ) := by
  have a := mul_le_max (w := (w.u : ℝ)) hx1 hx2
  have c := mul_le_max (w := (w.v : ℝ)) hy1 hy2
  simp only [boxMax, Rat.cast_add, Rat.cast_max, Rat.cast_mul]
  linarith

/-! ## Triangles: a pass certificate -/

theorem inTri_mem {S : Set (ℝ × ℝ)} {a b c p : P2} (h : inTri a b c p = true)
    (ha : a.toR ∈ S) (hb : b.toR ∈ S) (hc : c.toR ∈ S) : p.toR ∈ convexHull ℝ S := by
  unfold inTri at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hdet
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    set D := cross2 a b c
    set X := cross2 a p c
    set Y := cross2 a b p
    set lb := X / D
    set lc := Y / D
    have ku : p.u * D = (D - X - Y) * a.u + X * b.u + Y * c.u := by simp only [D, X, Y, cross2]; ring
    have kv : p.v * D = (D - X - Y) * a.v + X * b.v + Y * c.v := by simp only [D, X, Y, cross2]; ring
    have eu : p.u = (1 - lb - lc) * a.u + lb * b.u + lc * c.u := by
      simp only [lb, lc]; field_simp; linear_combination ku
    have ev : p.v = (1 - lb - lc) * a.v + lb * b.v + lc * c.v := by
      simp only [lb, lc]; field_simp; linear_combination kv
    have hconv := convex_convexHull ℝ S
    have hA := subset_convexHull ℝ S ha
    have hB := subset_convexHull ℝ S hb
    have hC := subset_convexHull ℝ S hc
    have hsum : (1 - lb - lc : ℝ) + lb + lc = 1 := by ring
    have := hconv.sum_mem (t := Finset.univ) (w := ![((1 - lb - lc : ℚ) : ℝ), (lb : ℝ), (lc : ℝ)])
      (z := ![a.toR, b.toR, c.toR])
      (by
        have h0 : (0 : ℝ) ≤ ((1 - lb - lc : ℚ) : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ 1 - lb - lc)
        have h1' : (0 : ℝ) ≤ (lb : ℝ) := by exact_mod_cast h1
        have h2' : (0 : ℝ) ≤ (lc : ℝ) := by exact_mod_cast h2
        intro i _; fin_cases i
        · exact h0
        · exact h1'
        · exact h2')
      (by simp [Fin.sum_univ_three]; push_cast; ring)
      (by intro i _; fin_cases i <;> simp [hA, hB, hC])
    convert this using 1
    simp only [Fin.sum_univ_three, P2.toR]
    ext <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, P2.toR] <;> push_cast [eu, ev] <;> ring

/-! ## Separating lines: a fail certificate -/

theorem not_mem_of_sep {S : Set (ℝ × ℝ)} {p : P2} {w1 w2 B : ℝ}
    (hS : ∀ q ∈ S, w1 * q.1 + w2 * q.2 ≤ B) (hp : B < w1 * p.u + w2 * p.v) : p.toR ∉ convexHull ℝ S := by
  intro hm
  have hconv : Convex ℝ {q : ℝ × ℝ | w1 * q.1 + w2 * q.2 ≤ B} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    have e1 : w1 * (a * x.1 + b * y.1) + w2 * (a * x.2 + b * y.2) =
        a * (w1 * x.1 + w2 * x.2) + b * (w1 * y.1 + w2 * y.2) := by ring
    have e2 : a * B + b * B = B := by rw [← add_mul, hab, one_mul]
    rw [e1]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have h3 : w1 * (p.u : ℝ) + w2 * p.v ≤ B := convexHull_min (fun q hq => hS q hq) hconv hm
  linarith

/-- In 2D, `w · d ≤ |w| |d|`. -/
theorem dot_le_norm {w1 w2 d1 d2 n R : ℝ} (hn : 0 ≤ n) (hnn : n ^ 2 = w1 ^ 2 + w2 ^ 2)
    (hd : d1 ^ 2 + d2 ^ 2 ≤ R ^ 2) : w1 * d1 + w2 * d2 ≤ n * |R| := by
  have cs : (w1 * d1 + w2 * d2) ^ 2 ≤ (n * |R|) ^ 2 := by
    have : (w1 * d1 + w2 * d2) ^ 2 + (w1 * d2 - w2 * d1) ^ 2 = (w1 ^ 2 + w2 ^ 2) * (d1 ^ 2 + d2 ^ 2) := by ring
    rw [mul_pow, sq_abs, hnn]
    nlinarith [sq_nonneg (w1 * d2 - w2 * d1), sq_nonneg w1, sq_nonneg w2]
  have : 0 ≤ n * |R| := mul_nonneg hn (abs_nonneg R)
  nlinarith [sq_nonneg (w1 * d1 + w2 * d2 - n * |R|)]

/-! ## The hoop's solid lies within its proved surface extremes -/

/-- The component of `w` along an axis is at most `r` times how far the circle
normal to `t` reaches in that direction. -/
theorem comp_le (wa wb wc ta tb tc r : ℝ) (hr : 0 ≤ r) (hperp : wa * ta + wb * tb + wc * tc = 0)
    (hw : wa ^ 2 + wb ^ 2 + wc ^ 2 ≤ r ^ 2) :
    |wa| ≤ r * Real.sqrt (1 - ta ^ 2 / (ta ^ 2 + tb ^ 2 + tc ^ 2)) := by
  by_cases hT : ta ^ 2 + tb ^ 2 + tc ^ 2 = 0
  · rw [hT, div_zero, sub_zero, Real.sqrt_one, mul_one]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg wb, sq_nonneg wc])
  · have hTpos : 0 < ta ^ 2 + tb ^ 2 + tc ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hT)
    have key : wa ^ 2 * (ta ^ 2 + tb ^ 2 + tc ^ 2) ≤ r ^ 2 * (tb ^ 2 + tc ^ 2) := by
      have e : wa * ta = -(wb * tb + wc * tc) := by linarith
      have cs : (wb * tb + wc * tc) ^ 2 ≤ (wb ^ 2 + wc ^ 2) * (tb ^ 2 + tc ^ 2) := by
        nlinarith [sq_nonneg (wb * tc - wc * tb)]
      have : wa ^ 2 * ta ^ 2 = (wb * tb + wc * tc) ^ 2 := by rw [← mul_pow, e, neg_sq]
      nlinarith [sq_nonneg tb, sq_nonneg tc]
    have hX : wa ^ 2 ≤ r ^ 2 * (1 - ta ^ 2 / (ta ^ 2 + tb ^ 2 + tc ^ 2)) := by
      rw [one_sub_div hT, mul_div_assoc', le_div_iff₀ hTpos]
      nlinarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r)]
    exact Real.sqrt_le_sqrt hX

theorem dotR_add (e : Dir) (p w : RV) : e.dotR (p + w) = e.dotR p + e.dotR w := by
  cases e with
  | mk ax ng => cases ax <;> cases ng <;> simp [Dir.dotR] <;> ring

theorem dotR_w_le (e : Dir) (t w : RV) (r : ℝ) (hr : 0 ≤ r) (hperp : w.x * t.x + w.y * t.y + w.z * t.z = 0)
    (hw : w.x ^ 2 + w.y ^ 2 + w.z ^ 2 ≤ r ^ 2) : e.dotR w ≤ r * kR e t := by
  have hn : RV.normSq t = t.x ^ 2 + t.y ^ 2 + t.z ^ 2 := by simp [RV.normSq, RV.dot]; ring
  cases e with
  | mk ax ng =>
    cases ax
    · have := comp_le w.x w.y w.z t.x t.y t.z r hr hperp hw
      cases ng <;> simp only [Dir.dotR, kR, hn, Bool.false_eq_true, ite_false, ite_true, neg_sq] at this ⊢ <;>
        linarith [le_abs_self w.x, neg_abs_le w.x]
    · have := comp_le w.y w.x w.z t.y t.x t.z r hr (by linarith) (by linarith)
      have h2 : t.y ^ 2 + t.x ^ 2 + t.z ^ 2 = t.x ^ 2 + t.y ^ 2 + t.z ^ 2 := by ring
      rw [h2] at this
      cases ng <;> simp only [Dir.dotR, kR, hn, Bool.false_eq_true, ite_false, ite_true, neg_sq] at this ⊢ <;>
        linarith [le_abs_self w.y, neg_abs_le w.y]
    · have := comp_le w.z w.x w.y t.z t.x t.y r hr (by linarith) (by linarith)
      have h2 : t.z ^ 2 + t.x ^ 2 + t.y ^ 2 = t.x ^ 2 + t.y ^ 2 + t.z ^ 2 := by ring
      rw [h2] at this
      cases ng <;> simp only [Dir.dotR, kR, hn, Bool.false_eq_true, ite_false, ite_true, neg_sq] at this ⊢ <;>
        linarith [le_abs_self w.z, neg_abs_le w.z]

theorem le_pairsSupI_hi (d : Design) (e : Dir) (l : List (ℚ × Segment)) {v : ℝ} (hv : v ∈ pairsVals d e l) :
    v ≤ (pairsSupI d e l).hi := by
  by_cases hl : l = []
  · subst hl; simp [pairsVals] at hv
  · have hb := setBound_maxIs (l.map fun x => (pieceVals d e x.1 x.2, pieceSupI d e x.1 x.2))
      (by simpa using hl) (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact pieceBound d e x.1 x.2)
    have hmap : (l.map fun x => (pieceVals d e x.1 x.2, pieceSupI d e x.1 x.2)).map (·.2) =
        l.map fun x => pieceSupI d e x.1 x.2 := by simp [List.map_map]
    rw [hmap] at hb
    have hset : {v | ∃ x ∈ l.map (fun x => (pieceVals d e x.1 x.2, pieceSupI d e x.1 x.2)), v ∈ x.1} =
        pairsVals d e l := by
      ext v; simp [pairsVals, pieceVals]
    rw [hset] at hb
    unfold pairsSupI
    exact hb.1 v hv

theorem hoop_le (d : Design) (e : Dir) {q : RV} (hq : q ∈ HoopSolid d) :
    e.dotR q ≤ (pairsSupI d e (membersPairs 1 (mainHoops d))).hi := by
  obtain ⟨m, hm, s, hs, p, hp, w, hr, hperp, hw, rfl⟩ := hq
  have hv : edgeR e (((1 : ℚ) * m.r : ℚ) : ℝ) p (tangentR d s p) ∈ pairsVals d e (membersPairs 1 (mainHoops d)) := by
    refine ⟨((1 : ℚ) * m.r, s), ?_, p, hp, rfl⟩
    simp only [membersPairs, Member.pairs, List.mem_flatMap, List.mem_map]
    exact ⟨m, hm, s, hs, rfl⟩
  have h1 := le_pairsSupI_hi d e _ hv
  have h2 := dotR_w_le e (tangentR d s p) w _ hr hperp hw
  rw [dotR_add]
  simp only [edgeR, one_mul] at h1
  push_cast at h1
  linarith

/-! ## Inner points lie in the envelope -/

theorem rabsQ_cast (q : ℚ) : ((rabsQ q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold rabsQ
  split
  · rename_i h; have : (q : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg this]; push_cast; ring
  · rename_i h; have : (0 : ℝ) ≤ q := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg this]

theorem discPts_mem (w : Wheel) : ∀ q ∈ discPts w.center.x w.center.z w.radius, q.toR ∈ tyreSide w := by
  intro q hq
  simp only [discPts, List.mem_map] at hq
  obtain ⟨⟨c, sn⟩, hcs, rfl⟩ := hq
  have h1 := unitPts_norm circleN _ hcs
  have h1' : (c : ℝ) ^ 2 + (sn : ℝ) ^ 2 = 1 := by exact_mod_cast h1
  simp only [tyreSide, Set.mem_setOf_eq, P2.toR]
  push_cast
  nlinarith [h1']

theorem toR_add_smul (p u : Vec3) (r : ℚ) :
    (p + Vec3.smul r u).toR = p.toR + ⟨(r : ℝ) * u.x, (r : ℝ) * u.y, (r : ℝ) * u.z⟩ := by
  have hx : (p + Vec3.smul r u).x = p.x + r * u.x := rfl
  have hy : (p + Vec3.smul r u).y = p.y + r * u.y := rfl
  have hz : (p + Vec3.smul r u).z = p.z + r * u.z := rfl
  ext <;> simp [Vec3.toR, hx, hy, hz]

theorem solidPts_mem (d : Design) (m : Member) (hm : m ∈ mainHoops d) :
    ∀ v ∈ solidPts d m, v.toR ∈ HoopSolid d := by
  intro v hv
  unfold solidPts at hv
  split at hv
  · simp at hv
  · rename_i hod
    have hr : (0 : ℝ) ≤ (m.r : ℝ) := by
      have : (0 : ℚ) ≤ m.r := by unfold Member.r; linarith [not_lt.mp hod]
      exact_mod_cast this
    simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filter, List.mem_nil_iff, or_false] at hv
    obtain ⟨s, hs, p, hp, hv⟩ := hv
    have hpS : p.toR ∈ pieceSet d s := by
      rcases hp with rfl | rfl
      · exact a_mem_pieceSet d s
      · exact b_mem_pieceSet d s
    have ht := tangentR_toR d s p
    rcases hv with rfl | ⟨u, ⟨hu, hperp⟩, rfl⟩
    · refine ⟨m, hm, s, hs, v.toR, hpS, ⟨0, 0, 0⟩, hr, by simp, by simp; positivity, by ext <;> simp⟩
    · have hperp' : u.dot (s.tangentAt d p) = 0 := by simpa using hperp
      have hdot : ((u.dot (s.tangentAt d p) : ℚ) : ℝ) = 0 := by exact_mod_cast hperp'
      simp only [Vec3.dot] at hdot
      push_cast at hdot
      have hunit : u.x ^ 2 + u.y ^ 2 + u.z ^ 2 = 1 := by
        simp only [axes, List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hunit' : (u.x : ℝ) ^ 2 + (u.y : ℝ) ^ 2 + (u.z : ℝ) ^ 2 = 1 := by exact_mod_cast hunit
      refine ⟨m, hm, s, hs, p.toR, hpS, ⟨(m.r : ℝ) * u.x, (m.r : ℝ) * u.y, (m.r : ℝ) * u.z⟩, hr, ?_, ?_,
        toR_add_smul p u m.r⟩
      · rw [ht]; simp only [Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
        have : (m.r : ℝ) * u.x * (s.tangentAt d p).x + (m.r : ℝ) * u.y * (s.tangentAt d p).y +
            (m.r : ℝ) * u.z * (s.tangentAt d p).z =
            (m.r : ℝ) * (u.x * (s.tangentAt d p).x + u.y * (s.tangentAt d p).y + u.z * (s.tangentAt d p).z) := by ring
        rw [this, hdot, mul_zero]
      · have : ((m.r : ℝ) * u.x) ^ 2 + ((m.r : ℝ) * u.y) ^ 2 + ((m.r : ℝ) * u.z) ^ 2 =
            (m.r : ℝ) ^ 2 * ((u.x : ℝ) ^ 2 + (u.y : ℝ) ^ 2 + (u.z : ℝ) ^ 2) := by ring
        rw [this, hunit', mul_one]

theorem sideInner_mem (d : Design) : ∀ q ∈ sideInner d, q.toR ∈ SideEnv d := by
  intro q hq
  simp only [sideInner, List.mem_append, List.mem_flatMap, List.mem_map] at hq
  rcases hq with ⟨w, hw, hq⟩ | ⟨m, hm, v, hv, rfl⟩
  · exact Or.inl ⟨w, hw, discPts_mem w q hq⟩
  · exact Or.inr ⟨v.toR, solidPts_mem d m hm v hv, by simp [sideP2, P2.toR, Vec3.toR]⟩

theorem frontInner_mem (d : Design) (hw : wheelsAlongY d = true) : ∀ q ∈ frontInner d, q.toR ∈ FrontEnv d := by
  intro q hq
  simp only [frontInner, List.mem_append, List.mem_flatMap, List.mem_map] at hq
  rcases hq with ⟨w, hwm, hq⟩ | ⟨m, hm, v, hv, rfl⟩
  · have hok : 0 ≤ w.radius ∧ 0 ≤ w.width := by
      have := List.all_eq_true.mp hw w hwm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have hr : (0 : ℝ) ≤ w.radius := by exact_mod_cast hok.1
    have hwd : (0 : ℝ) ≤ w.width := by exact_mod_cast hok.2
    refine Or.inl ⟨w, hwm, ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [tyreFront, Set.mem_setOf_eq, P2.toR] <;> push_cast <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · exact Or.inr ⟨v.toR, solidPts_mem d m hm v hv, by simp [frontP2, P2.toR, Vec3.toR]⟩

/-! ## Outer bounds -/

theorem hoop_box_side (d : Design) {h : RV} (hh : h ∈ HoopSolid d) :
    ((hoopBounds d .fwd .back).lo.u : ℝ) ≤ h.x ∧ h.x ≤ (hoopBounds d .fwd .back).hi.u ∧
    ((hoopBounds d .fwd .back).lo.v : ℝ) ≤ h.z ∧ h.z ≤ (hoopBounds d .fwd .back).hi.v := by
  have f := hoop_le d .fwd hh
  have b := hoop_le d .back hh
  have u := hoop_le d .up hh
  have dn := hoop_le d .down hh
  simp only [Dir.dotR, Dir.fwd, Dir.back, Dir.up, Dir.down, Bool.false_eq_true, ite_false, ite_true] at f b u dn
  simp only [hoopBounds, Dir.fwd, Dir.back, Dir.up, Dir.down]
  push_cast
  exact ⟨by linarith, f, by linarith, u⟩

theorem hoop_box_front (d : Design) {h : RV} (hh : h ∈ HoopSolid d) :
    ((hoopBounds d ⟨.y, false⟩ ⟨.y, true⟩).lo.u : ℝ) ≤ h.y ∧ h.y ≤ (hoopBounds d ⟨.y, false⟩ ⟨.y, true⟩).hi.u ∧
    ((hoopBounds d ⟨.y, false⟩ ⟨.y, true⟩).lo.v : ℝ) ≤ h.z ∧ h.z ≤ (hoopBounds d ⟨.y, false⟩ ⟨.y, true⟩).hi.v := by
  have f := hoop_le d ⟨.y, false⟩ hh
  have b := hoop_le d ⟨.y, true⟩ hh
  have u := hoop_le d .up hh
  have dn := hoop_le d .down hh
  simp only [Dir.dotR, Dir.up, Dir.down, Bool.false_eq_true, ite_false, ite_true] at f b u dn
  simp only [hoopBounds, Dir.fwd, Dir.back, Dir.up, Dir.down]
  push_cast
  exact ⟨by linarith, f, by linarith, u⟩

theorem side_bound (d : Design) (w : P2) (n : ℚ) (hn : 0 ≤ n) (hnn : n ^ 2 = w.u ^ 2 + w.v ^ 2) :
    ∀ q ∈ SideEnv d, (w.u : ℝ) * q.1 + w.v * q.2 ≤ (sideMax d w n : ℝ) := by
  intro q hq
  unfold sideMax
  rcases hq with ⟨wh, hwh, hq⟩ | ⟨h, hh, rfl⟩
  · have hmem : dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius ∈
        d.wheels.map (fun wh => dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius) :=
      List.mem_map.mpr ⟨wh, hwh, rfl⟩
    have hle := le_foldl_max _ (boxMax w (hoopBounds d .fwd .back)) _ hmem
    have hle' : (((dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius : ℚ)) : ℝ) ≤
        ((List.foldl max (boxMax w (hoopBounds d .fwd .back))
          (d.wheels.map (fun wh => dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius)) : ℚ) : ℝ) := by
      exact_mod_cast hle
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    have hnn' : (n : ℝ) ^ 2 = (w.u : ℝ) ^ 2 + (w.v : ℝ) ^ 2 := by exact_mod_cast hnn
    have cs := dot_le_norm (d1 := q.1 - wh.center.x) (d2 := q.2 - wh.center.z) (R := wh.radius) hn' hnn' hq
    have e : ((dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius : ℚ) : ℝ) =
        (w.u : ℝ) * wh.center.x + w.v * wh.center.z + n * |(wh.radius : ℝ)| := by
      simp [dot2, rabsQ_cast]
    rw [e] at hle'
    dsimp only
    linarith
  · obtain ⟨x1, x2, z1, z2⟩ := hoop_box_side d hh
    have hb := boxMax_ge w _ x1 x2 z1 z2
    have hle := foldl_max_ge_init (d.wheels.map (fun wh => dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius))
      (boxMax w (hoopBounds d .fwd .back))
    have : ((boxMax w (hoopBounds d .fwd .back) : ℚ) : ℝ) ≤ ((List.foldl max (boxMax w (hoopBounds d .fwd .back))
        (d.wheels.map (fun wh => dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius)) : ℚ) : ℝ) := by
      exact_mod_cast hle
    exact le_trans hb this

theorem front_bound (d : Design) (w : P2) : ∀ q ∈ FrontEnv d, (w.u : ℝ) * q.1 + w.v * q.2 ≤ (frontMax d w : ℝ) := by
  intro q hq
  unfold frontMax
  rcases hq with ⟨wh, hwh, hq⟩ | ⟨h, hh, rfl⟩
  · set bx : Bounds := ⟨⟨wh.center.y - wh.width / 2, wh.center.z - wh.radius⟩,
      ⟨wh.center.y + wh.width / 2, wh.center.z + wh.radius⟩⟩
    obtain ⟨y1, y2, z1, z2⟩ := hq
    have hb := boxMax_ge w bx (x := q.1) (y := q.2) (by simp [bx]; push_cast; linarith)
      (by simp [bx]; push_cast; linarith) (by simp [bx]; push_cast; linarith) (by simp [bx]; push_cast; linarith)
    have hmem : boxMax w bx ∈ d.wheels.map (fun wh => boxMax w ⟨⟨wh.center.y - wh.width / 2, wh.center.z - wh.radius⟩,
        ⟨wh.center.y + wh.width / 2, wh.center.z + wh.radius⟩⟩) := List.mem_map.mpr ⟨wh, hwh, rfl⟩
    have hle := le_foldl_max _ (boxMax w (hoopBounds d ⟨.y, false⟩ ⟨.y, true⟩)) _ hmem
    exact le_trans hb (by exact_mod_cast hle)
  · obtain ⟨x1, x2, z1, z2⟩ := hoop_box_front d hh
    have hb := boxMax_ge w _ x1 x2 z1 z2
    exact le_trans hb (by exact_mod_cast foldl_max_ge_init _ _)

/-! ## Corners to rectangle -/

theorem seg_mem {H : Set (ℝ × ℝ)} (hH : Convex ℝ H) {p q : ℝ × ℝ} (hp : p ∈ H) (hq : q ∈ H) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) ∈ H := by
  have := hH hp hq (sub_nonneg.mpr h1) h0 (by ring)
  convert this using 1

theorem between {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * b := by
  by_cases hab : a = b
  · exact ⟨0, le_refl _, zero_le_one, by subst hab; linarith⟩
  · have hlt : 0 < b - a := by
      have : a < b := lt_of_le_of_ne (le_trans h1 h2) hab
      linarith
    refine ⟨(x - a) / (b - a), div_nonneg (by linarith) hlt.le, (div_le_one hlt).mpr (by linarith), ?_⟩
    field_simp
    ring

theorem rect_of_corners {H : Set (ℝ × ℝ)} (hH : Convex ℝ H) {lo hi : P2}
    (hc : ∀ c ∈ rectCorners lo hi, c.toR ∈ H) : ∀ u v : ℝ, (lo.u : ℝ) ≤ u → u ≤ hi.u → (lo.v : ℝ) ≤ v →
    v ≤ hi.v → (u, v) ∈ H := by
  intro u v u1 u2 v1 v2
  have c1 := hc lo (by simp [rectCorners])
  have c2 := hc ⟨hi.u, lo.v⟩ (by simp [rectCorners])
  have c3 := hc ⟨lo.u, hi.v⟩ (by simp [rectCorners])
  have c4 := hc hi (by simp [rectCorners])
  obtain ⟨s, s0, s1, hs⟩ := between u1 u2
  obtain ⟨t, t0, t1, ht⟩ := between v1 v2
  have bot := seg_mem hH c1 c2 s0 s1
  have top := seg_mem hH c3 c4 s0 s1
  have := seg_mem hH bot top t0 t1
  convert this using 1
  simp only [P2.toR] at *
  ext <;> simp <;> [rw [hs]; rw [ht]] <;> ring

/-! ## The check -/

theorem decides_corner {S : Set (ℝ × ℝ)} (inner hull : List P2) (bound : P2 → ℚ → ℚ) (p : P2)
    (hin : ∀ q ∈ inner, q.toR ∈ S)
    (hb : ∀ w n, 0 ≤ n → n ^ 2 = w.u ^ 2 + w.v ^ 2 → ∀ q ∈ S, (w.u : ℝ) * q.1 + w.v * q.2 ≤ (bound w n : ℝ)) :
    Decides (cornerTri inner hull bound p) (p.toR ∈ convexHull ℝ S) := by
  unfold cornerTri
  split
  · rename_i a b c _
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨ht, ha⟩, hb'⟩, hc⟩ := h
      exact ⟨fun _ => inTri_mem ht (hin a ha) (hin b hb') (hin c hc), (fun e => nomatch e)⟩
    · exact Decides.unknown _
  · split
    · rename_i h
      refine ⟨(fun e => nomatch e), fun _ => ?_⟩
      simp only [separatedBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨w, n⟩, _, ⟨hn, hnn⟩, hlt⟩ := h
      apply not_mem_of_sep (hb w n hn hnn)
      have : ((bound w n : ℚ) : ℝ) < ((dot2 w p : ℚ) : ℝ) := by exact_mod_cast hlt
      simpa [dot2] using this
    · exact Decides.unknown _

theorem decides_rect {S : Set (ℝ × ℝ)} (inner : List P2) (bound : P2 → ℚ → ℚ) (lo hi : P2)
    (hlo : lo.u ≤ hi.u ∧ lo.v ≤ hi.v) (hin : ∀ q ∈ inner, q.toR ∈ S)
    (hb : ∀ w n, 0 ≤ n → n ^ 2 = w.u ^ 2 + w.v ^ 2 → ∀ q ∈ S, (w.u : ℝ) * q.1 + w.v * q.2 ≤ (bound w n : ℝ)) :
    Decides (Tri.all (rectCorners lo hi) (cornerTri inner (hullOf inner) bound)) (RectIn S lo hi) := by
  have hu : (lo.u : ℝ) ≤ hi.u := by exact_mod_cast hlo.1
  have hv : (lo.v : ℝ) ≤ hi.v := by exact_mod_cast hlo.2
  refine (Decides.all fun c _ => decides_corner inner (hullOf inner) bound c hin hb).congr ⟨?_, ?_⟩
  · intro h; exact rect_of_corners (convex_convexHull ℝ S) h
  · intro h c hc
    simp only [rectCorners, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact h _ _ (by simp <;> linarith)
      (by simp <;> linarith) (by simp <;> linarith) (by simp <;> linarith)

theorem IC_1_2.decides (d : Design) : Decides (IC_1_2.decide d) (IC_1_2.Spec d) := by
  show Decides (if (mainHoops d).isEmpty || d.wheels.isEmpty || !wheelsAlongY d || (envelopeItems d).isEmpty
    then .unknown else Tri.all (envelopeItems d) (itemTri d)) _
  unfold IC_1_2.Spec
  split
  · exact Decides.unknown _
  · rename_i hg
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
    obtain ⟨⟨⟨hm, _⟩, hw⟩, _⟩ := hg
    have hm' : mainHoops d ≠ [] := by simpa using hm
    have hw' : wheelsAlongY d = true := by simpa using hw
    have item : ∀ p ∈ envelopeItems d, Decides (itemTri d p)
        (p.min.x ≤ p.max.x → p.min.y ≤ p.max.y → p.min.z ≤ p.max.z →
          RectIn (SideEnv d) ⟨p.min.x, p.min.z⟩ ⟨p.max.x, p.max.z⟩ ∧
          RectIn (FrontEnv d) ⟨p.min.y, p.min.z⟩ ⟨p.max.y, p.max.z⟩) := by
      intro p _
      unfold itemTri
      split
      · rename_i hne
        simp only [decide_eq_true_eq] at hne
        obtain ⟨hx, hy, hz⟩ := hne
        have sd := decides_rect (S := SideEnv d) (sideInner d) (sideMax d) ⟨p.min.x, p.min.z⟩ ⟨p.max.x, p.max.z⟩
          ⟨hx, hz⟩ (sideInner_mem d) (fun w n hn hnn => side_bound d w n hn hnn)
        have fd := decides_rect (S := FrontEnv d) (frontInner d) (fun w _ => frontMax d w)
          ⟨p.min.y, p.min.z⟩ ⟨p.max.y, p.max.z⟩ ⟨hy, hz⟩ (frontInner_mem d hw') (fun w _ _ _ => front_bound d w)
        exact (Decides.and sd fd).congr ⟨fun h _ _ _ => h, fun h => h hx hy hz⟩
      · rename_i hne
        have hne' : ¬(p.min.x ≤ p.max.x ∧ p.min.y ≤ p.max.y ∧ p.min.z ≤ p.max.z) := fun h => hne (decide_eq_true h)
        exact ⟨fun _ hx hy hz => absurd ⟨hx, hy, hz⟩ hne', (fun e => nomatch e)⟩
    exact (Decides.all item).congr ⟨fun h _ _ => h, fun h => h hm' hw'⟩

end Chassis
