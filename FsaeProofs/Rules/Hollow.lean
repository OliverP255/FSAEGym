import Fsae.Rules.Hollow
import FsaeProofs.Rules.Steering

/-! # V.3.2.4.a inside the rim: a link that ends at a front wheel never meets its rim or tyre

`linkClear_sound`: for every angle between the stops, every height between droop and bump, every place of the rack that keeps the tie rod's
length and every turn of the wheel on its axle, no point of the link is a point of the rim or tyre. -/

namespace Fsae

open Real

/-! ## The model -/

/-- `p` is in the hollow. -/
def HollowP (c : Vec3) (s : ℚ) (z : Hollow) (p : RV) : Prop :=
  (s : ℝ) * p.y < z.Y ∧ ∀ r2 ∈ z.r2, (p.x - c.x) ^ 2 + (p.z - c.z) ^ 2 < ((r2 : ℚ) : ℝ)

/-- A place that a point of the boxes reaches as the wheel turns on its axle: same depth, same distance from the axle. -/
def OnWheel (c : Vec3) (bs : List Box) (p : RV) : Prop :=
  ∃ b ∈ bs, ∃ x y z : ℝ, InBoxR b x y z ∧ p.y = y ∧ (p.x - c.x) ^ 2 + (p.z - c.z) ^ 2 = (x - c.x) ^ 2 + (z - c.z) ^ 2

noncomputable def LinkMotion.shareR (m : LinkMotion) (q : RV) : ℝ := RV.dot m.g.toR q + m.g0

/-- Where the link's point q is, with the wheel turned by θ and raised by h and the rack moved by r: its share of the wheel end's motion,
and the rest of the car end's. -/
noncomputable def LinkMotion.place (sc : SteerCorner) (m : LinkMotion) (θ h r : ℝ) (q : RV) : RV :=
  q + RV.smul (m.shareR q) (rotAbout sc.o.toR sc.k.toR θ m.P.toR + ⟨0, 0, h⟩ - m.P.toR) + RV.smul (1 - m.shareR q) ⟨0, r, 0⟩

/-- The rack is where the tie rod keeps its length, on the same side of the rod's outer end as at rest; without a rack r is 0. -/
def RackAt (sc : SteerCorner) (m : LinkMotion) (θ h r : ℝ) : Prop :=
  match m.rack with
  | none => r = 0
  | some A =>
    let D := rotAbout sc.o.toR sc.k.toR θ m.P.toR + ⟨0, 0, h⟩ - A.toR
    RV.normSq (D - ⟨0, r, 0⟩) = RV.normSq (m.P.toR - A.toR) ∧ 0 ≤ (if A.y ≤ m.P.y then (1 : ℝ) else -1) * (D.y - r)

/-! ## Hollows -/

theorem has_iff {c : Vec3} {s : ℚ} {z : Hollow} {p : Vec3} (h : z.has c s p = true) : HollowP c s z p.toR := by
  unfold Hollow.has at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by simp only [Vec3.toR_y]; exact_mod_cast h.1, fun r2 hr => ?_⟩
  have h2 := h.2
  rw [Option.mem_def.mp hr] at h2
  simp only [decide_eq_true_eq] at h2
  simp only [Vec3.toR_x, Vec3.toR_z]
  exact_mod_cast h2

theorem free_of_freeOf {c : Vec3} {s : ℚ} {bs : List Box} {ds : List (ℚ × ℚ)} {z : Hollow} (hd : ∀ b ∈ bs, (innerY s b, axleGap2 c b) ∈ ds)
    (h : z.freeOf ds = true) : z.free c s bs = true := by
  unfold Hollow.freeOf at h
  unfold Hollow.free
  rw [List.all_eq_true] at h ⊢
  intro b hb
  have := h _ (hd b hb)
  generalize innerY s b = i at this ⊢
  generalize axleGap2 c b = g at this ⊢
  exact this

theorem hollows_free {sc : SteerCorner} {bs : List Box} {z : Hollow} (h : z ∈ hollows sc bs) : z.free sc.c (outSide sc.c) bs = true := by
  unfold hollows at h
  dsimp only at h
  exact free_of_freeOf (fun b hb => List.mem_mergeSort.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)) (List.mem_filter.mp h).2

theorem le_foldMax (f : Vec3 → ℚ) : ∀ (ps : List Vec3) (m : ℚ), m ≤ ps.foldl (fun m q => max m (f q)) m ∧
    ∀ p ∈ ps, f p ≤ ps.foldl (fun m q => max m (f q)) m
  | [], m => ⟨le_refl _, fun p hp => absurd hp List.not_mem_nil⟩
  | q :: ps, m => by
    obtain ⟨h1, h2⟩ := le_foldMax f ps (max m (f q))
    refine ⟨(le_max_left _ _).trans h1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (le_max_right _ _).trans h1
    · exact h2 p hp

theorem le_mostOf (f : Vec3 → ℚ) {ps : List Vec3} {p : Vec3} (hp : p ∈ ps) : f p ≤ mostOf f ps := by
  cases ps with
  | nil => exact absurd hp List.not_mem_nil
  | cons q ps =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (le_foldMax f ps _).1
    · exact (le_foldMax f ps _).2 p hp

theorem holds_all {c : Vec3} {s : ℚ} {z : Hollow} {ps : List Vec3} (h : z.holds (mostOf (fun p => s * p.y) ps) (mostOf (axleDist2 c) ps) = true) :
    ps.all (z.has c s) = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have hy := le_mostOf (fun p => s * p.y) hp
  have hd := le_mostOf (axleDist2 c) hp
  unfold Hollow.holds at h
  unfold Hollow.has
  rw [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨lt_of_le_of_lt hy h.1, ?_⟩
  have h2 := h.2
  cases hz : z.r2 with
  | none => rfl
  | some r2 =>
    rw [hz] at h2
    simp only [decide_eq_true_eq] at h2 ⊢
    exact lt_of_le_of_lt hd h2

theorem gapTo_le {lo hi m : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) : ((gapTo lo hi m : ℚ) : ℝ) ^ 2 ≤ (x - m) ^ 2 := by
  have e : ((gapTo lo hi m : ℚ) : ℝ) = max 0 (max ((lo : ℝ) - m) (m - hi)) := by unfold gapTo; push_cast; ring_nf
  rw [e]
  rcases le_total (max ((lo : ℝ) - m) (m - hi)) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (x - m)]
  · rw [max_eq_right h]
    rcases le_total ((lo : ℝ) - m) (m - hi) with g | g
    · rw [max_eq_right g] at h ⊢; nlinarith
    · rw [max_eq_left g] at h ⊢; nlinarith

/-- A free hollow has no place of the wheel in it. -/
theorem free_sound {c : Vec3} {s : ℚ} {bs : List Box} {z : Hollow} (h : z.free c s bs = true) {p : RV} (hp : OnWheel c bs p) :
    ¬ HollowP c s z p := by
  obtain ⟨b, hb, x, y, zz, ⟨x1, x2, y1, y2, z1, z2⟩, ey, er⟩ := hp
  rintro ⟨hY, hr⟩
  have := List.all_eq_true.mp h b hb
  rw [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with a | a
  · have a' : ((z.Y : ℚ) : ℝ) ≤ min ((s : ℝ) * b.lo.y) (s * b.hi.y) := by
      have := (Rat.cast_le (K := ℝ)).mpr a
      simpa [innerY] using this
    rw [ey] at hY
    rcases le_total 0 (s : ℝ) with hs | hs
    · have := le_trans a' (min_le_left _ _); nlinarith
    · have := le_trans a' (min_le_right _ _); nlinarith
  · rcases hz : z.r2 with _ | r2
    · rw [hz] at a; simp at a
    · rw [hz] at a
      simp only [decide_eq_true_eq] at a
      have hr := hr r2 hz
      have a' := (Rat.cast_le (K := ℝ)).mpr a
      unfold axleGap2 at a'
      push_cast at a'
      have g1 := gapTo_le (m := c.x) x1 x2
      have g2 := gapTo_le (m := c.z) z1 z2
      rw [er] at hr
      linarith

/-- Hollows are convex. -/
theorem HollowP.mix {c : Vec3} {s : ℚ} {z : Hollow} {p p1 p2 p3 : RV} {l1 l2 l3 : ℝ} (h1 : HollowP c s z p1) (h2 : HollowP c s z p2)
    (h3 : HollowP c s z p3) (n1 : 0 ≤ l1) (n2 : 0 ≤ l2) (n3 : 0 ≤ l3) (hs : l1 + l2 + l3 = 1)
    (ex : p.x = l1 * p1.x + l2 * p2.x + l3 * p3.x) (ey : p.y = l1 * p1.y + l2 * p2.y + l3 * p3.y)
    (ez : p.z = l1 * p1.z + l2 * p2.z + l3 * p3.z) : HollowP c s z p := by
  have avg : ∀ {a b d M : ℝ}, a < M → b < M → d < M → l1 * a + l2 * b + l3 * d < M := by
    intro a b d M ha hb hd
    have k1 : a ≤ max (max a b) d := le_trans (le_max_left _ _) (le_max_left _ _)
    have k2 : b ≤ max (max a b) d := le_trans (le_max_right _ _) (le_max_left _ _)
    have k3 : d ≤ max (max a b) d := le_max_right _ _
    have k : max (max a b) d < M := max_lt (max_lt ha hb) hd
    have e3 : l3 = 1 - l1 - l2 := by linarith
    have := mul_le_mul_of_nonneg_left k1 n1
    have := mul_le_mul_of_nonneg_left k2 n2
    have := mul_le_mul_of_nonneg_left k3 n3
    subst e3
    nlinarith
  refine ⟨?_, fun r2 hr => ?_⟩
  · have := avg h1.1 h2.1 h3.1
    rw [ey]; linarith
  · have := avg (h1.2 r2 hr) (h2.2 r2 hr) (h3.2 r2 hr)
    have e3 : l3 = 1 - l1 - l2 := by linarith
    have sq : ∀ a b d m : ℝ, (l1 * a + l2 * b + l3 * d - m) ^ 2 ≤ l1 * (a - m) ^ 2 + l2 * (b - m) ^ 2 + l3 * (d - m) ^ 2 := by
      intro a b d m
      have : l1 * (a - m) ^ 2 + l2 * (b - m) ^ 2 + l3 * (d - m) ^ 2 - (l1 * a + l2 * b + l3 * d - m) ^ 2 =
          l1 * l2 * (a - b) ^ 2 + l1 * l3 * (a - d) ^ 2 + l2 * l3 * (b - d) ^ 2 := by subst e3; ring
      have := mul_nonneg (mul_nonneg n1 n2) (sq_nonneg (a - b))
      have := mul_nonneg (mul_nonneg n1 n3) (sq_nonneg (a - d))
      have := mul_nonneg (mul_nonneg n2 n3) (sq_nonneg (b - d))
      linarith
    have := sq p1.x p2.x p3.x c.x
    have := sq p1.z p2.z p3.z c.z
    rw [ex, ez]
    linarith

/-- A map that is affine in one variable, with both ends of an interval sent into a hollow, sends all of it there. -/
theorem HollowP.along {c : Vec3} {s : ℚ} {z : Hollow} {f : ℝ → RV} (aff : ∀ t a b : ℝ, (f ((1 - t) * a + t * b)).x = (1 - t) * (f a).x + t * (f b).x ∧
    (f ((1 - t) * a + t * b)).y = (1 - t) * (f a).y + t * (f b).y ∧ (f ((1 - t) * a + t * b)).z = (1 - t) * (f a).z + t * (f b).z)
    {a b x : ℝ} (ha : HollowP c s z (f a)) (hb : HollowP c s z (f b)) (h1 : a ≤ x) (h2 : x ≤ b) : HollowP c s z (f x) := by
  obtain ⟨t, t0, t1, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * a + t * b = x := by
    rcases eq_or_lt_of_le (h1.trans h2) with e | e
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have hd : 0 < b - a := by linarith
      refine ⟨(x - a) / (b - a), div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
      have := hd.ne'
      field_simp
      ring
  obtain ⟨ex, ey, ez⟩ := aff t a b
  exact HollowP.mix (l1 := 1 - t) (l2 := t) (l3 := 0) ha hb hb (by linarith) t0 le_rfl (by ring) (by rw [ex]; ring) (by rw [ey]; ring) (by rw [ez]; ring)

/-! ## The link seen from the wheel -/

/-- `seenFrom`, with the turn's cosine and sine/|k| as α and β. -/
noncomputable def seenR (sc : SteerCorner) (m : LinkMotion) (α β h r : ℝ) (q : RV) : RV :=
  sc.o.toR + linR sc.k.toR α (-β) (q - sc.o.toR - RV.smul (m.shareR q) (m.P.toR - sc.o.toR) - RV.smul (1 - m.shareR q) ⟨0, -r, h⟩) +
    RV.smul (m.shareR q) (m.P.toR - sc.o.toR)

/-- The matrix does what the formula says. -/
theorem turnBack_eq (k : Vec3) (a b : ℚ) (v : Vec3) : (turnBack k a b).app v = arcLin k (-a) (-b) v := by
  have e : ∀ u w : Vec3, u.x = w.x → u.y = w.y → u.z = w.z → u = w := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  have ax : ∀ u v : Vec3, (u + v).x = u.x + v.x := fun _ _ => rfl
  have ay : ∀ u v : Vec3, (u + v).y = u.y + v.y := fun _ _ => rfl
  have az : ∀ u v : Vec3, (u + v).z = u.z + v.z := fun _ _ => rfl
  have sx : ∀ u v : Vec3, (u - v).x = u.x - v.x := fun _ _ => rfl
  have sy : ∀ u v : Vec3, (u - v).y = u.y - v.y := fun _ _ => rfl
  have sz : ∀ u v : Vec3, (u - v).z = u.z - v.z := fun _ _ => rfl
  apply e <;>
  · simp only [turnBack, Turn.app, arcLin, parV, Vec3.smul, Vec3.dot, Vec3.cross, ax, ay, az, sx, sy, sz, ex3, ey3, ez3, neg_mul_neg]
    ring

theorem mem_endsOf (a b : ℚ) : a ∈ endsOf a b ∧ b ∈ endsOf a b := by
  unfold endsOf
  split_ifs with h
  · simp [h]
  · simp

theorem seenFrom_toR (sc : SteerCorner) (m : LinkMotion) (a b h r : ℚ) (q : Vec3) :
    (seenFrom sc m (turnBack sc.k a b) h r q).toR = seenR sc m (alQ (RV.normSq sc.k.toR) a b) (beQ (RV.normSq sc.k.toR) a b) h r q.toR := by
  have hs : ((m.share q : ℚ) : ℝ) = m.shareR q.toR := by
    simp only [LinkMotion.share, LinkMotion.shareR]; push_cast; rw [Vec3.cast_dot]
  have ha : alQ (RV.normSq sc.k.toR) ((-a : ℚ) : ℝ) ((-b : ℚ) : ℝ) = alQ (RV.normSq sc.k.toR) a b := by
    simp only [alQ]; push_cast; ring_nf
  have hb : beQ (RV.normSq sc.k.toR) ((-a : ℚ) : ℝ) ((-b : ℚ) : ℝ) = -beQ (RV.normSq sc.k.toR) a b := by
    simp only [beQ]; push_cast; ring_nf
  have hv : (⟨0, -r, h⟩ : Vec3).toR = ⟨0, -(r : ℝ), h⟩ := by ext <;> simp [Vec3.toR]
  unfold seenFrom seenR
  dsimp only
  rw [turnBack_eq, Vec3.toR_add, Vec3.toR_add, arcLin_toR, ha, hb, Vec3.toR_sub, Vec3.toR_sub, Vec3.toR_sub, Vec3.toR_smul, Vec3.toR_smul, Vec3.toR_sub, hv,
    hs]
  push_cast
  rw [hs]

theorem linR_back {k : RV} (hk : 0 < RV.normSq k) {α β : ℝ} (h : α ^ 2 + β ^ 2 * RV.normSq k = 1) (v : RV) :
    linR k α (-β) (linR k α β v) = v := by
  have hk' := hk.ne'
  rw [RV.normSq_eq] at hk' h
  ext
  · simp only [linR, parR, RV.dot, RV.normSq_eq, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z,
      RV.cross_x, RV.cross_y, RV.cross_z]
    field_simp
    linear_combination (v.x * (k.x ^ 2 + k.y ^ 2 + k.z ^ 2) - (k.x * v.x + k.y * v.y + k.z * v.z) * k.x) * (k.x ^ 2 + k.y ^ 2 + k.z ^ 2) * h
  · simp only [linR, parR, RV.dot, RV.normSq_eq, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z,
      RV.cross_x, RV.cross_y, RV.cross_z]
    field_simp
    linear_combination (v.y * (k.x ^ 2 + k.y ^ 2 + k.z ^ 2) - (k.x * v.x + k.y * v.y + k.z * v.z) * k.y) * (k.x ^ 2 + k.y ^ 2 + k.z ^ 2) * h
  · simp only [linR, parR, RV.dot, RV.normSq_eq, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z,
      RV.cross_x, RV.cross_y, RV.cross_z]
    field_simp
    linear_combination (v.z * (k.x ^ 2 + k.y ^ 2 + k.z ^ 2) - (k.x * v.x + k.y * v.y + k.z * v.z) * k.z) * (k.x ^ 2 + k.y ^ 2 + k.z ^ 2) * h

/-- Where the link's point meets the turned and raised wheel, the wheel's own point is the one `seenR` gives. -/
theorem seen_of_place {sc : SteerCorner} (hk : 0 < sc.k.z) {m : LinkMotion} {θ h r : ℝ} {q p : RV}
    (e : m.place sc θ h r q = rotAbout sc.o.toR sc.k.toR θ p + ⟨0, 0, h⟩) :
    p = seenR sc m (Real.cos θ) (Real.sin θ / Real.sqrt (RV.normSq sc.k.toR)) h r q := by
  have hK := normSq_k_pos hk
  have h1 : Real.cos θ ^ 2 + (Real.sin θ / Real.sqrt (RV.normSq sc.k.toR)) ^ 2 * RV.normSq sc.k.toR = 1 := by
    rw [div_pow, Real.sq_sqrt hK.le, div_mul_cancel₀ _ hK.ne']; linarith [Real.sin_sq_add_cos_sq θ]
  set α := Real.cos θ
  set β := Real.sin θ / Real.sqrt (RV.normSq sc.k.toR)
  set o := sc.o.toR
  set k := sc.k.toR
  set l := m.shareR q
  have lin : linR k α β (p - o - RV.smul l (m.P.toR - o)) =
      q - o - RV.smul l (m.P.toR - o) - RV.smul (1 - l) ⟨0, -r, h⟩ := by
    have ex := congrArg RV.x e
    have ey := congrArg RV.y e
    have ez := congrArg RV.z e
    simp only [LinkMotion.place, rotAbout, linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y,
      RV.smul_z, RV.cross_x, RV.cross_y, RV.cross_z] at ex ey ez
    ext
    · simp only [linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z, RV.cross_x,
        RV.cross_y, RV.cross_z]
      linear_combination -ex
    · simp only [linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z, RV.cross_x,
        RV.cross_y, RV.cross_z]
      linear_combination -ey
    · simp only [linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z, RV.cross_x,
        RV.cross_y, RV.cross_z]
      linear_combination -ez
  have back := linR_back (k := k) hK h1 (p - o - RV.smul l (m.P.toR - o))
  rw [lin] at back
  unfold seenR
  rw [show m.shareR q = l from rfl, back]
  ext <;> simp only [RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z] <;> ring

/-! ## One step -/

theorem seen_step {sc : SteerCorner} (hk : 0 < sc.k.z) {m : LinkMotion} {s : ℚ} {z : Hollow} {u1 u2 : ℚ} (h12 : u1 < u2)
    (hD : 0 < 1 + u1 * u2 * sc.k.normSq) {u : ℝ} (hu1 : (u1 : ℝ) ≤ u) (hu2 : u ≤ u2) {h r : ℚ} {q : Vec3}
    (H : ((turnsOf sc u1 u2).all fun t => z.has sc.c s (seenFrom sc m t h r q)) = true) :
    HollowP sc.c s z (seenR sc m (alQ (RV.normSq sc.k.toR) u u) (beQ (RV.normSq sc.k.toR) u u) h r q.toR) := by
  simp only [turnsOf, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at H
  obtain ⟨a1, a2, a3⟩ := H
  have a1 := has_iff a1
  have a2 := has_iff a2
  have a3 := has_iff a3
  rw [seenFrom_toR] at a1 a2 a3
  have hK := normSq_k_pos hk
  have hD' : 0 < 1 + (u1 : ℝ) * u2 * RV.normSq sc.k.toR := by
    rw [← Vec3.cast_normSq]; exact_mod_cast hD
  obtain ⟨l1, l2, l3, p1, p2, p3, hs, ha, hb⟩ := coeffs hK (by exact_mod_cast h12) hD' hu1 hu2
  have e3 : l3 = 1 - l1 - l2 := by linarith
  refine HollowP.mix a1 a2 a3 p1 p2 p3 hs ?_ ?_ ?_ <;>
  · rw [← ha, ← hb]
    simp only [seenR, linR, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z]
    subst e3
    ring

theorem seenR_affine_h (sc : SteerCorner) (m : LinkMotion) (α β r : ℝ) (q : RV) (t a b : ℝ) :
    let f := fun h => seenR sc m α β h r q
    (f ((1 - t) * a + t * b)).x = (1 - t) * (f a).x + t * (f b).x ∧ (f ((1 - t) * a + t * b)).y = (1 - t) * (f a).y + t * (f b).y ∧
      (f ((1 - t) * a + t * b)).z = (1 - t) * (f a).z + t * (f b).z := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [seenR, linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z,
      RV.cross_x, RV.cross_y, RV.cross_z]
    ring

theorem seenR_affine_r (sc : SteerCorner) (m : LinkMotion) (α β h : ℝ) (q : RV) (t a b : ℝ) :
    let f := fun r => seenR sc m α β h r q
    (f ((1 - t) * a + t * b)).x = (1 - t) * (f a).x + t * (f b).x ∧ (f ((1 - t) * a + t * b)).y = (1 - t) * (f a).y + t * (f b).y ∧
      (f ((1 - t) * a + t * b)).z = (1 - t) * (f a).z + t * (f b).z := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [seenR, linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y, RV.smul_z,
      RV.cross_x, RV.cross_y, RV.cross_z]
    ring

/-- `seenR` along any line of points q. -/
theorem seenR_affine_q (sc : SteerCorner) (m : LinkMotion) (α β h r : ℝ) (g : ℝ → RV)
    (hg : ∀ t a b : ℝ, (g ((1 - t) * a + t * b)).x = (1 - t) * (g a).x + t * (g b).x ∧ (g ((1 - t) * a + t * b)).y = (1 - t) * (g a).y + t * (g b).y ∧
      (g ((1 - t) * a + t * b)).z = (1 - t) * (g a).z + t * (g b).z) (t a b : ℝ) :
    let f := fun x => seenR sc m α β h r (g x)
    (f ((1 - t) * a + t * b)).x = (1 - t) * (f a).x + t * (f b).x ∧ (f ((1 - t) * a + t * b)).y = (1 - t) * (f a).y + t * (f b).y ∧
      (f ((1 - t) * a + t * b)).z = (1 - t) * (f a).z + t * (f b).z := by
  obtain ⟨e1, e2, e3⟩ := hg t a b
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [seenR, linR, parR, LinkMotion.shareR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y,
      RV.smul_z, RV.cross_x, RV.cross_y, RV.cross_z, e1, e2, e3]
    ring

/-- Over a step every point of the box is seen in one hollow. -/
theorem stepInside_sound {sc : SteerCorner} (hk : 0 < sc.k.z) {m : LinkMotion} {zs : List Hollow} {u1 u2 : ℚ} (h12 : u1 < u2)
    (hD : 0 < 1 + u1 * u2 * sc.k.normSq) {rs : ℚ × ℚ} {b : Box} (H : stepInside sc zs m (turnsOf sc u1 u2) rs b = true) {u h r : ℝ}
    (hu1 : (u1 : ℝ) ≤ u) (hu2 : u ≤ u2) (hh1 : (sc.hlo : ℝ) ≤ h) (hh2 : h ≤ sc.hhi) (hr1 : (rs.1 : ℝ) ≤ r) (hr2 : r ≤ rs.2) {x y zz : ℝ}
    (hq : InBoxR b x y zz) : ∃ z ∈ zs, HollowP sc.c (outSide sc.c) z
      (seenR sc m (alQ (RV.normSq sc.k.toR) u u) (beQ (RV.normSq sc.k.toR) u u) h r ⟨x, y, zz⟩) := by
  unfold stepInside at H
  dsimp only at H
  obtain ⟨z, hz, H⟩ := List.any_eq_true.mp H
  replace H := holds_all H
  refine ⟨z, hz, ?_⟩
  obtain ⟨x1, x2, y1, y2, z1, z2⟩ := hq
  set α := alQ (RV.normSq sc.k.toR) u u
  set β := beQ (RV.normSq sc.k.toR) u u
  have base : ∀ q ∈ boxCorners b, HollowP sc.c (outSide sc.c) z (seenR sc m α β h r q.toR) := by
    intro q hq
    have ends : ∀ h' ∈ endsOf sc.hlo sc.hhi, HollowP sc.c (outSide sc.c) z (seenR sc m α β (h' : ℚ) r q.toR) := by
      intro h' hh'
      have e : ∀ r' ∈ endsOf rs.1 rs.2, HollowP sc.c (outSide sc.c) z (seenR sc m α β (h' : ℚ) (r' : ℚ) q.toR) := fun r' hr' =>
        seen_step hk h12 hD hu1 hu2 (List.all_eq_true.mpr fun t ht => List.all_eq_true.mp H _
          (List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨h', hh', List.mem_flatMap.mpr ⟨r', hr', List.mem_map.mpr ⟨t, ht, rfl⟩⟩⟩⟩))
      exact HollowP.along (f := fun r => seenR sc m α β h' r q.toR) (seenR_affine_r sc m α β h' q.toR) (e rs.1 (mem_endsOf _ _).1) (e rs.2 (mem_endsOf _ _).2) hr1 hr2
    exact HollowP.along (f := fun h => seenR sc m α β h r q.toR) (seenR_affine_h sc m α β r q.toR) (ends sc.hlo (mem_endsOf _ _).1) (ends sc.hhi (mem_endsOf _ _).2) hh1 hh2
  have corner : ∀ a ∈ [b.lo.x, b.hi.x], ∀ a' ∈ [b.lo.y, b.hi.y], ∀ a'' ∈ [b.lo.z, b.hi.z],
      HollowP sc.c (outSide sc.c) z (seenR sc m α β h r ⟨(a : ℚ), (a' : ℚ), (a'' : ℚ)⟩) := by
    intro a ha a' ha' a'' ha''
    refine base ⟨a, a', a''⟩ ?_
    unfold boxCorners
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨a', ha', List.mem_map.mpr ⟨a'', ha'', rfl⟩⟩⟩
  have inZ : ∀ a ∈ [b.lo.x, b.hi.x], ∀ a' ∈ [b.lo.y, b.hi.y], HollowP sc.c (outSide sc.c) z (seenR sc m α β h r ⟨(a : ℚ), (a' : ℚ), zz⟩) :=
    fun a ha a' ha' => HollowP.along (f := fun w => seenR sc m α β h r ⟨(a : ℚ), (a' : ℚ), w⟩) (seenR_affine_q sc m α β h r (fun w => ⟨(a : ℚ), (a' : ℚ), w⟩)
      (fun t a b => ⟨by dsimp only; ring, by dsimp only; ring, by dsimp only⟩))
      (corner a ha a' ha' b.lo.z (by simp)) (corner a ha a' ha' b.hi.z (by simp)) z1 z2
  have inY : ∀ a ∈ [b.lo.x, b.hi.x], HollowP sc.c (outSide sc.c) z (seenR sc m α β h r ⟨(a : ℚ), y, zz⟩) :=
    fun a ha => HollowP.along (f := fun w => seenR sc m α β h r ⟨(a : ℚ), w, zz⟩) (seenR_affine_q sc m α β h r (fun w => ⟨(a : ℚ), w, zz⟩)
      (fun t a b => ⟨by dsimp only; ring, by dsimp only, by dsimp only; ring⟩)) (inZ a ha b.lo.y (by simp)) (inZ a ha b.hi.y (by simp)) y1 y2
  exact HollowP.along (f := fun w => seenR sc m α β h r ⟨w, y, zz⟩) (seenR_affine_q sc m α β h r (fun w => ⟨w, y, zz⟩)
    (fun t a b => ⟨by dsimp only, by dsimp only; ring, by dsimp only; ring⟩)) (inY b.lo.x (by simp)) (inY b.hi.x (by simp)) x1 x2

/-! ## The rack -/

theorem le_sqrtUp {X : ℚ} {t : ℝ} (h : t ^ 2 ≤ X) : t ≤ ((sqrtUp X : ℚ) : ℝ) := by
  obtain ⟨h0, h1⟩ := sqrtUp_spec X
  refine le_of_sq_le' (by exact_mod_cast h0) (h.trans ?_)
  exact_mod_cast h1

theorem sqrtDown_le {X : ℚ} {t : ℝ} (ht : 0 ≤ t) (h : (X : ℝ) ≤ t ^ 2) : ((sqrtDown X : ℚ) : ℝ) ≤ t := by
  unfold sqrtDown
  dsimp only
  split_ifs with hs
  · refine le_of_sq_le' ht (le_trans ?_ h)
    exact_mod_cast hs.2
  · simpa using ht

theorem le_sqHi {a b : ℚ} {x : ℝ} (h1 : (a : ℝ) ≤ x) (h2 : x ≤ b) : x ^ 2 ≤ ((sqHi a b : ℚ) : ℝ) := by
  unfold sqHi
  push_cast
  rcases le_total 0 x with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

theorem sqLo_le {a b : ℚ} {x : ℝ} (h1 : (a : ℝ) ≤ x) (h2 : x ≤ b) : ((sqLo a b : ℚ) : ℝ) ≤ x ^ 2 := by
  unfold sqLo
  split_ifs with g g'
  · have : (0 : ℝ) ≤ a := by exact_mod_cast g
    push_cast; nlinarith
  · have : (b : ℝ) ≤ 0 := by exact_mod_cast g'
    push_cast; nlinarith
  · simpa using sq_nonneg x

theorem between3 {a b c : ℚ} {l1 l2 l3 : ℝ} (n1 : 0 ≤ l1) (n2 : 0 ≤ l2) (n3 : 0 ≤ l3) (hs : l1 + l2 + l3 = 1) :
    ((min3 a b c : ℚ) : ℝ) ≤ l1 * a + l2 * b + l3 * c ∧ l1 * a + l2 * b + l3 * c ≤ ((max3 a b c : ℚ) : ℝ) := by
  unfold min3 max3
  push_cast
  have e3 : l3 = 1 - l1 - l2 := by linarith
  constructor
  · have k1 : min (min (a : ℝ) b) c ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
    have k2 : min (min (a : ℝ) b) c ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
    have k3 : min (min (a : ℝ) b) c ≤ c := min_le_right _ _
    have := mul_le_mul_of_nonneg_left k1 n1
    have := mul_le_mul_of_nonneg_left k2 n2
    have := mul_le_mul_of_nonneg_left k3 n3
    subst e3; linarith
  · have k1 : (a : ℝ) ≤ max (max (a : ℝ) b) c := le_trans (le_max_left _ _) (le_max_left _ _)
    have k2 : (b : ℝ) ≤ max (max (a : ℝ) b) c := le_trans (le_max_right _ _) (le_max_left _ _)
    have k3 : (c : ℝ) ≤ max (max (a : ℝ) b) c := le_max_right _ _
    have := mul_le_mul_of_nonneg_left k1 n1
    have := mul_le_mul_of_nonneg_left k2 n2
    have := mul_le_mul_of_nonneg_left k3 n3
    subst e3; linarith

theorem rackRange_sound {sc : SteerCorner} (hk : 0 < sc.k.z) {m : LinkMotion} {u1 u2 : ℚ} (h12 : u1 < u2)
    (hD : 0 < 1 + u1 * u2 * sc.k.normSq) {θ u h r : ℝ} (hu1 : (u1 : ℝ) ≤ u) (hu2 : u ≤ u2) (hh1 : (sc.hlo : ℝ) ≤ h) (hh2 : h ≤ sc.hhi)
    (hc : Real.cos θ = alQ (RV.normSq sc.k.toR) u u) (hs : Real.sin θ / Real.sqrt (RV.normSq sc.k.toR) = beQ (RV.normSq sc.k.toR) u u)
    (H : RackAt sc m θ h r) : (((rackRange sc m u1 u2).1 : ℚ) : ℝ) ≤ r ∧ r ≤ (((rackRange sc m u1 u2).2 : ℚ) : ℝ) := by
  unfold RackAt at H
  unfold rackRange
  rcases hm : m.rack with _ | A
  · rw [hm] at H
    dsimp only at H ⊢
    rw [H]; simp
  · rw [hm] at H
    dsimp only at H ⊢
    obtain ⟨hL, hpos⟩ := H
    have hK := normSq_k_pos hk
    have hD' : 0 < 1 + (u1 : ℝ) * u2 * RV.normSq sc.k.toR := by
      rw [← Vec3.cast_normSq]; exact_mod_cast hD
    obtain ⟨l1, l2, l3, p1, p2, p3, hsum, ha, hb⟩ := coeffs hK (by exact_mod_cast h12) hD' hu1 hu2
    set D := fun a b : ℚ => sc.o + arcLin sc.k a b (m.P - sc.o) - A with hDd
    have cD : ∀ a b : ℚ, (D a b).toR = sc.o.toR + linR sc.k.toR (alQ (RV.normSq sc.k.toR) a b) (beQ (RV.normSq sc.k.toR) a b)
        (m.P.toR - sc.o.toR) - A.toR := fun a b => by
      simp only [hDd]; rw [Vec3.toR_sub, Vec3.toR_add, arcLin_toR, Vec3.toR_sub]
    set E := rotAbout sc.o.toR sc.k.toR θ m.P.toR + ⟨0, 0, h⟩ - A.toR with hE
    have e3 : l3 = 1 - l1 - l2 := by linarith
    have ex : E.x = l1 * ((D u1 u1).x : ℚ) + l2 * ((D u2 u2).x : ℚ) + l3 * ((D u1 u2).x : ℚ) := by
      have c1 := congrArg RV.x (cD u1 u1)
      have c2 := congrArg RV.x (cD u2 u2)
      have c3 := congrArg RV.x (cD u1 u2)
      simp only [Vec3.toR_x] at c1 c2 c3
      rw [c1, c2, c3, hE]
      simp only [rotAbout, hc, hs, ← ha, ← hb, linR, RV.add_x, RV.sub_x, RV.smul_x, Vec3.toR_x]
      subst e3; ring
    have ey : E.y = l1 * ((D u1 u1).y : ℚ) + l2 * ((D u2 u2).y : ℚ) + l3 * ((D u1 u2).y : ℚ) := by
      have c1 := congrArg RV.y (cD u1 u1)
      have c2 := congrArg RV.y (cD u2 u2)
      have c3 := congrArg RV.y (cD u1 u2)
      simp only [Vec3.toR_y] at c1 c2 c3
      rw [c1, c2, c3, hE]
      simp only [rotAbout, hc, hs, ← ha, ← hb, linR, RV.add_y, RV.sub_y, RV.smul_y, Vec3.toR_y]
      subst e3; ring
    have ez : E.z = l1 * ((D u1 u1).z : ℚ) + l2 * ((D u2 u2).z : ℚ) + l3 * ((D u1 u2).z : ℚ) + h := by
      have c1 := congrArg RV.z (cD u1 u1)
      have c2 := congrArg RV.z (cD u2 u2)
      have c3 := congrArg RV.z (cD u1 u2)
      simp only [Vec3.toR_z] at c1 c2 c3
      rw [c1, c2, c3, hE]
      simp only [rotAbout, hc, hs, ← ha, ← hb, linR, RV.add_z, RV.sub_z, RV.smul_z, Vec3.toR_z]
      subst e3; ring
    obtain ⟨bx1, bx2⟩ := between3 (a := (D u1 u1).x) (b := (D u2 u2).x) (c := (D u1 u2).x) p1 p2 p3 hsum
    obtain ⟨bz1, bz2⟩ := between3 (a := (D u1 u1).z) (b := (D u2 u2).z) (c := (D u1 u2).z) p1 p2 p3 hsum
    rw [← ex] at bx1 bx2
    set s : ℚ := if A.y ≤ m.P.y then (1 : ℚ) else -1 with hsd
    have hsR : (if A.y ≤ m.P.y then (1 : ℝ) else -1) = (s : ℝ) := by rw [hsd]; split_ifs <;> simp
    have hs2 : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by rw [hsd]; split_ifs <;> simp
    rw [hsR] at hpos
    obtain ⟨by1, by2⟩ := between3 (a := s * (D u1 u1).y) (b := s * (D u2 u2).y) (c := s * (D u1 u2).y) p1 p2 p3 hsum
    have eys : l1 * ((s * (D u1 u1).y : ℚ) : ℝ) + l2 * ((s * (D u2 u2).y : ℚ) : ℝ) + l3 * ((s * (D u1 u2).y : ℚ) : ℝ) = s * E.y := by
      rw [ey]; push_cast; ring
    rw [eys] at by1 by2
    set xl := min3 (D u1 u1).x (D u2 u2).x (D u1 u2).x
    set xh := max3 (D u1 u1).x (D u2 u2).x (D u1 u2).x
    set zl := min3 (D u1 u1).z (D u2 u2).z (D u1 u2).z + sc.hlo with hzl
    set zh := max3 (D u1 u1).z (D u2 u2).z (D u1 u2).z + sc.hhi with hzh
    have cz1 : ((zl : ℚ) : ℝ) ≤ E.z := by rw [hzl]; push_cast; linarith
    have cz2 : E.z ≤ ((zh : ℚ) : ℝ) := by rw [hzh]; push_cast; linarith
    have hs1 : (s : ℝ) ^ 2 = 1 := by rcases hs2 with e | e <;> rw [e] <;> norm_num
    have len : ((s : ℝ) * (E.y - r)) ^ 2 = (((m.P - A).normSq : ℚ) : ℝ) - E.x ^ 2 - E.z ^ 2 := by
      rw [Vec3.cast_normSq, Vec3.toR_sub, ← hL, RV.normSq_eq, mul_pow, hs1]
      simp only [RV.sub_x, RV.sub_y, RV.sub_z]
      ring
    have t1 := sqrtDown_le (X := (m.P - A).normSq - sqHi xl xh - sqHi zl zh) hpos (by
      rw [len]; push_cast; have := le_sqHi bx1 bx2; have := le_sqHi cz1 cz2; linarith)
    have t2 := le_sqrtUp (X := (m.P - A).normSq - sqLo xl xh - sqLo zl zh) (t := (s : ℝ) * (E.y - r)) (by
      rw [len]; push_cast; have := sqLo_le bx1 bx2; have := sqLo_le cz1 cz2; linarith)
    push_cast
    rcases hs2 with e | e <;> rw [e] at t1 t2 by1 by2 ⊢
    · exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩
    · exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩

/-! ## All steps -/

theorem joinTwo_left {a b : Box} {x y z : ℝ} (h : InBoxR a x y z) : InBoxR (joinTwo a b) x y z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold InBoxR joinTwo
  push_cast
  exact ⟨min_le_of_left_le h1, le_max_of_le_left h2, min_le_of_left_le h3, le_max_of_le_left h4, min_le_of_left_le h5, le_max_of_le_left h6⟩

theorem joinTwo_right {a b : Box} {x y z : ℝ} (h : InBoxR b x y z) : InBoxR (joinTwo a b) x y z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold InBoxR joinTwo
  push_cast
  exact ⟨min_le_of_right_le h1, le_max_of_le_right h2, min_le_of_right_le h3, le_max_of_le_right h4, min_le_of_right_le h5,
    le_max_of_le_right h6⟩

theorem joined_mem {x y z : ℝ} : ∀ (bs : List Box) (a : Box), (InBoxR a x y z ∨ ∃ b ∈ bs, InBoxR b x y z) → InBoxR (bs.foldl joinTwo a) x y z
  | [], a, h => by simpa using h
  | b :: bs, a, h => by
    refine joined_mem bs (joinTwo a b) ?_
    rcases h with h | ⟨c, hc, h⟩
    · exact Or.inl (joinTwo_left h)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl (joinTwo_right h)
      · exact Or.inr ⟨c, hc, h⟩

/-- With nothing left over, every point of the boxes is in a box that `f` holds for. -/
theorem notHeld_sound {f : Box → Bool} : ∀ (n : ℕ) (bs : List Box), notHeld f n bs = [] → ∀ b ∈ bs, ∀ x y z : ℝ, InBoxR b x y z →
    ∃ c, f c = true ∧ InBoxR c x y z
  | _, [], _, b, hb, _, _, _, _ => by simp at hb
  | 0, a :: as, h, b, hb, x, y, z, hq => by
    rw [notHeld] at h
    · have := List.filter_eq_nil_iff.mp h b hb
      exact ⟨b, by simpa using this, hq⟩
    · simp
  | n + 1, a :: as, h, b, hb, x, y, z, hq => by
    rw [notHeld] at h
    split_ifs at h with h1 h2
    · refine ⟨_, h1, joined_mem as a ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hq
      · exact Or.inr ⟨b, hb, hq⟩
    · obtain ⟨h3, h4⟩ := List.append_eq_nil_iff.mp h
      rw [← List.take_append_drop ((as.length + 1) / 2) (a :: as)] at hb
      rcases List.mem_append.mp hb with e | e
      · exact notHeld_sound n _ h3 b e x y z hq
      · exact notHeld_sound n _ h4 b e x y z hq

theorem steps_cover (sc : SteerCorner) (zs : List Hollow) (m : LinkMotion) (bs : List Box) : ∀ (n : ℕ) (a s : ℚ) (u : ℝ),
    stepsInside sc zs m bs (gridQ a s (n + 1)) = true → (a : ℝ) ≤ u → u ≤ ((a + (n + 1) * s : ℚ) : ℝ) →
    ∃ u1 u2 : ℚ, u1 < u2 ∧ 0 < 1 + u1 * u2 * sc.k.normSq ∧ notHeld (stepInside sc zs m (turnsOf sc u1 u2) (rackRange sc m u1 u2)) 13 bs = [] ∧
      (u1 : ℝ) ≤ u ∧ u ≤ u2 := by
  intro n
  induction n with
  | zero =>
    intro a s u h h1 h2
    simp only [gridQ, stepsInside, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, a + s, h.1.1.1, h.1.1.2, List.isEmpty_iff.mp h.1.2, h1, by simpa using h2⟩
  | succ n ih =>
    intro a s u h h1 h2
    have h' := h
    simp only [gridQ, stepsInside, Bool.and_eq_true, decide_eq_true_eq] at h'
    by_cases hu : u ≤ ((a + s : ℚ) : ℝ)
    · exact ⟨a, a + s, h'.1.1.1, h'.1.1.2, List.isEmpty_iff.mp h'.1.2, h1, hu⟩
    · refine ih (a + s) s u h'.2 (le_of_lt (lt_of_not_ge hu)) ?_
      have : ((a + s + (↑n + 1) * s : ℚ) : ℝ) = ((a + (↑(n + 1) + 1) * s : ℚ) : ℝ) := by push_cast; ring
      rw [this]; exact h2

theorem le_roundUp (x : ℚ) : x ≤ roundUp x := by
  unfold roundUp
  rw [le_div_iff₀ (by positivity)]
  exact Rat.le_ceil

/-- No point of the link meets the rim or tyre, wherever the wheel is. -/
theorem linkClear_sound {sc : SteerCorner} (hk : 0 < sc.k.z) (hL0 : 0 ≤ sc.aL) (hL : sc.aL ≤ 90) (hR0 : 0 ≤ sc.aR) (hR : sc.aR ≤ 90)
    {wheel : List Box} {m : LinkMotion} {bs : List Box} (H : linkClear sc wheel m bs = true) {θ h r : ℝ}
    (hθ1 : -((sc.aR : ℝ) * π / 180) ≤ θ) (hθ2 : θ ≤ (sc.aL : ℝ) * π / 180) (hh1 : (sc.hlo : ℝ) ≤ h) (hh2 : h ≤ sc.hhi)
    (hr : RackAt sc m θ h r) {b : Box} (hb : b ∈ bs) {x y z : ℝ} (hq : InBoxR b x y z) {p : RV} (hp : OnWheel sc.c wheel p) :
    m.place sc θ h r ⟨x, y, z⟩ ≠ rotAbout sc.o.toR sc.k.toR θ p + ⟨0, 0, h⟩ := by
  intro e
  obtain ⟨u, hu1, hu2, hcos, hsin⟩ := angle_u sc hk hL0 hL hR0 hR hθ1 hθ2
  have g1 : ((-roundUp (uRight sc) : ℚ) : ℝ) ≤ u := by
    refine le_trans ?_ hu1
    have := le_roundUp (uRight sc)
    exact_mod_cast neg_le_neg this
  set n := hollowSteps m with hn
  have g2 : u ≤ ((-roundUp (uRight sc) + ((n : ℕ) + 1) * roundUp ((roundUp (uLeft sc) + roundUp (uRight sc)) / (n + 1)) : ℚ) : ℝ) := by
    refine hu2.trans ?_
    have a1 := le_roundUp (uLeft sc)
    have a2 := le_roundUp ((roundUp (uLeft sc) + roundUp (uRight sc)) / (n + 1))
    have n0 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    rw [div_le_iff₀ n0] at a2
    have : uLeft sc ≤ -roundUp (uRight sc) + ((n : ℕ) + 1) * roundUp ((roundUp (uLeft sc) + roundUp (uRight sc)) / (n + 1)) := by
      linarith
    exact_mod_cast this
  obtain ⟨u1, u2, h12, hD, hc, hv1, hv2⟩ := steps_cover sc _ m (alongY bs) n _ _ u H g1 g2
  obtain ⟨r1, r2⟩ := rackRange_sound hk h12 hD hv1 hv2 hh1 hh2 hcos hsin hr
  obtain ⟨b', hb', hq'⟩ := notHeld_sound 13 _ hc b (List.mem_mergeSort.mpr hb) x y z hq
  obtain ⟨w, hw, hin⟩ := stepInside_sound hk h12 hD hb' hv1 hv2 hh1 hh2 r1 r2 hq'
  have := seen_of_place hk e
  rw [hcos, hsin] at this
  rw [← this] at hin
  exact free_sound (hollows_free hw) hp hin

end Fsae
