import ChassisProofs.Rules.CockpitTemplates

/-! # V.3.2.4.a tyre clearance at the steering stops, V.3.2.5 free play: statements and proofs

The tyre turned by θ about the steering axis is written with the half-angle tangent
u = tan(θ/2)/|k|, which makes cos θ and sin θ/|k| rational in u. Over a step u₁..u₂ the turned
point is a convex combination of three rational linear images of the same point (`coeffs`), so a
plane bound for those three images bounds the whole step (`step_le`). -/

namespace Chassis

open Real

/-! ## The model -/

/-- The part of v along k. -/
noncomputable def parR (k v : RV) : RV := RV.smul (RV.dot k v / RV.normSq k) k

/-- par(v) + α·(v − par(v)) + β·(k × v). -/
noncomputable def linR (k : RV) (α β : ℝ) (v : RV) : RV :=
  parR k v + RV.smul α (v - parR k v) + RV.smul β (RV.cross k v)

/-- Rotation by θ about the line through o with direction k (Rodrigues' formula; positive θ turns
right-handed about k). -/
noncomputable def rotAbout (o k : RV) (θ : ℝ) (p : RV) : RV :=
  o + linR k (Real.cos θ) (Real.sin θ / Real.sqrt (RV.normSq k)) (p - o)

/-- The tyre: a solid cylinder about the wheel centre, axle along y. -/
def Tyre (c : RV) (R W : ℝ) : Set RV :=
  {p | |p.y - c.y| ≤ W / 2 ∧ (p.x - c.x) ^ 2 + (p.z - c.z) ^ 2 ≤ R ^ 2}

/-- Every place the tyre reaches: turned by any angle between the stops (right stop aR,
left stop aL, degrees) about the steering axis and raised by any height between full droop and full
bump. -/
def SteerSwept (sc : SteerCorner) : Set RV :=
  {q | ∃ θ h : ℝ, ∃ p ∈ Tyre sc.c.toR sc.R sc.W,
    -((sc.aR : ℝ) * π / 180) ≤ θ ∧ θ ≤ (sc.aL : ℝ) * π / 180 ∧ (sc.hlo : ℝ) ≤ h ∧ h ≤ sc.hhi ∧
    q = rotAbout sc.o.toR sc.k.toR θ p + ⟨0, 0, h⟩}

/-- V.3.2.4.a: there are front wheels, and for each the steering data is present and the swept
tyre meets no frame tube, drawn part or drawn point. -/
def V_3_2_4_a.Spec (d : Design) : Prop :=
  d.wheels.filter isFront ≠ [] ∧
  ∀ w ∈ d.wheels.filter isFront, ∃ sc, steerCorner? d w = some sc ∧ Clear d (fun _ => true) (SteerSwept sc)

/-! ## Algebra of `linR` -/

noncomputable def alQ (K a b : ℝ) : ℝ := (1 - a * b * K) / (1 + a * b * K)
noncomputable def beQ (K a b : ℝ) : ℝ := (a + b) / (1 + a * b * K)

theorem arcLin_toR (k : Vec3) (a b : ℚ) (v : Vec3) :
    (arcLin k a b v).toR = linR k.toR (alQ (RV.normSq k.toR) a b) (beQ (RV.normSq k.toR) a b) v.toR := by
  ext <;> simp [arcLin, linR, parR, parV, alQ, beQ, Vec3.smul, RV.smul, Vec3.cross, RV.cross, Vec3.dot,
    RV.dot, Vec3.normSq, RV.normSq, Vec3.toR]

theorem dot_linR (k : RV) (α β : ℝ) (n v : RV) :
    RV.dot n (linR k α β v) = RV.dot (linR k α (-β) n) v := by
  simp only [linR, parR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x,
    RV.smul_y, RV.smul_z, RV.cross_x, RV.cross_y, RV.cross_z]
  ring

theorem linR_add (k : RV) (α β : ℝ) (v w : RV) : linR k α β (v + w) = linR k α β v + linR k α β w := by
  ext <;> simp [linR, parR, RV.smul, RV.dot, RV.cross] <;> ring

theorem dot_linR_split (k : RV) (α β : ℝ) (n v : RV) :
    RV.dot n (linR k α β v) =
      RV.dot n (parR k v) + α * RV.dot n (v - parR k v) + β * RV.dot n (RV.cross k v) := by
  simp only [linR, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.smul_x, RV.smul_y, RV.smul_z]
  ring

theorem le_of_sq_le' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  have hc := lt_of_not_ge hc
  nlinarith

theorem sqrtUp_spec (X : ℚ) : 0 ≤ sqrtUp X ∧ X ≤ sqrtUp X ^ 2 := by
  unfold sqrtUp
  dsimp only
  split_ifs with h
  · exact ⟨h.2, h.1⟩
  · have h1 := le_max_left X 0
    have h2 := le_max_right X 0
    constructor <;> nlinarith

/-- The cylinder's largest value of m·(p − c). -/
theorem tyre_dot {c p : RV} {R W : ℝ} (hp : p ∈ Tyre c R W) (hR : 0 ≤ R) (m : RV) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : m.x ^ 2 + m.z ^ 2 ≤ s ^ 2) : RV.dot m (p - c) ≤ W / 2 * max m.y (-m.y) + R * s := by
  obtain ⟨hy, hxz⟩ := hp
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  have h1 : m.y * (p.y - c.y) ≤ W / 2 * max m.y (-m.y) := by
    rcases le_total 0 m.y with h | h
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]; nlinarith
  have cs : (m.x * (p.x - c.x) + m.z * (p.z - c.z)) ^ 2 ≤
      (m.x ^ 2 + m.z ^ 2) * ((p.x - c.x) ^ 2 + (p.z - c.z) ^ 2) := by
    nlinarith [sq_nonneg (m.x * (p.z - c.z) - m.z * (p.x - c.x))]
  have h2 : (m.x * (p.x - c.x) + m.z * (p.z - c.z)) ^ 2 ≤ (R * s) ^ 2 := by
    calc _ ≤ _ := cs
      _ ≤ s ^ 2 * R ^ 2 := mul_le_mul hs hxz (by positivity) (by positivity)
      _ = (R * s) ^ 2 := by ring
  have h3 := le_of_sq_le' (mul_nonneg hR hs0) h2
  simp only [RV.dot, RV.sub_x, RV.sub_y, RV.sub_z]
  linarith

theorem cylSup_cast (R W : ℚ) (m : Vec3) :
    ((cylSup R W m : ℚ) : ℝ) = (W : ℝ) / 2 * max m.toR.y (-m.toR.y) +
      R * (sqrtUp (m.x ^ 2 + m.z ^ 2) : ℝ) := by
  simp only [cylSup, Vec3.toR_y]
  push_cast
  ring

theorem tyre_le_cylSup {c p : RV} {R W : ℚ} (hp : p ∈ Tyre c R W) (hR : 0 ≤ R) (m : Vec3) :
    RV.dot m.toR (p - c) ≤ ((cylSup R W m : ℚ) : ℝ) := by
  rw [cylSup_cast]
  obtain ⟨h0, h1⟩ := sqrtUp_spec (m.x ^ 2 + m.z ^ 2)
  refine tyre_dot hp (by exact_mod_cast hR) m.toR (by exact_mod_cast h0) ?_
  simp only [Vec3.toR_x, Vec3.toR_z]
  exact_mod_cast h1

/-- One of the three images: n·(o + L(p − o)) is at most `sweptOne`. -/
theorem one_le (sc : SteerCorner) (hR : 0 ≤ sc.R) (n : Vec3) (a b : ℚ) {p : RV}
    (hp : p ∈ Tyre sc.c.toR sc.R sc.W) :
    RV.dot n.toR (sc.o.toR + linR sc.k.toR (alQ (RV.normSq sc.k.toR) a b) (beQ (RV.normSq sc.k.toR) a b)
      (p - sc.o.toR)) ≤ ((sweptOne sc n a b : ℚ) : ℝ) := by
  have hsplit : p - sc.o.toR = (sc.c - sc.o).toR + (p - sc.c.toR) := by
    rw [Vec3.toR_sub]; ext <;> simp
  have hm : (arcLin sc.k (-a) (-b) n).toR = linR sc.k.toR (alQ (RV.normSq sc.k.toR) a b)
      (-beQ (RV.normSq sc.k.toR) a b) n.toR := by
    rw [arcLin_toR]
    congr 1
    · simp only [alQ]; push_cast; ring_nf
    · simp only [beQ]; push_cast; ring_nf
  have hc := tyre_le_cylSup hp hR (arcLin sc.k (-a) (-b) n)
  rw [hm, ← dot_linR] at hc
  have e1 : ((n.dot (sc.o + arcLin sc.k a b (sc.c - sc.o)) : ℚ) : ℝ) =
      RV.dot n.toR (sc.o.toR + linR sc.k.toR (alQ (RV.normSq sc.k.toR) a b) (beQ (RV.normSq sc.k.toR) a b)
        (sc.c - sc.o).toR) := by
    rw [Vec3.cast_dot, Vec3.toR_add, arcLin_toR]
  simp only [sweptOne]
  push_cast
  rw [e1, hsplit, linR_add]
  have hd : ∀ x y z : RV, RV.dot n.toR (x + (y + z)) = RV.dot n.toR (x + y) + RV.dot n.toR z := by
    intro x y z; simp only [RV.dot, RV.add_x, RV.add_y, RV.add_z]; ring
  rw [hd]
  linarith

/-- The convex weights that put the turn by u in the triangle of the turns by u₁, u₂ and the
meeting point of their tangents. -/
theorem coeffs {K u u1 u2 : ℝ} (hK : 0 < K) (h12 : u1 < u2) (hD : 0 < 1 + u1 * u2 * K) (hu1 : u1 ≤ u)
    (hu2 : u ≤ u2) :
    ∃ l1 l2 l3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ l1 + l2 + l3 = 1 ∧
      l1 * alQ K u1 u1 + l2 * alQ K u2 u2 + l3 * alQ K u1 u2 = alQ K u u ∧
      l1 * beQ K u1 u1 + l2 * beQ K u2 u2 + l3 * beQ K u1 u2 = beQ K u u := by
  have hd : 0 < (u1 - u2) ^ 2 := by nlinarith
  have hDu : 0 < 1 + u * u * K := by nlinarith [mul_self_nonneg u]
  have hD1 : 0 < 1 + u1 * u1 * K := by nlinarith [mul_self_nonneg u1]
  have hD2 : 0 < 1 + u2 * u2 * K := by nlinarith [mul_self_nonneg u2]
  have hden : 0 < (u1 - u2) ^ 2 * (1 + u * u * K) := mul_pos hd hDu
  have n0 : u1 - u2 ≠ 0 := sub_ne_zero.mpr h12.ne
  have n1 := hDu.ne'
  have n2 := hD1.ne'
  have n3 := hD2.ne'
  have n4 := hD.ne'
  have n5 : 1 + u2 * u1 * K ≠ 0 := by rw [mul_comm u2 u1]; exact n4
  have h3 : 0 ≤ (u - u1) * (u2 - u) * (1 + u1 * u2 * K) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le
  refine ⟨(u - u2) ^ 2 * (1 + u1 * u1 * K) / ((u1 - u2) ^ 2 * (1 + u * u * K)),
    (u - u1) ^ 2 * (1 + u2 * u2 * K) / ((u1 - u2) ^ 2 * (1 + u * u * K)),
    2 * ((u - u1) * (u2 - u) * (1 + u1 * u2 * K)) / ((u1 - u2) ^ 2 * (1 + u * u * K)),
    div_nonneg (mul_nonneg (sq_nonneg _) hD1.le) hden.le,
    div_nonneg (mul_nonneg (sq_nonneg _) hD2.le) hden.le,
    div_nonneg (by linarith) hden.le, ?_, ?_, ?_⟩
  · field_simp
    ring
  · simp only [alQ]
    field_simp
    ring
  · simp only [beQ]
    field_simp
    ring

/-- The point p turned to u and raised by h. -/
noncomputable def turnedR (sc : SteerCorner) (u h : ℝ) (p : RV) : RV :=
  sc.o.toR + linR sc.k.toR (alQ (RV.normSq sc.k.toR) u u) (beQ (RV.normSq sc.k.toR) u u) (p - sc.o.toR) +
    ⟨0, 0, h⟩

theorem normSq_k_pos {sc : SteerCorner} (hk : 0 < sc.k.z) : 0 < RV.normSq sc.k.toR := by
  rw [RV.normSq_eq]
  have : (0 : ℝ) < sc.k.toR.z := by simp only [Vec3.toR_z]; exact_mod_cast hk
  nlinarith [sq_nonneg sc.k.toR.x, sq_nonneg sc.k.toR.y]

/-- Over a step, every turned and raised tyre point is within `sweptSup`. -/
theorem step_le (sc : SteerCorner) (hR : 0 ≤ sc.R) (hk : 0 < sc.k.z) {u1 u2 : ℚ} (h12 : u1 < u2)
    (hD : 0 < 1 + u1 * u2 * sc.k.normSq) {u h : ℝ} (hu1 : (u1 : ℝ) ≤ u) (hu2 : u ≤ u2)
    (hh1 : (sc.hlo : ℝ) ≤ h) (hh2 : h ≤ sc.hhi) {p : RV} (hp : p ∈ Tyre sc.c.toR sc.R sc.W) (n : Vec3) :
    RV.dot n.toR (turnedR sc u h p) ≤ ((sweptSup sc u1 u2 n : ℚ) : ℝ) := by
  set K := RV.normSq sc.k.toR
  have hK : 0 < K := normSq_k_pos hk
  have hD' : 0 < 1 + (u1 : ℝ) * u2 * K := by
    have : ((1 + u1 * u2 * sc.k.normSq : ℚ) : ℝ) = 1 + (u1 : ℝ) * u2 * K := by
      simp only [K]; rw [← Vec3.cast_normSq]; push_cast; ring
    rw [← this]; exact_mod_cast hD
  obtain ⟨l1, l2, l3, p1, p2, p3, hs, ha, hb⟩ :=
    coeffs hK (by exact_mod_cast h12) hD' hu1 hu2
  set w := p - sc.o.toR
  have f : ∀ α β : ℝ, RV.dot n.toR (sc.o.toR + linR sc.k.toR α β w) =
      RV.dot n.toR sc.o.toR + RV.dot n.toR (parR sc.k.toR w) + α * RV.dot n.toR (w - parR sc.k.toR w) +
        β * RV.dot n.toR (RV.cross sc.k.toR w) := by
    intro α β
    have : RV.dot n.toR (sc.o.toR + linR sc.k.toR α β w) =
        RV.dot n.toR sc.o.toR + RV.dot n.toR (linR sc.k.toR α β w) := by
      simp only [RV.dot, RV.add_x, RV.add_y, RV.add_z]; ring
    rw [this, dot_linR_split]; ring
  have e1 := one_le sc hR n u1 u1 hp
  have e2 := one_le sc hR n u2 u2 hp
  have e3 := one_le sc hR n u1 u2 hp
  rw [f] at e1 e2 e3
  have hturn : RV.dot n.toR (turnedR sc u h p) =
      RV.dot n.toR (sc.o.toR + linR sc.k.toR (alQ K u u) (beQ K u u) w) + h * n.toR.z := by
    simp only [turnedR, RV.dot, RV.add_x, RV.add_y, RV.add_z]; ring
  rw [hturn, f, ← ha, ← hb]
  have hz : h * n.toR.z ≤ max ((sc.hlo : ℝ) * n.toR.z) ((sc.hhi : ℝ) * n.toR.z) := by
    rcases le_total 0 n.toR.z with hn | hn
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hh2 hn)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hh1 hn)
  have hsw : ((sweptSup sc u1 u2 n : ℚ) : ℝ) =
      max (max ((sweptOne sc n u1 u1 : ℚ) : ℝ) (sweptOne sc n u2 u2)) (sweptOne sc n u1 u2) +
        max ((sc.hlo : ℝ) * n.toR.z) ((sc.hhi : ℝ) * n.toR.z) := by
    simp only [sweptSup, Vec3.toR_z]; push_cast; ring
  rw [hsw]
  set M := max (max ((sweptOne sc n u1 u1 : ℚ) : ℝ) (sweptOne sc n u2 u2)) (sweptOne sc n u1 u2)
  have m1 : ((sweptOne sc n u1 u1 : ℚ) : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have m2 : ((sweptOne sc n u2 u2 : ℚ) : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have m3 : ((sweptOne sc n u1 u2 : ℚ) : ℝ) ≤ M := le_max_right _ _
  have q1 := mul_le_mul_of_nonneg_left (le_trans e1 m1) p1
  have q2 := mul_le_mul_of_nonneg_left (le_trans e2 m2) p2
  have q3 := mul_le_mul_of_nonneg_left (le_trans e3 m3) p3
  have hl3 : l3 = 1 - l1 - l2 := by linarith
  subst hl3
  linarith

/-- A step shown clear keeps every obstacle off the turned tyre. -/
theorem stepClear_spec (sc : SteerCorner) (hR : 0 ≤ sc.R) (hk : 0 < sc.k.z) {obs : List Obs} {u1 u2 : ℚ}
    (h12 : u1 < u2) (hD : 0 < 1 + u1 * u2 * sc.k.normSq) (hc : stepClear sc obs u1 u2 = true)
    {u h : ℝ} (hu1 : (u1 : ℝ) ≤ u) (hu2 : u ≤ u2) (hh1 : (sc.hlo : ℝ) ≤ h) (hh2 : h ≤ sc.hhi) {p : RV}
    (hp : p ∈ Tyre sc.c.toR sc.R sc.W) : ∀ o ∈ obs, ∀ q, ObsMem o q → q ≠ turnedR sc u h p := by
  intro o ho q hq hqe
  have hle := fun n => step_le sc hR hk h12 hD hu1 hu2 hh1 hh2 hp n
  simp only [stepClear, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hc
  rcases hc o ho with ⟨_, ⟨n, _, rfl⟩, hb⟩ | ⟨n, _, hb⟩
  · have := beyond_spec hb (q := q) (obs_bounds hq)
    have := hle n
    rw [← hqe] at this
    linarith
  · have := beyond_spec hb hq
    have := hle n
    rw [← hqe] at this
    linarith

/-! ## Covering the stops -/

theorem gridQ_cover (sc : SteerCorner) (obs : List Obs) : ∀ (m : ℕ) (a s : ℚ) (u : ℝ),
    stepsClear sc obs (gridQ a s (m + 1)) = true → (a : ℝ) ≤ u → u ≤ ((a + (m + 1) * s : ℚ) : ℝ) →
    ∃ u1 u2 : ℚ, u1 < u2 ∧ 0 < 1 + u1 * u2 * sc.k.normSq ∧ stepClear sc obs u1 u2 = true ∧
      (u1 : ℝ) ≤ u ∧ u ≤ u2 := by
  intro m
  induction m with
  | zero =>
    intro a s u h h1 h2
    simp only [gridQ, stepsClear, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨a, a + s, h.1.1.1, h.1.1.2, h.1.2, h1, ?_⟩
    simpa using h2
  | succ m ih =>
    intro a s u h h1 h2
    have h' := h
    simp only [gridQ, stepsClear, Bool.and_eq_true, decide_eq_true_eq] at h'
    by_cases hu : u ≤ ((a + s : ℚ) : ℝ)
    · exact ⟨a, a + s, h'.1.1.1, h'.1.1.2, h'.1.2, h1, hu⟩
    · refine ih (a + s) s u ?_ (le_of_lt (lt_of_not_ge hu)) ?_
      · exact h'.2
      · have : ((a + s + (↑m + 1) * s : ℚ) : ℝ) = ((a + (↑(m + 1) + 1) * s : ℚ) : ℝ) := by
          push_cast; ring
        rw [this]; exact h2

/-! ## From angles to u -/

theorem tanHalfUp_cast (a : ℚ) :
    ((tanHalfUp a : ℚ) : ℝ) = ((a : ℝ) * (31416 / 10000) / 360) / (1 - ((a : ℝ) * (31416 / 10000) / 360) ^ 2 / 2) := by
  simp only [tanHalfUp]; push_cast; ring

theorem tanHalf_le {a : ℚ} (ha0 : 0 ≤ a) (ha : a ≤ 90) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ (a : ℝ) * π / 360) :
    0 < Real.cos y ∧ 0 ≤ Real.sin y / Real.cos y ∧ Real.sin y / Real.cos y ≤ ((tanHalfUp a : ℚ) : ℝ) ∧
      0 ≤ ((tanHalfUp a : ℚ) : ℝ) := by
  rw [tanHalfUp_cast]
  set X := (a : ℝ) * (31416 / 10000) / 360
  have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha' : (a : ℝ) ≤ 90 := by exact_mod_cast ha
  have hpi := Real.pi_lt_d4
  have hyX : y ≤ X := by
    calc y ≤ (a : ℝ) * π / 360 := hy
      _ ≤ X := by simp only [X]; nlinarith
  have hX0 : 0 ≤ X := by simp only [X]; positivity
  have hX1 : X ≤ 79 / 100 := by simp only [X]; nlinarith
  have hden : 0 < 1 - X ^ 2 / 2 := by nlinarith
  have hcos : 1 - X ^ 2 / 2 ≤ Real.cos y := by
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    nlinarith
  have hc : 0 < Real.cos y := lt_of_lt_of_le hden hcos
  have hs0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_gt_three])
  have hs : Real.sin y ≤ X := le_trans (Real.sin_le hy0) hyX
  refine ⟨hc, div_nonneg hs0 hc.le, ?_, div_nonneg hX0 hden.le⟩
  rw [div_le_div_iff₀ hc hden]
  nlinarith

theorem sqrtUp_inv_ge {K : ℝ} (hK : 0 < K) {k : Vec3} (hkK : RV.normSq k.toR = K) :
    1 / Real.sqrt K ≤ ((sqrtUp (1 / k.normSq) : ℚ) : ℝ) := by
  obtain ⟨h0, h1⟩ := sqrtUp_spec (1 / k.normSq)
  have h1' : 1 / K ≤ ((sqrtUp (1 / k.normSq) : ℚ) : ℝ) ^ 2 := by
    rw [← hkK, ← Vec3.cast_normSq]
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this
    exact this
  have hr : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  refine le_of_sq_le' (by exact_mod_cast h0) ?_
  rw [div_pow, Real.sq_sqrt hK.le]
  simpa using h1'

theorem angle_u (sc : SteerCorner) (hk : 0 < sc.k.z) (hL0 : 0 ≤ sc.aL) (hL : sc.aL ≤ 90) (hR0 : 0 ≤ sc.aR)
    (hR : sc.aR ≤ 90) {θ : ℝ} (h1 : -((sc.aR : ℝ) * π / 180) ≤ θ) (h2 : θ ≤ (sc.aL : ℝ) * π / 180) :
    ∃ u : ℝ, -((uRight sc : ℚ) : ℝ) ≤ u ∧ u ≤ ((uLeft sc : ℚ) : ℝ) ∧
      Real.cos θ = alQ (RV.normSq sc.k.toR) u u ∧
      Real.sin θ / Real.sqrt (RV.normSq sc.k.toR) = beQ (RV.normSq sc.k.toR) u u := by
  set K := RV.normSq sc.k.toR
  have hK : 0 < K := normSq_k_pos hk
  set r := Real.sqrt K
  have hr : 0 < r := Real.sqrt_pos.mpr hK
  have hrK : r ^ 2 = K := Real.sq_sqrt hK.le
  have hS := sqrtUp_inv_ge hK (k := sc.k) rfl
  have hS0 : (0 : ℝ) ≤ ((sqrtUp (1 / sc.k.normSq) : ℚ) : ℝ) := by exact_mod_cast (sqrtUp_spec _).1
  set y := θ / 2
  have hθ : θ = 2 * y := by simp only [y]; ring
  -- the half-angle tangent t, bounded by the stop on its side
  obtain ⟨hc, ht⟩ : 0 < Real.cos y ∧ -((tanHalfUp sc.aR : ℚ) : ℝ) ≤ Real.sin y / Real.cos y ∧
      Real.sin y / Real.cos y ≤ ((tanHalfUp sc.aL : ℚ) : ℝ) ∧ 0 ≤ ((tanHalfUp sc.aL : ℚ) : ℝ) ∧
      0 ≤ ((tanHalfUp sc.aR : ℚ) : ℝ) := by
    have bR := tanHalf_le hR0 hR (y := 0) le_rfl
      (div_nonneg (mul_nonneg (by exact_mod_cast hR0) Real.pi_pos.le) (by norm_num))
    have bL := tanHalf_le hL0 hL (y := 0) le_rfl
      (div_nonneg (mul_nonneg (by exact_mod_cast hL0) Real.pi_pos.le) (by norm_num))
    rcases le_total 0 y with hy | hy
    · obtain ⟨c1, c2, c3, _⟩ := tanHalf_le hL0 hL hy (by simp only [y]; linarith)
      exact ⟨c1, by linarith [bR.2.2.2], c3, bL.2.2.2, bR.2.2.2⟩
    · obtain ⟨c1, c2, c3, _⟩ := tanHalf_le hR0 hR (y := -y) (by linarith) (by simp only [y]; linarith)
      rw [Real.cos_neg, Real.sin_neg, neg_div] at *
      exact ⟨c1, by linarith, by linarith [bL.2.2.2], bL.2.2.2, bR.2.2.2⟩
  obtain ⟨ht1, ht2, hL0', hR0'⟩ := ht
  set s := Real.sin y
  set c := Real.cos y
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  refine ⟨s / c / r, ?_, ?_, ?_, ?_⟩
  · -- −uR ≤ t/r
    have : -((uRight sc : ℚ) : ℝ) = -((tanHalfUp sc.aR : ℚ) : ℝ) * ((sqrtUp (1 / sc.k.normSq) : ℚ) : ℝ) := by
      simp only [uRight]; push_cast; ring
    rw [this]
    rcases le_total 0 (s / c) with h0 | h0
    · have : 0 ≤ s / c / r := div_nonneg h0 hr.le
      nlinarith [mul_nonneg hR0' hS0]
    · have e : s / c / r = (s / c) * (1 / r) := by ring
      rw [e]
      have : 0 ≤ 1 / r := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hS hR0']
  · have : ((uLeft sc : ℚ) : ℝ) = ((tanHalfUp sc.aL : ℚ) : ℝ) * ((sqrtUp (1 / sc.k.normSq) : ℚ) : ℝ) := by
      simp only [uLeft]; push_cast; ring
    rw [this]
    rcases le_total 0 (s / c) with h0 | h0
    · have e : s / c / r = (s / c) * (1 / r) := by ring
      rw [e]
      have : 0 ≤ 1 / r := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hS hL0']
    · have : s / c / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hr.le
      nlinarith [mul_nonneg hL0' hS0]
  · have hc' := hc.ne'
    have hu : s / c / r * (s / c / r) * r ^ 2 = s ^ 2 / c ^ 2 := by field_simp
    have h1 : 1 + s ^ 2 / c ^ 2 = 1 / c ^ 2 := by field_simp; linarith
    rw [hθ, Real.cos_two_mul]
    simp only [alQ]
    rw [← hrK, hu, h1]
    field_simp
    linarith
  · have hc' := hc.ne'
    have hr' := hr.ne'
    have hu : s / c / r * (s / c / r) * r ^ 2 = s ^ 2 / c ^ 2 := by field_simp
    have h1 : 1 + s ^ 2 / c ^ 2 = 1 / c ^ 2 := by field_simp; linarith
    rw [hθ, Real.sin_two_mul]
    simp only [beQ]
    rw [← hrK, hu, h1]
    field_simp
    ring

/-! ## The check -/

theorem steerCorner_ok {d : Design} {w : Wheel} {sc : SteerCorner} (h : steerCorner? d w = some sc) :
    0 < sc.k.z ∧ 0 ≤ sc.R ∧ 0 ≤ sc.aL ∧ sc.aL ≤ 90 ∧ 0 ≤ sc.aR ∧ sc.aR ≤ 90 := by
  unfold steerCorner? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨wt, _, kl, _, ku, _, aL, _, aR, _, h⟩ := h
  split_ifs at h with hc
  obtain ⟨_, _, h1, h2, _, _, h3, h4, h5, h6⟩ := hc
  cases h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem corner_clear {d : Design} {w : Wheel} {sc : SteerCorner} (h : steerCorner? d w = some sc)
    (hs : stepsClear sc (steerObs d) (steerUs sc) = true) : Clear d (fun _ => true) (SteerSwept sc) := by
  obtain ⟨hk, hR, hL0, hL, hR0, hR9⟩ := steerCorner_ok h
  refine clear_of_obs fun o ho q hq hqS => ?_
  obtain ⟨θ, hh, p, hp, hθ1, hθ2, hh1, hh2, rfl⟩ := hqS
  obtain ⟨u, hu1, hu2, hcos, hsin⟩ := angle_u sc hk hL0 hL hR0 hR9 hθ1 hθ2
  obtain ⟨u1, u2, h12, hD, hc, hv1, hv2⟩ := gridQ_cover sc (steerObs d) 15 (-uRight sc)
    ((uLeft sc + uRight sc) / 16) u hs (by push_cast; exact hu1)
    (by have : ((-uRight sc + ((15 : ℕ) + 1) * ((uLeft sc + uRight sc) / 16) : ℚ) : ℝ) = (uLeft sc : ℝ) := by
          push_cast; ring
        rw [this]; exact hu2)
  refine stepClear_spec sc hR hk h12 hD hc hv1 hv2 hh1 hh2 hp o ho _ hq ?_
  simp only [turnedR, rotAbout, hcos, hsin]

theorem V_3_2_4_a.decides (d : Design) : Decides (V_3_2_4_a.decide d) (V_3_2_4_a.Spec d) := by
  show Decides (match d.wheels.filter isFront with
    | [] => .unknown
    | ws => if ws.all (fun w => cornerClear d w == .yes) then .yes else .unknown) _
  unfold V_3_2_4_a.Spec
  rcases hf : d.wheels.filter isFront with _ | ⟨w0, ws⟩
  · exact Decides.unknown _
  · dsimp only
    split_ifs with hall
    · refine ⟨fun _ => ⟨List.cons_ne_nil _ _, fun w hw => ?_⟩, fun h => nomatch h⟩
      have hw' := List.all_eq_true.mp hall w hw
      simp only [cornerClear, beq_iff_eq] at hw'
      split at hw'
      · rename_i sc hsc
        split_ifs at hw' with hst
        exact ⟨sc, hsc, corner_clear hsc hst⟩
      · exact nomatch hw'
    · exact Decides.unknown _

/-! ## V.3.2.5 -/

def V_3_2_5.Spec (d : Design) : Prop := freePlays d ≠ [] ∧ ∀ f ∈ freePlays d, f < 7

theorem V_3_2_5.decides (d : Design) : Decides (V_3_2_5.decide d) (V_3_2_5.Spec d) := by
  show Decides (match freePlays d with
    | [] => .unknown
    | fs => Tri.ofBool (fs.all (· < 7))) _
  unfold V_3_2_5.Spec
  rcases hf : freePlays d with _ | ⟨f, fs⟩
  · exact Decides.unknown _
  · refine Decides.ofBool ?_
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨List.cons_ne_nil _ _, h⟩, fun h => h.2⟩

end Chassis
