import ChassisProofs.Rules.LapPosition

/-! # T.1.1 Cockpit Opening and T.1.2 Internal Cross Section: statements and proofs

A template position is the convex hull of its vertices (`Hull`). The executable check shows
each obstacle clear of a region by a plane with the region on one side and the obstacle
strictly on the other (`regionClear_spec`). -/

namespace Chassis

/-! ## Largest and smallest values -/

theorem listMax_ge (d : ℚ) (l : List ℚ) : d ≤ listMax d l ∧ ∀ x ∈ l, x ≤ listMax d l := by
  induction l generalizing d with
  | nil => exact ⟨le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (max d x)
    refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans (le_max_right _ _) h1
    · exact h2 y hy

theorem listMin_le (d : ℚ) (l : List ℚ) : listMin d l ≤ d ∧ ∀ x ∈ l, listMin d l ≤ x := by
  induction l generalizing d with
  | nil => exact ⟨le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (min d x)
    refine ⟨le_trans h1 (min_le_left _ _), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 y hy

theorem listMax_neg (a : ℚ) (l : List ℚ) : listMax (-a) (l.map (fun x => -x)) = -listMin a l := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listMax, listMin, max_neg_neg, ih]

theorem dot_le_supDot (R : CRegion) (n : Vec3) {v : Vec3} (hv : v ∈ R.verts) : n.dot v ≤ R.supDot n := by
  unfold CRegion.supDot
  rcases R with ⟨verts, up, edges, sweeps⟩
  cases verts with
  | nil => exact nomatch hv
  | cons w ws =>
    obtain ⟨h1, h2⟩ := listMax_ge (n.dot w) (ws.map n.dot)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h1
    · exact h2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

/-! ## Convex hulls -/

/-- The convex hull of a list of points: each point, and every point on a segment from the
first point to a point of the hull of the rest. -/
def Hull : List RV → Set RV
  | [] => ∅
  | v :: vs => {p | p = v ∨ ∃ q ∈ Hull vs, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = v + RV.smul t (q - v)}

theorem dot_comb (n v q : RV) (t : ℝ) :
    RV.dot n (v + RV.smul t (q - v)) = (1 - t) * RV.dot n v + t * RV.dot n q := by
  simp only [RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.smul_x, RV.smul_y, RV.smul_z, RV.sub_x, RV.sub_y,
    RV.sub_z]
  ring

/-- A linear bound on every vertex holds on the hull. -/
theorem hull_le {n : RV} {c : ℝ} : ∀ {vs : List RV}, (∀ v ∈ vs, RV.dot n v ≤ c) → ∀ p ∈ Hull vs, RV.dot n p ≤ c
  | [], _, _, hp => nomatch hp
  | v :: vs, h, p, hp => by
    have hv := h v List.mem_cons_self
    rcases hp with rfl | ⟨q, hq, t, h0, h1, rfl⟩
    · exact hv
    · have hq' := hull_le (fun w hw => h w (List.mem_cons_of_mem _ hw)) q hq
      rw [dot_comb]
      nlinarith

theorem hull_translate (D : RV) : ∀ {vs : List RV} {p : RV}, p ∈ Hull vs → p + D ∈ Hull (vs.map (· + D))
  | [], _, hp => nomatch hp
  | v :: vs, p, hp => by
    rcases hp with rfl | ⟨q, hq, t, h0, h1, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨q + D, hull_translate D hq, t, h0, h1, ?_⟩
      ext <;> simp <;> ring

theorem hull_untranslate (D : RV) : ∀ {vs : List RV} {p : RV}, p ∈ Hull (vs.map (· + D)) →
    ∃ y ∈ Hull vs, p = y + D
  | [], _, hp => nomatch hp
  | v :: vs, p, hp => by
    rcases hp with rfl | ⟨q, hq, t, h0, h1, rfl⟩
    · exact ⟨v, Or.inl rfl, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hull_untranslate D hq
      refine ⟨v + RV.smul t (y - v), Or.inr ⟨y, hy, t, h0, h1, rfl⟩, ?_⟩
      ext <;> simp <;> ring

/-! ## Regions and obstacles -/

/-- Every plane the check may use bounds the set `S` by the region's vertices. -/
def Supports (R : CRegion) (S : Set RV) : Prop :=
  ∀ n : Vec3, R.planeOK n = true → ∀ p ∈ S, RV.dot n.toR p ≤ (R.supDot n : ℝ)

/-- The points of an obstacle: a tube of radius r around a centreline segment, or a box. -/
def ObsMem : Obs → RV → Prop
  | .ball _ a b r, q => ∃ c ∈ lineSet a.toR b.toR, RV.normSq (q - c) ≤ (r : ℝ) ^ 2
  | .box _ lo hi, q => InBoxV lo hi q

theorem min_mul_le {a lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : min (a * lo) (a * hi) ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left h1 ha)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left h2 ha)

theorem seg_min {a b t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : min a b ≤ a + t * (b - a) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

theorem seg_max {a b t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem beyond_spec {o : Obs} {n : Vec3} {c : ℚ} (h : o.beyond n c = true) {q : RV} (hq : ObsMem o q) :
    (c : ℝ) < RV.dot n.toR q := by
  cases o with
  | ball name a b r =>
    obtain ⟨p, ⟨t, h0, h1, rfl⟩, hn⟩ := hq
    simp only [Obs.beyond, decide_eq_true_eq] at h
    obtain ⟨hc, hr⟩ := h
    have hc' : (c : ℝ) < min (RV.dot n.toR a.toR) (RV.dot n.toR b.toR) := by
      rw [← Vec3.cast_dot, ← Vec3.cast_dot]; exact_mod_cast hc
    have hr' : (r : ℝ) ^ 2 * RV.normSq n.toR < (min (RV.dot n.toR a.toR) (RV.dot n.toR b.toR) - c) ^ 2 := by
      rw [← Vec3.cast_dot, ← Vec3.cast_dot, ← Vec3.cast_normSq]; exact_mod_cast hr
    set m := min (RV.dot n.toR a.toR) (RV.dot n.toR b.toR)
    set w := q - (a.toR + RV.smul t (b.toR - a.toR))
    have hm : m ≤ RV.dot n.toR (a.toR + RV.smul t (b.toR - a.toR)) := by
      rw [dot_comb]
      rcases le_total (RV.dot n.toR a.toR) (RV.dot n.toR b.toR) with hab | hab
      · have : m = RV.dot n.toR a.toR := min_eq_left hab
        rw [this]; nlinarith
      · have : m = RV.dot n.toR b.toR := min_eq_right hab
        rw [this]; nlinarith
    have hcs := RV.dot_sq_le n.toR w
    have hnn := RV.normSq_nonneg n.toR
    have hw : RV.dot n.toR w ^ 2 < (m - c) ^ 2 := by nlinarith
    have hsplit : RV.dot n.toR q = RV.dot n.toR (a.toR + RV.smul t (b.toR - a.toR)) + RV.dot n.toR w := by
      simp only [w, RV.dot, RV.add_x, RV.add_y, RV.add_z, RV.smul_x, RV.smul_y, RV.smul_z, RV.sub_x,
        RV.sub_y, RV.sub_z]
      ring
    rw [hsplit]
    by_contra hcon
    have hcon := not_lt.mp hcon
    nlinarith
  | box name lo hi =>
    simp only [Obs.beyond, decide_eq_true_eq] at h
    obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := hq
    have hb : ((boxMinDot n lo hi : ℚ) : ℝ) ≤ RV.dot n.toR q := by
      simp only [boxMinDot, RV.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
      push_cast
      have := min_mul_le (a := (n.x : ℝ)) hx1 hx2
      have := min_mul_le (a := (n.y : ℝ)) hy1 hy2
      have := min_mul_le (a := (n.z : ℝ)) hz1 hz2
      linarith
    exact lt_of_lt_of_le (by exact_mod_cast h) hb

theorem sepBy_spec {R : CRegion} {S : Set RV} (hS : Supports R S) {o : Obs} {n : Vec3}
    (h : sepBy R o n = true) {q : RV} (hq : ObsMem o q) : q ∉ S := by
  simp only [sepBy, Bool.and_eq_true] at h
  intro hqS
  have h1 := hS n h.1 q hqS
  have h2 := beyond_spec h.2 hq
  linarith

theorem mem_planes {R : CRegion} {n : Vec3} {c : ℚ} (h : (n, c) ∈ R.planes) :
    R.planeOK n = true ∧ c = R.supDot n := by
  simp only [CRegion.planes, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
  obtain ⟨n', ⟨_, hok⟩, rfl, rfl⟩ := h
  exact ⟨hok, rfl⟩

theorem clearOfP_spec {R : CRegion} {S : Set RV} (hS : Supports R S) {o : Obs}
    (h : clearOfP R R.planes o = true) {q : RV} (hq : ObsMem o q) : q ∉ S := by
  simp only [clearOfP, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨n, c⟩, hp, hb⟩ | ⟨n, _, hs⟩
  · obtain ⟨hok, rfl⟩ := mem_planes hp
    exact sepBy_spec hS (n := n) (by simp only [sepBy, hok, Bool.true_and]; exact hb) hq
  · exact sepBy_spec hS hs hq

/-! ## Axis bounds -/

theorem dot_ex (w : Vec3) : ex3.dot w = w.x := by simp [Vec3.dot, ex3]
theorem dot_ey (w : Vec3) : ey3.dot w = w.y := by simp [Vec3.dot, ey3]
theorem dot_ez (w : Vec3) : ez3.dot w = w.z := by simp [Vec3.dot, ez3]
theorem dot_nex (w : Vec3) : (negV ex3).dot w = -w.x := by simp [Vec3.dot, ex3, negV]
theorem dot_ney (w : Vec3) : (negV ey3).dot w = -w.y := by simp [Vec3.dot, ey3, negV]
theorem dot_nez (w : Vec3) : (negV ez3).dot w = -w.z := by simp [Vec3.dot, ez3, negV]

theorem supDot_axes (R : CRegion) :
    R.supDot ex3 = (vminmax R.verts).2.x ∧ R.supDot ey3 = (vminmax R.verts).2.y ∧
    R.supDot ez3 = (vminmax R.verts).2.z ∧ R.supDot (negV ex3) = -(vminmax R.verts).1.x ∧
    R.supDot (negV ey3) = -(vminmax R.verts).1.y ∧ R.supDot (negV ez3) = -(vminmax R.verts).1.z := by
  unfold CRegion.supDot vminmax
  rcases R with ⟨verts, up, edges, sweeps⟩
  cases verts with
  | nil => simp [Vec3.zero]
  | cons v vs =>
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dot_ex, List.map_congr_left (fun w _ => dot_ex w)]
    · rw [dot_ey, List.map_congr_left (fun w _ => dot_ey w)]
    · rw [dot_ez, List.map_congr_left (fun w _ => dot_ez w)]
    · rw [dot_nex, List.map_congr_left (fun w _ => dot_nex w), ← listMax_neg, List.map_map]; rfl
    · rw [dot_ney, List.map_congr_left (fun w _ => dot_ney w), ← listMax_neg, List.map_map]; rfl
    · rw [dot_nez, List.map_congr_left (fun w _ => dot_nez w), ← listMax_neg, List.map_map]; rfl

/-- Bounds of the region's points from its vertices' bounds. -/
theorem region_bounds {R : CRegion} {S : Set RV} (hS : Supports R S) {p : RV} (hp : p ∈ S) :
    p.x ≤ (vminmax R.verts).2.x ∧ ((vminmax R.verts).1.x : ℝ) ≤ p.x ∧
    p.y ≤ (vminmax R.verts).2.y ∧ ((vminmax R.verts).1.y : ℝ) ≤ p.y ∧
    ((vminmax R.verts).1.z : ℝ) ≤ p.z ∧ (R.up = false → p.z ≤ (vminmax R.verts).2.z) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := supDot_axes R
  have ok : ∀ n : Vec3, n.z ≤ 0 → R.planeOK n = true := fun n hn => by
    simp [CRegion.planeOK, hn]
  have b1 := hS ex3 (ok _ (by simp [ex3])) p hp
  have b2 := hS (negV ex3) (ok _ (by simp [ex3, negV])) p hp
  have b3 := hS ey3 (ok _ (by simp [ey3])) p hp
  have b4 := hS (negV ey3) (ok _ (by simp [ey3, negV])) p hp
  have b5 := hS (negV ez3) (ok _ (by simp [ez3, negV])) p hp
  rw [a1] at b1; rw [a4] at b2; rw [a2] at b3; rw [a5] at b4; rw [a6] at b5
  simp only [RV.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z, ex3, ey3, ez3, negV] at b1 b2 b3 b4 b5
  push_cast at b1 b2 b3 b4 b5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, fun hup => ?_⟩
  have b6 := hS ez3 (by simp [CRegion.planeOK, hup]) p hp
  rw [a3] at b6
  simp only [RV.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z, ez3] at b6
  push_cast at b6
  linarith

theorem obs_bounds {o : Obs} {q : RV} (hq : ObsMem o q) :
    (o.bounds.1.x : ℝ) ≤ q.x ∧ q.x ≤ o.bounds.2.x ∧ (o.bounds.1.y : ℝ) ≤ q.y ∧ q.y ≤ o.bounds.2.y ∧
    (o.bounds.1.z : ℝ) ≤ q.z ∧ q.z ≤ o.bounds.2.z := by
  cases o with
  | box name lo hi => exact hq
  | ball name a b r =>
    obtain ⟨p, ⟨t, h0, h1, rfl⟩, hn⟩ := hq
    have hn' : (q.x - (a.x + t * (b.x - a.x))) ^ 2 + (q.y - (a.y + t * (b.y - a.y))) ^ 2 +
        (q.z - (a.z + t * (b.z - a.z))) ^ 2 ≤ (r : ℝ) ^ 2 := by
      simpa [RV.normSq, RV.dot, pow_two] using hn
    have e1 := le_absQ (a := q.x - (a.x + t * (b.x - a.x))) (r := r) (by nlinarith [sq_nonneg (q.y - (a.y + t * (b.y - a.y))), sq_nonneg (q.z - (a.z + t * (b.z - a.z)))])
    have e2 := le_absQ (a := (a.x + t * (b.x - a.x)) - q.x) (r := r) (by nlinarith [sq_nonneg (q.y - (a.y + t * (b.y - a.y))), sq_nonneg (q.z - (a.z + t * (b.z - a.z)))])
    have e3 := le_absQ (a := q.y - (a.y + t * (b.y - a.y))) (r := r) (by nlinarith [sq_nonneg (q.x - (a.x + t * (b.x - a.x))), sq_nonneg (q.z - (a.z + t * (b.z - a.z)))])
    have e4 := le_absQ (a := (a.y + t * (b.y - a.y)) - q.y) (r := r) (by nlinarith [sq_nonneg (q.x - (a.x + t * (b.x - a.x))), sq_nonneg (q.z - (a.z + t * (b.z - a.z)))])
    have e5 := le_absQ (a := q.z - (a.z + t * (b.z - a.z))) (r := r) (by nlinarith [sq_nonneg (q.x - (a.x + t * (b.x - a.x))), sq_nonneg (q.y - (a.y + t * (b.y - a.y)))])
    have e6 := le_absQ (a := (a.z + t * (b.z - a.z)) - q.z) (r := r) (by nlinarith [sq_nonneg (q.x - (a.x + t * (b.x - a.x))), sq_nonneg (q.y - (a.y + t * (b.y - a.y)))])
    have s1 := seg_min (a := (a.x : ℝ)) (b := b.x) h0 h1
    have s2 := seg_max (a := (a.x : ℝ)) (b := b.x) h0 h1
    have s3 := seg_min (a := (a.y : ℝ)) (b := b.y) h0 h1
    have s4 := seg_max (a := (a.y : ℝ)) (b := b.y) h0 h1
    have s5 := seg_min (a := (a.z : ℝ)) (b := b.z) h0 h1
    have s6 := seg_max (a := (a.z : ℝ)) (b := b.z) h0 h1
    simp only [Obs.bounds]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem apart_spec {R : CRegion} {S : Set RV} (hS : Supports R S) {o : Obs}
    (h : apart R.up (vminmax R.verts) o.bounds = true) {q : RV} (hq : ObsMem o q) : q ∉ S := by
  intro hqS
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := region_bounds hS hqS
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := obs_bounds hq
  simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ((((h | h) | h) | h) | ⟨hu, h⟩) | h
  · have : ((vminmax R.verts).2.x : ℝ) < o.bounds.1.x := by exact_mod_cast h
    linarith
  · have : (o.bounds.2.x : ℝ) < (vminmax R.verts).1.x := by exact_mod_cast h
    linarith
  · have : ((vminmax R.verts).2.y : ℝ) < o.bounds.1.y := by exact_mod_cast h
    linarith
  · have : (o.bounds.2.y : ℝ) < (vminmax R.verts).1.y := by exact_mod_cast h
    linarith
  · have : ((vminmax R.verts).2.z : ℝ) < o.bounds.1.z := by exact_mod_cast h
    linarith [r6 hu]
  · have : (o.bounds.2.z : ℝ) < (vminmax R.verts).1.z := by exact_mod_cast h
    linarith

/-- What `regionClear` shows: no point of any obstacle lies in a set the region supports. -/
theorem regionClear_spec {R : CRegion} {obs : List Obs} {S : Set RV} (h : regionClear R obs = true)
    (hS : Supports R S) : ∀ o ∈ obs, ∀ q, ObsMem o q → q ∉ S := by
  intro o ho q hq
  unfold regionClear at h
  dsimp only at h
  by_cases ha : apart R.up (vminmax R.verts) o.bounds = true
  · exact apart_spec hS ha hq
  · have hmem : o ∈ obs.filter (fun o => !apart R.up (vminmax R.verts) o.bounds) :=
      List.mem_filter.mpr ⟨ho, by simpa using ha⟩
    revert h hmem
    generalize obs.filter (fun o => !apart R.up (vminmax R.verts) o.bounds) = near
    intro h hmem
    cases near with
    | nil => exact nomatch hmem
    | cons x xs => exact clearOfP_spec hS (List.all_eq_true.mp h o hmem) hq

/-! ## Obstacles from the design -/

/-- Nothing in the design meets `S`: no frame tube, no drawn part that `keep` keeps, no drawn
point except those on the steering wheel. -/
def Clear (d : Design) (keep : Part → Bool) (S : Set RV) : Prop :=
  (∀ m ∈ d.members, ∀ q, InBall d m q → q ∉ S) ∧
  (∀ p ∈ d.parts, keep p = true → ∀ q, InBoxV p.min p.max q → q ∉ S) ∧
  (∀ n ∈ d.points, n.role ≠ .steeringWheel → n.at_.toR ∉ S)

theorem round16_near (x : ℚ) : |((x : ℚ) : ℝ) - (round16 x : ℚ)| ≤ 1 / 32 := by
  have h1 := Rat.floor_le (16 * x + 1 / 2)
  have h2 := Rat.lt_floor_add_one (16 * x + 1 / 2)
  push_cast at h2
  have e : round16 x = ((16 * x + 1 / 2).floor : ℚ) / 16 := rfl
  have q1 : round16 x - x ≤ 1 / 32 := by rw [e]; linarith
  have q2 : x - round16 x ≤ 1 / 32 := by rw [e]; linarith
  have r1 := (Rat.cast_le (K := ℝ)).mpr q1
  have r2 := (Rat.cast_le (K := ℝ)).mpr q2
  push_cast at r1 r2
  rw [abs_le]
  constructor <;> linarith

theorem mix_sq {α β t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : |α| ≤ 1 / 32) (hb : |β| ≤ 1 / 32) :
    ((1 - t) * α + t * β) ^ 2 ≤ 1 / 1024 := by
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have l : -(1 / 32) ≤ (1 - t) * α + t * β := by nlinarith
  have u : (1 - t) * α + t * β ≤ 1 / 32 := by nlinarith
  nlinarith

theorem normSq_add_le {u e : RV} {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : RV.normSq u ≤ ρ ^ 2) (he : RV.normSq e ≤ 1 / 256) :
    RV.normSq (u + e) ≤ (ρ + 1 / 16) ^ 2 := by
  have hx : RV.normSq (u + e) = RV.normSq u + 2 * RV.dot u e + RV.normSq e := by
    simp only [RV.normSq, RV.dot, RV.add_x, RV.add_y, RV.add_z]; ring
  have hcs := RV.dot_sq_le u e
  have hu0 := RV.normSq_nonneg u
  have he0 := RV.normSq_nonneg e
  have hd : RV.dot u e ≤ ρ / 16 := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith
  rw [hx]; nlinarith

theorem sq_absQ (r : ℝ) : (max r (-r)) ^ 2 = r ^ 2 := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]; ring

/-- The rounded tube contains the exact one. -/
theorem roundBall_mem (name : String) (a b : Vec3) (r : ℚ) {q c : RV} (hc : c ∈ lineSet a.toR b.toR)
    (hn : RV.normSq (q - c) ≤ (r : ℝ) ^ 2) : ObsMem (roundBall name a b r) q := by
  obtain ⟨t, h0, h1, rfl⟩ := hc
  refine ⟨(round16V a).toR + RV.smul t ((round16V b).toR - (round16V a).toR), ⟨t, h0, h1, rfl⟩, ?_⟩
  set ρ : ℝ := max (r : ℝ) (-(r : ℝ))
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg (r : ℝ)) (by simp [ρ, abs_eq_max_neg])
  set u := q - (a.toR + RV.smul t (b.toR - a.toR))
  set e : RV := ⟨(1 - t) * ((a.x : ℝ) - (round16 a.x : ℚ)) + t * ((b.x : ℝ) - (round16 b.x : ℚ)),
    (1 - t) * ((a.y : ℝ) - (round16 a.y : ℚ)) + t * ((b.y : ℝ) - (round16 b.y : ℚ)),
    (1 - t) * ((a.z : ℝ) - (round16 a.z : ℚ)) + t * ((b.z : ℝ) - (round16 b.z : ℚ))⟩
  have heq : q - ((round16V a).toR + RV.smul t ((round16V b).toR - (round16V a).toR)) = u + e := by
    ext <;> simp [u, e, round16V, Vec3.toR] <;> ring
  have he : RV.normSq e ≤ 1 / 256 := by
    have := mix_sq h0 h1 (round16_near a.x) (round16_near b.x)
    have := mix_sq h0 h1 (round16_near a.y) (round16_near b.y)
    have := mix_sq h0 h1 (round16_near a.z) (round16_near b.z)
    simp only [RV.normSq, RV.dot, e]
    nlinarith
  have hu : RV.normSq u ≤ ρ ^ 2 := by rw [sq_absQ]; exact hn
  have hb := normSq_add_le hρ hu he
  rw [heq]
  refine le_trans hb ?_
  have hceil : 16 * max r (-r) ≤ ((16 * max r (-r)).ceil : ℚ) := Rat.le_ceil
  have hr' : ρ + 1 / 16 ≤ ((((16 * max r (-r)).ceil : ℚ) / 16 + 1 / 16 : ℚ) : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr (show (16 * max r (-r) : ℚ) / 16 + 1 / 16 ≤
      ((16 * max r (-r)).ceil : ℚ) / 16 + 1 / 16 by linarith)
    have : ((16 * max r (-r) / 16 + 1 / 16 : ℚ) : ℝ) = ρ + 1 / 16 := by
      simp only [ρ]; push_cast; ring
    linarith
  show (ρ + 1 / 16) ^ 2 ≤ ((((16 * max r (-r)).ceil : ℚ) / 16 + 1 / 16 : ℚ) : ℝ) ^ 2
  exact pow_le_pow_left₀ (by linarith) hr' 2

/-- A tube piece lies in its bounding box (as in `inBall_box`, for one piece). -/
theorem inPieceBox (d : Design) (m : Member) (s : Segment) {p q : RV} (hp : p ∈ pieceSet d s)
    (hn : RV.normSq (q - p) ≤ (m.r : ℝ) ^ 2) :
    InBoxV (pieceBallBox d m.id m.r s).lo (pieceBallBox d m.id m.r s).hi q := by
  have hn' : (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 + (q.z - p.z) ^ 2 ≤ (m.r : ℝ) ^ 2 := by
    simpa [RV.normSq, RV.dot, pow_two] using hn
  have ex : q.x - p.x ≤ max (m.r : ℝ) (-m.r) := le_absQ (by nlinarith [sq_nonneg (q.y - p.y), sq_nonneg (q.z - p.z)])
  have ex' : p.x - q.x ≤ max (m.r : ℝ) (-m.r) := le_absQ (by nlinarith [sq_nonneg (q.y - p.y), sq_nonneg (q.z - p.z)])
  have ey : q.y - p.y ≤ max (m.r : ℝ) (-m.r) := le_absQ (by nlinarith [sq_nonneg (q.x - p.x), sq_nonneg (q.z - p.z)])
  have ey' : p.y - q.y ≤ max (m.r : ℝ) (-m.r) := le_absQ (by nlinarith [sq_nonneg (q.x - p.x), sq_nonneg (q.z - p.z)])
  have ez : q.z - p.z ≤ max (m.r : ℝ) (-m.r) := le_absQ (by nlinarith [sq_nonneg (q.x - p.x), sq_nonneg (q.y - p.y)])
  have ez' : p.z - q.z ≤ max (m.r : ℝ) (-m.r) := le_absQ (by nlinarith [sq_nonneg (q.x - p.x), sq_nonneg (q.y - p.y)])
  have f1 := piece_le d .fwd s hp
  have f2 := piece_le d .back s hp
  have f3 := piece_le d yPos s hp
  have f4 := piece_le d yNeg s hp
  have f5 := piece_le d .up s hp
  have f6 := piece_le d .down s hp
  simp only [Dir.dotR, Dir.fwd, Dir.back, Dir.up, Dir.down, yPos, yNeg, ite_true, ite_false,
    Bool.false_eq_true] at f1 f2 f3 f4 f5 f6
  simp only [InBoxV, pieceBallBox, absQ, Dir.fwd, Dir.back, Dir.up, Dir.down, yPos, yNeg]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem inBox_round {lo hi : Vec3} {q : RV} (h : InBoxV lo hi q) : InBoxV (floorV lo) (ceilV hi) q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a1 := (Rat.cast_le (K := ℝ)).mpr (Rat.floor_le lo.x)
  have a2 := (Rat.cast_le (K := ℝ)).mpr (Rat.floor_le lo.y)
  have a3 := (Rat.cast_le (K := ℝ)).mpr (Rat.floor_le lo.z)
  have b1 := (Rat.cast_le (K := ℝ)).mpr (Rat.le_ceil (x := hi.x))
  have b2 := (Rat.cast_le (K := ℝ)).mpr (Rat.le_ceil (x := hi.y))
  have b3 := (Rat.cast_le (K := ℝ)).mpr (Rat.le_ceil (x := hi.z))
  simp only [InBoxV, floorV, ceilV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem segObs_spec (d : Design) (m : Member) (s : Segment) {p q : RV} (hp : p ∈ pieceSet d s)
    (hn : RV.normSq (q - p) ≤ (m.r : ℝ) ^ 2) : ObsMem (segObs d m s) q := by
  cases s with
  | line i j => exact roundBall_mem m.id _ _ m.r hp hn
  | arc i v j => exact inBox_round (inPieceBox d m _ hp hn)

/-- `Clear` from the obstacle list: every obstacle point lies outside `S`. -/
theorem clear_of_obs {d : Design} {keep : Part → Bool} {S : Set RV}
    (H : ∀ o ∈ memberObs d ++ partObs keep d, ∀ q, ObsMem o q → q ∉ S) : Clear d keep S := by
  refine ⟨fun m hm q hq => ?_, fun p hp hk q hq => ?_, fun n hn hr => ?_⟩
  · obtain ⟨s, hs, c, hc, hcn⟩ := hq
    refine H (segObs d m s) ?_ q (segObs_spec d m s hc hcn)
    simp only [memberObs, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨m, hm, s, hs, rfl⟩
  · refine H (.box p.name (floorV p.min) (ceilV p.max)) ?_ q (inBox_round hq)
    simp only [partObs, List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inr (Or.inl ⟨p, ⟨hp, hk⟩, rfl⟩)
  · refine H (.box n.name (floorV n.at_) (ceilV n.at_)) ?_ _ (inBox_round (by simp [InBoxV]))
    simp only [partObs, List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inr (Or.inr ⟨n, ⟨hn, by simpa using hr⟩, rfl⟩)

theorem clear_of {d : Design} {keep : Part → Bool} {R : CRegion} {S : Set RV}
    (h : regionClear R (memberObs d ++ partObs keep d) = true) (hS : Supports R S) : Clear d keep S :=
  clear_of_obs (regionClear_spec h hS)

/-! ## Region shapes -/

/-- The hull of the region's vertices, raised by any height (all heights when the region
sweeps upward, none otherwise). -/
def RaisedHull (vs : List RV) : Set RV := {p | ∃ y ∈ Hull vs, ∃ h : ℝ, 0 ≤ h ∧ p = y + ⟨0, 0, h⟩}

theorem hull_supDot (R : CRegion) (n : Vec3) {y : RV} (hy : y ∈ Hull (R.verts.map Vec3.toR)) :
    RV.dot n.toR y ≤ (R.supDot n : ℝ) := by
  refine hull_le (fun v hv => ?_) y hy
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  rw [← Vec3.cast_dot]; exact_mod_cast dot_le_supDot R n hw

theorem supports_raised (R : CRegion) (hup : R.up = true) : Supports R (RaisedHull (R.verts.map Vec3.toR)) := by
  intro n hok p ⟨y, hy, h, h0, hp⟩
  have hz : (n.z : ℝ) ≤ 0 := by
    simp only [CRegion.planeOK, hup, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
    exact_mod_cast hok
  have := hull_supDot R n hy
  have e : RV.dot n.toR p = RV.dot n.toR y + h * n.z := by
    subst hp; simp only [RV.dot, RV.add_x, RV.add_y, RV.add_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]; ring
  rw [e]; nlinarith

theorem Clear.mono {d : Design} {keep : Part → Bool} {S T : Set RV} (hST : S ⊆ T) (h : Clear d keep T) :
    Clear d keep S :=
  ⟨fun m hm q hq hs => h.1 m hm q hq (hST hs), fun p hp hk q hq hs => h.2.1 p hp hk q hq (hST hs),
   fun n hn hr hs => h.2.2 n hn hr (hST hs)⟩

/-! ## T.1.1 -/

/-- The T.1.1 template outline relative to the centre of its front edge (x forward, y left). -/
def t11Off : List RV :=
  [⟨0, 200, 0⟩, ⟨-500, 275, 0⟩, ⟨-600, 175, 0⟩, ⟨-600, -175, 0⟩, ⟨-500, -275, 0⟩, ⟨0, -200, 0⟩]

/-- The T.1.1 template held horizontally, front edge centre at (x0, 0, z). -/
def t11PolyR (x0 z : ℝ) : List RV := t11Off.map (· + ⟨x0, 0, z⟩)

theorem t11Poly_toR (x0 z : ℚ) : (t11Poly x0 z).map Vec3.toR = t11PolyR x0 z := by
  simp only [t11Poly, t11PolyR, t11Off, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [Vec3.toR] <;> ring

theorem t11PolyR_up (x0 z h : ℝ) : t11PolyR x0 (z + h) = (t11PolyR x0 z).map (· + ⟨0, 0, h⟩) := by
  unfold t11PolyR
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  ext <;> simp
  ring

/-- Some fore-aft position x0 and depth zf (at least 25 below the lowest point of the upper
side impact tubes' top, at most 320 above the chassis's lowest point) such that the
template at every height from zf up meets no frame tube, no drawn part except the seat and
steering column, and no drawn point except on the steering wheel. -/
def T_1_1.Spec (d : Design) : Prop :=
  ∃ x0 zf : ℚ, (zf : ℝ) ≤ topEdgeMinR d (d.withRole .sideImpactUpper) - 25 ∧
    (zf : ℝ) ≤ bottomR d (structural d) + 320 ∧
    ∀ h : ℝ, 0 ≤ h → Clear d t11Keep (Hull (t11PolyR x0 (zf + h)))

theorem t11Setup_spec {d : Design} {zf lo hi : ℚ} (h : t11Setup d = some (zf, lo, hi)) :
    (zf : ℝ) ≤ topEdgeMinR d (d.withRole .sideImpactUpper) - 25 ∧ (zf : ℝ) ≤ bottomR d (structural d) + 320 := by
  unfold t11Setup at h
  dsimp only at h
  by_cases hc : ((d.withRole .sideImpactUpper).isEmpty || (structural d).isEmpty) = true
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h
  · simp only [hc] at h
    cases hs : sis? d with
    | none => rw [hs] at h; cases h
    | some sv =>
      rw [hs] at h
      obtain ⟨rfl, -, -⟩ := h
      have hf := Rat.floor_le (min ((topEdgeMinI d (d.withRole .sideImpactUpper)).lo - 25)
        ((bottomI d (structural d)).lo + 320))
      have m1 := min_le_left ((topEdgeMinI d (d.withRole .sideImpactUpper)).lo - 25)
        ((bottomI d (structural d)).lo + 320)
      have m2 := min_le_right ((topEdgeMinI d (d.withRole .sideImpactUpper)).lo - 25)
        ((bottomI d (structural d)).lo + 320)
      have t1 := (holds_topEdgeMinI d (d.withRole .sideImpactUpper)).1
      have t2 := (holds_bottomI d (structural d)).1
      have c1 := (Rat.cast_le (K := ℝ)).mpr (le_trans hf m1)
      have c2 := (Rat.cast_le (K := ℝ)).mpr (le_trans hf m2)
      push_cast at c1 c2 ⊢
      exact ⟨by linarith, by linarith⟩

theorem t11Find_spec {d : Design} {x0 : ℚ} (h : t11Find d = some x0) :
    ∃ zf lo hi, t11Setup d = some (zf, lo, hi) ∧ regionClear (t11Region x0 zf) (t11Obs d) = true := by
  unfold t11Find at h
  split at h
  · rename_i zf lo hi hs
    split at h
    · split at h
      · rename_i hc; cases h; exact ⟨zf, lo, hi, hs, hc⟩
      · cases h
    · cases h
  · cases h

theorem T_1_1.decides (d : Design) : Decides (T_1_1.decide d) (T_1_1.Spec d) := by
  show Decides (if (t11Find d).isSome then .yes else .unknown) _
  split
  · rename_i hs
    obtain ⟨x0, hx⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨zf, lo, hi, hsetup, hc⟩ := t11Find_spec hx
    obtain ⟨b1, b2⟩ := t11Setup_spec hsetup
    have hS := supports_raised (t11Region x0 zf) rfl
    have hcl := clear_of hc hS
    refine ⟨fun _ => ⟨x0, zf, b1, b2, fun h h0 => hcl.mono ?_⟩, fun e => nomatch e⟩
    intro p hp
    rw [t11PolyR_up] at hp
    obtain ⟨y, hy, rfl⟩ := hull_untranslate _ hp
    refine ⟨y, ?_, h, h0, rfl⟩
    show y ∈ Hull ((t11Poly x0 zf).map Vec3.toR)
    rw [t11Poly_toR]; exact hy
  · exact Decides.unknown _

/-! ## T.1.2 -/

/-- One half (`s` = 1 left, −1 right) of the 7 mm thick T.1.2 template outside the free
50 mm centre band, relative to (front face x, 0, centre z). -/
def t12Off (s : ℚ) : List RV :=
  [⟨-7, s * 25, 175⟩, ⟨-7, s * 125, 175⟩, ⟨-7, s * 175, 125⟩, ⟨-7, s * 175, -125⟩, ⟨-7, s * 125, -175⟩,
   ⟨-7, s * 25, -175⟩, ⟨0, s * 25, 175⟩, ⟨0, s * 125, 175⟩, ⟨0, s * 175, 125⟩, ⟨0, s * 175, -125⟩,
   ⟨0, s * 125, -175⟩, ⟨0, s * 25, -175⟩]

/-- That half held vertically with its front face at x and its centre at height z. -/
def t12SlabR (s : ℚ) (x z : ℝ) : List RV := (t12Off s).map (· + ⟨x, 0, z⟩)

theorem t12Slab_toR (s : ℚ) (p : ℚ × ℚ) : (t12Slab s p).map Vec3.toR = t12SlabR s p.1 p.2 := by
  simp only [t12Slab, t12Half, t12SlabR, t12Off, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [Vec3.toR] <;> ring

theorem t12SlabR_shift (s : ℚ) (x z a b : ℝ) :
    t12SlabR s (x + a) (z + b) = (t12SlabR s x z).map (· + ⟨a, 0, b⟩) := by
  unfold t12SlabR
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  ext <;> simp <;> ring

/-- Both halves, at every position on the straight move from p to q, are clear. -/
def T12Step (d : Design) (p q : ℚ × ℚ) : Prop :=
  ∀ s ∈ ([1, -1] : List ℚ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    Clear d (fun _ => true) (Hull (t12SlabR s (p.1 + t * (q.1 - p.1)) (p.2 + t * (q.2 - p.2))))

def T12Steps (d : Design) : List (ℚ × ℚ) → Prop
  | p :: q :: rest => T12Step d p q ∧ T12Steps d (q :: rest)
  | _ => True

/-- A path of positions (front face x, centre z): the first at or behind the steering wheel
centre and every drawn steering column; both halves clear there at every height above (so
the template can be lowered in); every straight move between consecutive positions clear;
the last at or ahead of 100 behind the pedal box's rear face. Nothing may block except the
steering wheel's points. -/
def T_1_2.Spec (d : Design) : Prop :=
  match d.steeringWheel, d.part? .pedalBox with
  | some sw, some pb => ∃ (p0 : ℚ × ℚ) (rest : List (ℚ × ℚ)),
      p0.1 ≤ sw.center.x ∧ (∀ c ∈ partsWith d .steeringColumn, p0.1 ≤ c.min.x) ∧
      pb.min.x - 100 ≤ ((p0 :: rest).getLast (List.cons_ne_nil _ _)).1 ∧
      (∀ s ∈ ([1, -1] : List ℚ), ∀ h : ℝ, 0 ≤ h →
        Clear d (fun _ => true) (Hull (t12SlabR s p0.1 (p0.2 + h)))) ∧
      T12Steps d (p0 :: rest)
  | _, _ => False

/-- The hull of the half at p moved part way to q. -/
def MoveSet (s : ℚ) (p q : ℚ × ℚ) : Set RV :=
  {w | ∃ y ∈ Hull (t12SlabR s p.1 p.2), ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    w = y + ⟨t * (q.1 - p.1), 0, t * (q.2 - p.2)⟩}

theorem supports_move (s : ℚ) (p q : ℚ × ℚ) : Supports (t12Move s p q) (MoveSet s p q) := by
  intro n _ w ⟨y, hy, t, h0, h1, hw⟩
  set D : RV := ⟨(q.1 : ℝ) - p.1, 0, (q.2 : ℝ) - p.2⟩
  have hverts : ∀ v ∈ (t12Slab s p).map Vec3.toR ++ (t12Slab s q).map Vec3.toR,
      RV.dot n.toR v ≤ ((t12Move s p q).supDot n : ℝ) := by
    intro v hv
    have hv' : v ∈ (t12Move s p q).verts.map Vec3.toR := by simpa [t12Move] using hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    rw [← Vec3.cast_dot]; exact_mod_cast dot_le_supDot _ n hu
  have b1 : RV.dot n.toR y ≤ ((t12Move s p q).supDot n : ℝ) := by
    rw [← t12Slab_toR] at hy
    exact hull_le (fun v hv => hverts v (List.mem_append_left _ hv)) y hy
  have hq : t12SlabR s q.1 q.2 = (t12SlabR s p.1 p.2).map (· + D) := by
    rw [← t12SlabR_shift]; congr 1 <;> ring
  have b2 : RV.dot n.toR (y + D) ≤ ((t12Move s p q).supDot n : ℝ) := by
    have hyD := hull_translate D hy
    rw [← hq, ← t12Slab_toR] at hyD
    exact hull_le (fun v hv => hverts v (List.mem_append_right _ hv)) _ hyD
  have e1 : RV.dot n.toR (y + D) = RV.dot n.toR y + RV.dot n.toR D := by
    simp only [RV.dot, RV.add_x, RV.add_y, RV.add_z]; ring
  have e2 : RV.dot n.toR w = RV.dot n.toR y + t * RV.dot n.toR D := by
    subst hw; simp only [RV.dot, RV.add_x, RV.add_y, RV.add_z, D]; ring
  rw [e2]
  nlinarith

theorem t12Step_of {d : Design} {p q : ℚ × ℚ}
    (h : bothClear (t12Obs d) (fun s => t12Move s p q) = true) : T12Step d p q := by
  simp only [bothClear, Bool.and_eq_true] at h
  intro s hs t h0 h1
  have hc : regionClear (t12Move s p q) (t12Obs d) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  refine (clear_of hc (supports_move s p q)).mono ?_
  intro w hw
  have e : t12SlabR s (p.1 + t * (q.1 - p.1)) (p.2 + t * (q.2 - p.2)) =
      (t12SlabR s p.1 p.2).map (· + ⟨t * (q.1 - p.1), 0, t * (q.2 - p.2)⟩) := t12SlabR_shift _ _ _ _ _
  rw [e] at hw
  obtain ⟨y, hy, rfl⟩ := hull_untranslate _ hw
  exact ⟨y, hy, t, h0, h1, rfl⟩

theorem movesClear_spec (d : Design) : ∀ path : List (ℚ × ℚ),
    movesClear (t12Obs d) path = true → T12Steps d path
  | p :: q :: rest, h => by
    simp only [movesClear, Bool.and_eq_true] at h
    exact ⟨t12Step_of h.1, movesClear_spec d (q :: rest) h.2⟩
  | [_], _ => trivial
  | [], _ => trivial

theorem t12Insert_clear {d : Design} {p0 : ℚ × ℚ}
    (h : bothClear (t12Obs d) (fun s => t12Insert s p0) = true) :
    ∀ s ∈ ([1, -1] : List ℚ), ∀ h : ℝ, 0 ≤ h → Clear d (fun _ => true) (Hull (t12SlabR s p0.1 (p0.2 + h))) := by
  simp only [bothClear, Bool.and_eq_true] at h
  intro s hs hh h0
  have hc : regionClear (t12Insert s p0) (t12Obs d) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  refine (clear_of hc (supports_raised (t12Insert s p0) rfl)).mono ?_
  intro w hw
  have e : t12SlabR s p0.1 (p0.2 + hh) = (t12SlabR s p0.1 p0.2).map (· + ⟨0, 0, hh⟩) := by
    rw [← t12SlabR_shift]; congr 1; ring
  rw [e] at hw
  obtain ⟨y, hy, rfl⟩ := hull_untranslate _ hw
  refine ⟨y, ?_, hh, h0, rfl⟩
  show y ∈ Hull ((t12Slab s p0).map Vec3.toR)
  rw [t12Slab_toR]; exact hy

theorem t12Find_spec {d : Design} {path : List (ℚ × ℚ)} (h : t12Find d = some path) :
    ∃ xs xe zb, t12Setup d = some (xs, xe, zb) ∧ t12PathOK (t12Obs d) xs xe path = true := by
  unfold t12Find at h
  split at h
  · rename_i xs xe zb hs
    split at h
    · split at h
      · rename_i hc; cases h; exact ⟨xs, xe, zb, hs, hc⟩
      · cases h
    · cases h
  · cases h

theorem t12Setup_spec {d : Design} {xs xe zb : ℚ} (h : t12Setup d = some (xs, xe, zb)) :
    ∃ sw pb, d.steeringWheel = some sw ∧ d.part? .pedalBox = some pb ∧
      xs = listMin sw.center.x ((partsWith d .steeringColumn).map (·.min.x)) ∧ xe = pb.min.x - 100 := by
  unfold t12Setup at h
  split at h
  · rename_i sw pb hsw hpb
    dsimp only at h
    split at h
    · cases h; exact ⟨sw, pb, hsw, hpb, rfl, rfl⟩
    · cases h
  · cases h

theorem T_1_2.decides (d : Design) : Decides (T_1_2.decide d) (T_1_2.Spec d) := by
  show Decides (if (t12Find d).isSome then .yes else .unknown) _
  split
  · rename_i hs
    obtain ⟨path, hp⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨xs, xe, zb, hsetup, hok⟩ := t12Find_spec hp
    obtain ⟨sw, pb, hsw, hpb, rfl, rfl⟩ := t12Setup_spec hsetup
    refine ⟨fun _ => ?_, fun e => nomatch e⟩
    unfold T_1_2.Spec
    rw [hsw, hpb]
    dsimp only
    cases path with
    | nil => simp [t12PathOK] at hok
    | cons p0 rest =>
      simp only [t12PathOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hx, hins⟩, hmv⟩, hend⟩ := hok
      obtain ⟨m1, m2⟩ := listMin_le sw.center.x ((partsWith d .steeringColumn).map (·.min.x))
      refine ⟨p0, rest, le_trans hx m1, fun c hc => le_trans hx (m2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)),
        hend, t12Insert_clear hins, movesClear_spec d _ hmv⟩
  · exact Decides.unknown _

end Chassis
