import ChassisProofs.Rules.Geometry

/-!
# Batch E: the driver template (F.5.6.4.a–c, F.5.6.5), statements over ℝ and proofs

Everything is in side view, (x, z). The template's helmet is the side-view
disk of radius 150 mm about the head circle's centre.
-/

namespace Chassis

open _root_.Chassis.Interval

/-! ## Side-view statements -/

/-- Every centreline point of every member with role `r` has x = x0, so those
members lie in the front-view plane x = x0 and are vertical in side view; and
some member with role `r` has a piece. -/
def InFrontPlaneAt (d : Design) (r : Role) (x0 : ℝ) : Prop :=
  (∃ m ∈ d.withRole r, m.segments ≠ []) ∧
    ∀ m ∈ d.withRole r, ∀ s ∈ m.segments, ∀ p ∈ pieceSet d s, p.x = x0

/-- Slope of the side-view line through (ax, az) and (bx, bz). -/
noncomputable def slopeR (ax az bx bz : ℝ) : ℝ := (bz - az) / (bx - ax)

/-- Every point of the side-view disk of radius `ρ` about (kx, kz) lies below the
line through (ax, az) and (bx, bz), at least `g` from it measured perpendicular
to the line. (A vertical gap of `g·√(1 + slope²)` is a perpendicular gap of `g`.) -/
def BelowLine (ax az bx bz kx kz ρ g : ℝ) : Prop :=
  ax ≠ bx ∧ ∀ px pz : ℝ, (px - kx) ^ 2 + (pz - kz) ^ 2 ≤ ρ ^ 2 →
    g * Real.sqrt (1 + slopeR ax az bx bz ^ 2) ≤ az + slopeR ax az bx bz * (px - ax) - pz

/-- The disk is below the line by `g` exactly when its centre is below by `ρ + g`. -/
theorem belowLine_iff_centre {ax az bx bz kx kz ρ g : ℝ} (hρ : 0 ≤ ρ) (hab : ax ≠ bx) :
    BelowLine ax az bx bz kx kz ρ g ↔
      (ρ + g) * Real.sqrt (1 + slopeR ax az bx bz ^ 2) ≤ az + slopeR ax az bx bz * (kx - ax) - kz := by
  set m := slopeR ax az bx bz
  set s := Real.sqrt (1 + m ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨_, h⟩
    -- the point of the disk nearest the line
    have hin : (kx - ρ * m / s - kx) ^ 2 + (kz + ρ / s - kz) ^ 2 ≤ ρ ^ 2 := by
      have : (kx - ρ * m / s - kx) ^ 2 + (kz + ρ / s - kz) ^ 2 = ρ ^ 2 * (1 + m ^ 2) / s ^ 2 := by
        field_simp; ring
      rw [this, hss, mul_div_assoc, div_self (by positivity), mul_one]
    have hp := h _ _ hin
    have key : m * (ρ * m / s) + ρ / s = ρ * s := by
      rw [show m * (ρ * m / s) + ρ / s = ρ * (1 + m ^ 2) / s by ring, ← hss]; field_simp
    have e : az + m * (kx - ρ * m / s - ax) - (kz + ρ / s) = az + m * (kx - ax) - kz - ρ * s := by
      linear_combination (-1 : ℝ) * key
    rw [e] at hp
    linarith
  · intro h
    refine ⟨hab, fun px pz hp => ?_⟩
    -- Cauchy–Schwarz: m(px − kx) − (pz − kz) ≥ −s·ρ
    have hsq : (m * (px - kx) - (pz - kz)) ^ 2 ≤ (s * ρ) ^ 2 := by
      have h1 : (m * (px - kx) - (pz - kz)) ^ 2 ≤ (1 + m ^ 2) * ((px - kx) ^ 2 + (pz - kz) ^ 2) := by
        nlinarith [sq_nonneg ((px - kx) + m * (pz - kz))]
      have h2 : (1 + m ^ 2) * ((px - kx) ^ 2 + (pz - kz) ^ 2) ≤ (1 + m ^ 2) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      calc _ ≤ (1 + m ^ 2) * ρ ^ 2 := le_trans h1 h2
        _ = (s * ρ) ^ 2 := by rw [mul_pow, hss]
    have habs := abs_le_of_sq_le_sq' hsq (by positivity)
    nlinarith [habs.1]

/-- The sign of `bx − ax` (as the checker computes it). -/
def sgnQ (ax bx : ℚ) : ℚ := if ax < bx then 1 else -1

/-- The centre condition, multiplied out by `|bx − ax|`: no division, no slope. -/
theorem centre_iff_N {ax bx : ℚ} {az bz kx kz R : ℝ} (hab : ax ≠ bx) :
    R * Real.sqrt (1 + slopeR ax az bx bz ^ 2) ≤ az + slopeR ax az bx bz * (kx - ax) - kz ↔
      R * Real.sqrt (|(bx : ℝ) - ax| ^ 2 + (bz - az) ^ 2) ≤
        (az - kz) * |(bx : ℝ) - ax| + (sgnQ ax bx : ℝ) * (bz - az) * (kx - ax) := by
  have hne : (bx : ℝ) - ax ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  have hw : 0 < |(bx : ℝ) - ax| := abs_pos.mpr hne
  have hsg : (sgnQ ax bx : ℝ) * ((bx : ℝ) - ax) = |(bx : ℝ) - ax| := by
    unfold sgnQ
    split
    · rename_i h
      have h' : (ax : ℝ) < bx := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; push_cast; ring
    · rename_i h
      have h' : (bx : ℝ) ≤ ax := by exact_mod_cast (not_lt.mp h)
      rw [abs_of_neg (lt_of_le_of_ne (by linarith) hne)]; push_cast; ring
  set w := |(bx : ℝ) - ax|
  set m := slopeR ax az bx bz
  have hwm : w * m = (sgnQ ax bx : ℝ) * (bz - az) := by
    unfold m slopeR; rw [← hsg]; field_simp
  have hroot : w * Real.sqrt (1 + m ^ 2) = Real.sqrt (w ^ 2 + (bz - az) ^ 2) := by
    have h2 : w ^ 2 + (bz - az) ^ 2 = w ^ 2 * (1 + m ^ 2) := by
      have : (bz - az) ^ 2 = (w * m) ^ 2 := by
        rw [hwm, mul_pow]
        have : (sgnQ ax bx : ℝ) ^ 2 = 1 := by unfold sgnQ; split <;> norm_num
        rw [this, one_mul]
      rw [this]; ring
    rw [h2, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hw.le
    calc R * Real.sqrt (w ^ 2 + (bz - az) ^ 2) = w * (R * Real.sqrt (1 + m ^ 2)) := by rw [← hroot]; ring
      _ ≤ w * (az + m * (kx - ax) - kz) := this
      _ = (az - kz) * w + (sgnQ ax bx : ℝ) * (bz - az) * (kx - ax) := by rw [← hwm]; ring
  · intro h
    have : w * (R * Real.sqrt (1 + m ^ 2)) ≤ w * (az + m * (kx - ax) - kz) := by
      calc w * (R * Real.sqrt (1 + m ^ 2)) = R * Real.sqrt (w ^ 2 + (bz - az) ^ 2) := by rw [← hroot]; ring
        _ ≤ _ := h
        _ = w * (az + m * (kx - ax) - kz) := by linear_combination (-(kx - ax)) * hwm
    exact le_of_mul_le_mul_left this hw

/-! ## The checker's intervals -/

theorem holds_sqI {D : Interval} {x : ℝ} (h : Holds D x) : Holds (sqI D) (x ^ 2) := by
  unfold sqI Holds at *
  obtain ⟨h1, h2⟩ := h
  split
  · rename_i hlo
    have : (0 : ℝ) ≤ D.lo := by exact_mod_cast hlo
    push_cast; constructor <;> nlinarith
  · split
    · rename_i _ hhi
      have : (D.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      push_cast; constructor <;> nlinarith
    · rename_i hlo hhi
      have hl : (D.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp hlo)
      have hh : (0 : ℝ) < D.hi := by exact_mod_cast (not_le.mp hhi)
      push_cast
      refine ⟨sq_nonneg x, ?_⟩
      rcases le_total x 0 with hx | hx
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)

/-- The real `N` of `belowN`. -/
noncomputable def belowNR (ax bx : ℚ) (az bz kx kz : ℝ) : ℝ :=
  (az - kz) * |(bx : ℝ) - ax| + (sgnQ ax bx : ℝ) * (bz - az) * (kx - ax)

theorem holds_belowN {ax bx kx kz : ℚ} {aZ bZ : Interval} {az bz : ℝ} (ha : Holds aZ az) (hb : Holds bZ bz) :
    Holds (belowN ax aZ bx bZ kx kz) (belowNR ax bx az bz kx kz) := by
  have h := holds_add (holds_add (holds_scale (rabs (bx - ax) - sgnQ ax bx * (kx - ax)) ha)
    (holds_scale (sgnQ ax bx * (kx - ax)) hb)) (holds_exact (-(kz * rabs (bx - ax))))
  unfold belowN
  have hs : (if ax < bx then (1 : ℚ) else -1) = sgnQ ax bx := rfl
  simp only [hs]
  convert h using 1
  unfold belowNR
  push_cast [rabs_cast]
  ring

theorem holds_belowQ {ax bx : ℚ} {aZ bZ : Interval} {az bz : ℝ} (ha : Holds aZ az) (hb : Holds bZ bz) :
    Holds (belowQ ax aZ bx bZ) (|(bx : ℝ) - ax| ^ 2 + (bz - az) ^ 2) := by
  have h := holds_add (holds_sqI (holds_sub hb ha)) (holds_exact (rabs (bx - ax) * rabs (bx - ax)))
  unfold belowQ
  convert h using 1
  push_cast [rabs_cast]
  ring

theorem decides_belowLineTri {ax bx kx kz ρ g : ℚ} {aZ bZ : Interval} {az bz : ℝ}
    (ha : Holds aZ az) (hb : Holds bZ bz) (hρ : 0 ≤ ρ) (hR : 0 ≤ ρ + g) :
    Decides (belowLineTri ax aZ bx bZ kx kz ρ g) (BelowLine ax az bx bz kx kz ρ g) := by
  unfold belowLineTri
  split
  · exact Decides.unknown _
  · rename_i hab
    have habR : (ax : ℝ) ≠ bx := by exact_mod_cast hab
    have hρR : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
    have hRR : (0 : ℝ) ≤ (ρ : ℝ) + g := by exact_mod_cast hR
    have key : BelowLine ax az bx bz kx kz ρ g ↔
        ((ρ : ℝ) + g) * Real.sqrt (|(bx : ℝ) - ax| ^ 2 + (bz - az) ^ 2) ≤ belowNR ax bx az bz kx kz :=
      (belowLine_iff_centre hρR habR).trans (centre_iff_N hab)
    have hN := holds_belowN (kx := kx) (kz := kz) (ax := ax) (bx := bx) ha hb
    have hQ := holds_belowQ (ax := ax) (bx := bx) ha hb
    set N := belowNR ax bx az bz kx kz
    set Q := |(bx : ℝ) - ax| ^ 2 + (bz - az) ^ 2
    have hQ0 : 0 ≤ Q := by positivity
    have hsqrt : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ0
    have hsq0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
    apply Decides.congr _ key.symm
    dsimp only
    split
    · rename_i hy
      obtain ⟨hlo, hsq⟩ := hy
      have hlo' : (0 : ℝ) ≤ (belowN ax aZ bx bZ kx kz).lo := by exact_mod_cast hlo
      have hsq' : ((ρ : ℝ) + g) * ((ρ : ℝ) + g) * (belowQ ax aZ bx bZ).hi ≤
          (belowN ax aZ bx bZ kx kz).lo * (belowN ax aZ bx bZ kx kz).lo := by exact_mod_cast hsq
      refine ⟨fun _ => ?_, (fun h => nomatch h)⟩
      -- (R√Q)² = R²Q ≤ R²·Q.hi ≤ N.lo² ≤ N², with both sides non-negative
      have h1 : (((ρ : ℝ) + g) * Real.sqrt Q) ^ 2 ≤ N ^ 2 := by
        rw [mul_pow, hsqrt]
        nlinarith [hQ.2, hN.1, mul_nonneg hRR hRR]
      exact (abs_le_of_sq_le_sq' h1 (by linarith [hN.1])).2
    · split
      · rename_i _ hn
        refine ⟨(fun h => nomatch h), fun _ hle => ?_⟩
        rcases hn with hneg | ⟨hpos, hlt⟩
        · have : ((belowN ax aZ bx bZ kx kz).hi : ℝ) < 0 := by exact_mod_cast hneg
          nlinarith [hN.2, mul_nonneg hRR hsq0]
        · have hpos' : (0 : ℝ) ≤ (belowN ax aZ bx bZ kx kz).hi := by exact_mod_cast hpos
          have hlt' : ((belowN ax aZ bx bZ kx kz).hi : ℝ) * (belowN ax aZ bx bZ kx kz).hi <
              ((ρ : ℝ) + g) * ((ρ : ℝ) + g) * (belowQ ax aZ bx bZ).lo := by exact_mod_cast hlt
          have h0 : 0 ≤ ((ρ : ℝ) + g) * Real.sqrt Q := mul_nonneg hRR hsq0
          have h1 : (((ρ : ℝ) + g) * Real.sqrt Q) ^ 2 ≤ ((belowN ax aZ bx bZ kx kz).hi : ℝ) ^ 2 :=
            pow_le_pow_left₀ h0 (le_trans hle hN.2) 2
          rw [mul_pow, hsqrt] at h1
          nlinarith [hQ.1, mul_nonneg hRR hRR]
      · exact Decides.unknown _

/-! ## Hoops in a front-view plane -/

theorem arc_via_x {a v b : Vec3} (hy : (arcAxis a v b).y = 0) (hz : (arcAxis a v b).z = 0)
    (hx : (arcAxis a v b).x ≠ 0) (hb : b.x = a.x) : v.x = a.x := by
  simp only [arcAxis, Vec3.cross, Vec3.sub_x', Vec3.sub_y', Vec3.sub_z', hb, sub_self, mul_zero,
    sub_zero, zero_sub] at hy hz hx
  by_contra hv
  have hv' : v.x - a.x ≠ 0 := sub_ne_zero.mpr hv
  have e1 : b.z - a.z = 0 := by
    have : (v.x - a.x) * (b.z - a.z) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hv'
  have e2 : b.y - a.y = 0 := by
    have : (v.x - a.x) * (b.y - a.y) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hv'
  apply hx; rw [e1, e2]; ring

theorem circumcentre_x {a v b : Vec3} (hv : v.x = a.x) (hb : b.x = a.x) : (circumcentre a v b).x = a.x := by
  simp only [circumcentre, Vec3.cross, Vec3.smul, Vec3.add_x', Vec3.sub_x', Vec3.sub_y', Vec3.sub_z',
    Vec3.add_y', Vec3.add_z']
  rw [hv, hb]; ring

theorem frontX_points {d : Design} {s : Segment} {x : ℚ} (h : s.frontX? d = some x) :
    ∀ p ∈ pieceSet d s, p.x = (x : ℝ) := by
  cases s with
  | line i j =>
    simp only [Segment.frontX?] at h
    split at h
    · rename_i hab
      cases h
      rintro p ⟨t, -, -, rfl⟩
      simp only [RV.add_x, RV.sub_x, RV.smul, Vec3.toR_x]
      rw [show ((Segment.b d (.line i j)).x : ℝ) = (Segment.a d (.line i j)).x by exact_mod_cast hab.symm]
      ring
    · cases h
  | arc i v j =>
    simp only [Segment.frontX?] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨hfp, hnx, hbx⟩ := hc
      simp only [Segment.inFrontPlane, Bool.and_eq_true, beq_iff_eq] at hfp
      have hy : (arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).y = 0 := hfp.1
      have hz : (arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).z = 0 := hfp.2
      have hnx' : (arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).x ≠ 0 := hnx
      have hvx := arc_via_x hy hz hnx' hbx
      rintro p (rfl | rfl | ⟨-, hplane, -⟩)
      · rfl
      · simp only [Vec3.toR_x]; exact_mod_cast hbx
      · have hc := circumcentre_x hvx hbx
        have hn : (arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).toR =
            ⟨(arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).x, 0, 0⟩ := by
          ext
          · rfl
          · simp only [Vec3.toR_y, hy, Rat.cast_zero]
          · simp only [Vec3.toR_z, hz, Rat.cast_zero]
        change RV.dot (p - (circumcentre (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).toR)
          (arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).toR = 0 at hplane
        rw [hn] at hplane
        simp only [RV.dot, RV.sub_x, Vec3.toR_x, mul_zero, add_zero] at hplane
        have hnR : ((arcAxis (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).x : ℝ) ≠ 0 := by
          exact_mod_cast hnx'
        have h1 := (mul_eq_zero.mp hplane).resolve_right hnR
        have hcR : ((circumcentre (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).x : ℝ) =
            (Segment.a d (.arc i v j)).x := by exact_mod_cast hc
        linarith
    · cases h

theorem roleFrontX_spec {d : Design} {r : Role} {x : ℚ} (h : roleFrontX? d r = some x) :
    InFrontPlaneAt d r x := by
  unfold roleFrontX? at h
  generalize hxs : (d.withRole r).flatMap (fun m => m.segments.map (·.frontX? d)) = xs at h
  have hmem : ∀ m ∈ d.withRole r, ∀ s ∈ m.segments, s.frontX? d ∈ xs := fun m hm s hs => by
    rw [← hxs]; exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map_of_mem hs⟩
  match xs, h with
  | some y :: rest, h =>
    simp only at h
    split at h
    · rename_i hall
      cases h
      have hall' : ∀ o ∈ some x :: rest, o = some x := by
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · rfl
        · exact beq_iff_eq.mp (List.all_eq_true.mp hall o ho)
      refine ⟨?_, fun m hm s hs => frontX_points (hall' _ (hmem m hm s hs))⟩
      have : some x ∈ (d.withRole r).flatMap (fun m => m.segments.map (·.frontX? d)) := by
        rw [hxs]; exact List.mem_cons_self
      obtain ⟨m, hm, hs⟩ := List.mem_flatMap.mp this
      obtain ⟨s, hs, -⟩ := List.mem_map.mp hs
      exact ⟨m, hm, List.ne_nil_of_mem hs⟩
    · cases h

theorem InFrontPlaneAt.unique {d : Design} {r : Role} {x0 x1 : ℝ} (h0 : InFrontPlaneAt d r x0)
    (h1 : InFrontPlaneAt d r x1) : x0 = x1 := by
  obtain ⟨⟨m, hm, hne⟩, h0'⟩ := h0
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil m.segments hne
  have e0 := h0' m hm s hs _ (a_mem_pieceSet d s)
  have e1 := h1.2 m hm s hs _ (a_mem_pieceSet d s)
  linarith

/-! ## Rear surface -/

/-- Rear-most point (min x) of the surfaces of the members `ms` (mm). -/
noncomputable def surfaceRearR (d : Design) (ms : List Member) : ℝ := -supOver d .back (membersPairs 1 ms)

theorem holds_roleRearI (d : Design) (r : Role) : Holds (roleRearI d r) (surfaceRearR d (d.withRole r)) := by
  have := holds_scale (-1) (holds_pairsSupI d .back (membersPairs 1 (d.withRole r)))
  unfold roleRearI surfaceRearR; push_cast at this; simpa using this

/-- Every point of the disk of radius `ρ ≥ 0` about (kx, kz) has x ≥ c exactly when kx − ρ ≥ c. -/
theorem disk_x_ge_iff {kx kz ρ c : ℝ} (hρ : 0 ≤ ρ) :
    (∀ px pz : ℝ, (px - kx) ^ 2 + (pz - kz) ^ 2 ≤ ρ ^ 2 → c ≤ px) ↔ c ≤ kx - ρ := by
  constructor
  · intro h; exact h (kx - ρ) kz (by ring_nf; exact le_refl _)
  · intro h px pz hp
    have : (px - kx) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (pz - kz)]
    have := (abs_le_of_sq_le_sq' this hρ).1
    linarith

/-! ## Statements -/

/-- The design has a driver template, and `P` holds of it. -/
def WithTemplate (d : Design) (P : DriverTemplate → Prop) : Prop := ∃ t, d.driverTemplate = some t ∧ P t

theorem Decides.withTemplate {d : Design} {f : DriverTemplate → Tri} {P : DriverTemplate → Prop}
    (h : ∀ t, Decides (f t) (P t)) :
    Decides (match d.driverTemplate with | none => .unknown | some t => f t) (WithTemplate d P) := by
  unfold WithTemplate
  cases hd : d.driverTemplate with
  | none => exact Decides.unknown _
  | some t =>
    exact (h t).congr ⟨fun hp => ⟨t, rfl, hp⟩, fun ⟨t', ht, hp⟩ => by cases ht; exact hp⟩

/-- Top-most outer surface (mm) of the members with role `r`. -/
noncomputable def roleTopR (d : Design) (r : Role) : ℝ := topR d (d.withRole r)

def F_5_6_5.Spec (d : Design) : Prop := WithTemplate d TemplateDims

theorem F_5_6_5.decides (d : Design) : Decides (F_5_6_5.decide d) (F_5_6_5.Spec d) :=
  Decides.withTemplate fun t => Decides.ofDecide (TemplateDims t)

/-- F.5.6.4.a: both hoops in front-view planes, and the helmet disk below the line
through their top-most outer surfaces by at least 50 mm. -/
def HelmetBelowHoops (d : Design) (t : DriverTemplate) : Prop :=
  ∃ x0 x1 : ℝ, InFrontPlaneAt d .mainHoop x0 ∧ InFrontPlaneAt d .frontHoop x1 ∧
    BelowLine x0 (roleTopR d .mainHoop) x1 (roleTopR d .frontHoop) t.head.x t.head.z helmetRadius helmetClearance

def F_5_6_4_a.Spec (d : Design) : Prop := WithTemplate d (HelmetBelowHoops d)

theorem helmetRadius_nonneg : (0 : ℚ) ≤ helmetRadius := by unfold helmetRadius; norm_num
theorem helmetR_nonneg : (0 : ℚ) ≤ helmetRadius + helmetClearance := by
  unfold helmetRadius helmetClearance; norm_num

theorem F_5_6_4_a.decides (d : Design) : Decides (F_5_6_4_a.decide d) (F_5_6_4_a.Spec d) := by
  unfold F_5_6_4_a.Spec
  apply Decides.withTemplate
  intro t
  show Decides (match roleFrontX? d .mainHoop, roleFrontX? d .frontHoop with
    | some x0, some x1 => belowLineTri x0 (roleTopI d .mainHoop) x1 (roleTopI d .frontHoop) t.head.x t.head.z
        helmetRadius helmetClearance
    | _, _ => .unknown) _
  cases h0 : roleFrontX? d .mainHoop with
  | none => exact Decides.unknown _
  | some x0 =>
    cases h1 : roleFrontX? d .frontHoop with
    | none => exact Decides.unknown _
    | some x1 =>
      have p0 := roleFrontX_spec h0
      have p1 := roleFrontX_spec h1
      refine (decides_belowLineTri (holds_topI d _) (holds_topI d _) helmetRadius_nonneg helmetR_nonneg).congr
        ⟨fun hb => ⟨x0, x1, p0, p1, hb⟩, fun ⟨y0, y1, q0, q1, hb⟩ => ?_⟩
      rw [InFrontPlaneAt.unique q0 p0, InFrontPlaneAt.unique q1 p1] at hb
      exact hb

/-- `pq.1` is on the Main Hoop and `pq.2` is rearward of it. -/
def RearwardP (d : Design) (pq : Vec3 × Vec3) : Prop := OnRole d pq.1.toR .mainHoop ∧ pq.2.x < pq.1.x

/-- `pq.1` is on the Main Hoop and `pq.2` is forward of it. -/
def ForwardP (d : Design) (pq : Vec3 × Vec3) : Prop := OnRole d pq.1.toR .mainHoop ∧ pq.1.x < pq.2.x

/-- F.5.6.4.b for one brace end `q`: the Main Hoop in a front-view plane, and the
helmet disk below the line through its top-most outer surface and `q` by 50 mm. -/
def HelmetBelowBrace (d : Design) (t : DriverTemplate) (q : Vec3) : Prop :=
  ∃ x0 : ℝ, InFrontPlaneAt d .mainHoop x0 ∧
    BelowLine x0 (roleTopR d .mainHoop) q.x q.z t.head.x t.head.z helmetRadius helmetClearance

def F_5_6_4_b.Spec (d : Design) : Prop :=
  WithTemplate d fun t => ∀ b ∈ d.withRole .mainHoopBrace, ∀ pq ∈ b.endPairs d,
    RearwardP d pq → HelmetBelowBrace d t pq.2

theorem decides_rearward (d : Design) (pq : Vec3 × Vec3) : Decides (rearwardTri d pq) (RearwardP d pq) :=
  Decides.and (decides_onRole d pq.1 .mainHoop) (Decides.ofDecide _)

theorem decides_forward (d : Design) (pq : Vec3 × Vec3) : Decides (forwardTri d pq) (ForwardP d pq) :=
  Decides.and (decides_onRole d pq.1 .mainHoop) (Decides.ofDecide _)

theorem decides_rearLine (d : Design) (t : DriverTemplate) (q : Vec3) :
    Decides (rearLineTri d t q) (HelmetBelowBrace d t q) := by
  unfold rearLineTri
  cases h0 : roleFrontX? d .mainHoop with
  | none => exact Decides.unknown _
  | some x0 =>
    have p0 := roleFrontX_spec h0
    have hq := holds_exact q.z
    refine (decides_belowLineTri (holds_topI d _) hq helmetRadius_nonneg helmetR_nonneg).congr
      ⟨fun hb => ⟨x0, p0, hb⟩, fun ⟨y0, q0, hb⟩ => ?_⟩
    rw [InFrontPlaneAt.unique q0 p0] at hb
    exact hb

theorem F_5_6_4_b.decides (d : Design) : Decides (F_5_6_4_b.decide d) (F_5_6_4_b.Spec d) :=
  Decides.withTemplate fun t => Decides.all fun _ _ => Decides.all fun pq _ =>
    Decides.imp (decides_rearward d pq) (decides_rearLine d t pq.2)

/-- F.5.6.4.c: the Main Hoop in a front-view plane, and no point of the helmet
disk rearward of the Main Hoop's rear-most surface. -/
def HelmetForwardOfRear (d : Design) (t : DriverTemplate) : Prop :=
  ∃ x0 : ℝ, InFrontPlaneAt d .mainHoop x0 ∧
    ∀ px pz : ℝ, (px - t.head.x) ^ 2 + (pz - t.head.z) ^ 2 ≤ (helmetRadius : ℝ) ^ 2 →
      surfaceRearR d (d.withRole .mainHoop) ≤ px

def F_5_6_4_c.Spec (d : Design) : Prop :=
  WithTemplate d fun t => (∃ b ∈ d.withRole .mainHoopBrace, ∃ pq ∈ b.endPairs d, ForwardP d pq) →
    HelmetForwardOfRear d t

theorem decides_rearSurface (d : Design) (t : DriverTemplate) :
    Decides (rearSurfaceTri d t) (HelmetForwardOfRear d t) := by
  unfold rearSurfaceTri
  cases h0 : roleFrontX? d .mainHoop with
  | none => exact Decides.unknown _
  | some x0 =>
    have p0 := roleFrontX_spec h0
    have hr : (0 : ℝ) ≤ helmetRadius := by exact_mod_cast helmetRadius_nonneg
    refine (decides_leI (holds_roleRearI d .mainHoop) (holds_exact (t.head.x - helmetRadius))).congr ⟨?_, ?_⟩
    · intro h
      refine ⟨x0, p0, (disk_x_ge_iff hr).mpr ?_⟩
      push_cast at h; exact h
    · rintro ⟨y0, -, h⟩
      have := (disk_x_ge_iff hr).mp h
      push_cast; exact this

theorem F_5_6_4_c.decides (d : Design) : Decides (F_5_6_4_c.decide d) (F_5_6_4_c.Spec d) :=
  Decides.withTemplate fun t =>
    Decides.imp (Decides.any fun _ _ => Decides.any fun pq _ => decides_forward d pq) (decides_rearSurface d t)

end Chassis
