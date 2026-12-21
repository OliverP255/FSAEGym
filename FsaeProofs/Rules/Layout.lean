import ChassisProofs.Rules.Common

/-!
# Layout rules: statements and proofs

The statements for the two geometric rules are over ℝ: V.1.1.c says no point
of any part's box lies in a tyre's keep-out zone, and F.8.6.3.a says every
point of the pedal envelope is at least 25 mm from every point of the plate's
rear face. Their checks compare per-axis interval gaps over ℚ; the lemmas
below show that this is the same thing. The other rules compare a few
coordinates and are stated directly.
-/

namespace Chassis

/-! ## Intervals -/

/-- A closed interval `[lo, hi]` meets an open one `(zlo, zhi)` exactly when `meets` says so. -/
theorem meets_iff (lo hi zlo zhi : ℚ) :
    meets lo hi zlo zhi = true ↔ ∃ s : ℝ, (lo : ℝ) ≤ s ∧ s ≤ hi ∧ (zlo : ℝ) < s ∧ s < zhi := by
  unfold meets
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : (lo : ℝ) ≤ hi := by exact_mod_cast h1
    have h2' : (lo : ℝ) < zhi := by exact_mod_cast h2
    have h3' : (zlo : ℝ) < hi := by exact_mod_cast h3
    have h4' : (zlo : ℝ) < zhi := by exact_mod_cast h4
    refine ⟨max (lo : ℝ) (min (hi : ℝ) (((zlo : ℝ) + zhi) / 2)), le_max_left _ _,
      max_le h1' (min_le_left _ _), ?_, ?_⟩
    · rcases le_total (hi : ℝ) (((zlo : ℝ) + zhi) / 2) with h | h
      · rw [min_eq_left h]; exact lt_of_lt_of_le h3' (le_max_right _ _)
      · rw [min_eq_right h]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact max_lt h2' (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · rintro ⟨s, a, b, c, e⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (lo : ℝ) ≤ hi := le_trans a b
      exact_mod_cast this
    · have : (lo : ℝ) < zhi := lt_of_le_of_lt a e
      exact_mod_cast this
    · have : (zlo : ℝ) < hi := lt_of_lt_of_le c b
      exact_mod_cast this
    · have : (zlo : ℝ) < zhi := lt_trans c e
      exact_mod_cast this

/-- The gap between `[a, b]` and `[c, d]` bounds the distance between any of their points. -/
theorem gapR_le {a b c d s t : ℝ} (hs1 : a ≤ s) (hs2 : s ≤ b) (ht1 : c ≤ t) (ht2 : t ≤ d) :
    (max 0 (max (c - b) (a - d))) ^ 2 ≤ (s - t) ^ 2 := by
  have h0 : 0 ≤ max 0 (max (c - b) (a - d)) := le_max_left _ _
  have h1 : max 0 (max (c - b) (a - d)) ≤ |s - t| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (le_abs_self _)
  have := sq_le_sq' (by linarith [abs_nonneg (s - t)]) h1
  rwa [sq_abs] at this

/-- ... and two such points attain it. -/
theorem gapR_attained {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ s t, a ≤ s ∧ s ≤ b ∧ c ≤ t ∧ t ≤ d ∧ (s - t) ^ 2 = (max 0 (max (c - b) (a - d))) ^ 2 := by
  by_cases h1 : b < c
  · refine ⟨b, c, hab, le_refl _, le_refl _, hcd, ?_⟩
    rw [max_eq_left (show a - d ≤ c - b by linarith), max_eq_right (show (0 : ℝ) ≤ c - b by linarith)]
    ring
  · by_cases h2 : d < a
    · refine ⟨a, d, le_refl _, hab, hcd, le_refl _, ?_⟩
      rw [max_eq_right (show c - b ≤ a - d by linarith), max_eq_right (show (0 : ℝ) ≤ a - d by linarith)]
    · push Not at h1 h2
      refine ⟨max a c, max a c, le_max_left _ _, max_le hab h1, le_max_right _ _, max_le h2 hcd, ?_⟩
      rw [max_eq_left (max_le (show c - b ≤ 0 by linarith) (show a - d ≤ 0 by linarith))]
      ring

theorem gap_cast (a b c d : ℚ) :
    ((gap a b c d : ℚ) : ℝ) = max 0 (max ((c : ℝ) - b) ((a : ℝ) - d)) := by
  simp [gap]

/-! ## Boxes -/

/-- `(x, y, z)` is a point of the closed box `b`. -/
def InBoxR (b : Box) (x y z : ℝ) : Prop :=
  (b.lo.x : ℝ) ≤ x ∧ x ≤ b.hi.x ∧ (b.lo.y : ℝ) ≤ y ∧ y ≤ b.hi.y ∧ (b.lo.z : ℝ) ≤ z ∧ z ≤ b.hi.z

/-- `(x, y)` is inside the open zone (every height). -/
def InZoneR (z : Zone) (x y : ℝ) : Prop :=
  (z.xlo : ℝ) < x ∧ x < z.xhi ∧ (z.ylo : ℝ) < y ∧ y < z.yhi

theorem enters_iff (b : Box) (z : Zone) :
    enters b z = true ↔ ∃ x y w : ℝ, InBoxR b x y w ∧ InZoneR z x y := by
  unfold enters
  simp only [Bool.and_eq_true, meets_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨x, x1, x2, x3, x4⟩, ⟨y, y1, y2, y3, y4⟩⟩, hz⟩
    have hz' : (b.lo.z : ℝ) ≤ b.hi.z := by exact_mod_cast hz
    exact ⟨x, y, b.lo.z, ⟨x1, x2, y1, y2, le_refl _, hz'⟩, ⟨x3, x4, y3, y4⟩⟩
  · rintro ⟨x, y, w, ⟨x1, x2, y1, y2, w1, w2⟩, ⟨x3, x4, y3, y4⟩⟩
    have : (b.lo.z : ℝ) ≤ b.hi.z := le_trans w1 w2
    exact ⟨⟨⟨x, x1, x2, x3, x4⟩, ⟨y, y1, y2, y3, y4⟩⟩, by exact_mod_cast this⟩

/-! ## V.1.1.c -/

/-- No point of any part or point of the layout is inside any tyre's keep-out zone. -/
def V_1_1_c.Spec (d : Design) : Prop :=
  ∀ b ∈ d.boxes, ∀ w ∈ d.wheels, ¬ ∃ x y z : ℝ, InBoxR b x y z ∧ InZoneR (tyreZone w) x y

theorem V_1_1_c.decides (d : Design) : Decides (V_1_1_c.decide d) (V_1_1_c.Spec d) := by
  show Decides (if d.wheels.isEmpty then .unknown else _) _
  split
  · exact Decides.unknown _
  · apply Decides.ofBool
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, V_1_1_c.Spec, ← enters_iff]
    simp

/-! ## F.8.6.3.a -/

/-- Every point of `b` is at least 25 mm from every point of `c`. -/
def ClearP (b c : Box) : Prop :=
  ∀ x y z x' y' z' : ℝ, InBoxR b x y z → InBoxR c x' y' z' →
    (25 : ℝ) ^ 2 ≤ (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2

theorem decides_clear (b c : Box) : Decides (clearTri b c) (ClearP b c) := by
  unfold clearTri
  apply Decides.ofBool
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Box.nonempty]
  have cast2 : ((boxDist2 b c : ℚ) : ℝ) =
      (max 0 (max ((c.lo.x : ℝ) - b.hi.x) ((b.lo.x : ℝ) - c.hi.x))) ^ 2 +
      (max 0 (max ((c.lo.y : ℝ) - b.hi.y) ((b.lo.y : ℝ) - c.hi.y))) ^ 2 +
      (max 0 (max ((c.lo.z : ℝ) - b.hi.z) ((b.lo.z : ℝ) - c.hi.z))) ^ 2 := by
    simp [boxDist2, gap_cast]
  constructor
  · intro h x y z x' y' z' hb hc
    obtain ⟨bx1, bx2, by1, by2, bz1, bz2⟩ := hb
    obtain ⟨cx1, cx2, cy1, cy2, cz1, cz2⟩ := hc
    rcases h with (h | h) | h
    · exfalso; revert h; simp only [decide_eq_false_iff_not, not_and, not_le]
      intro h; exact absurd (h (by exact_mod_cast le_trans bx1 bx2) (by exact_mod_cast le_trans by1 by2))
        (not_lt.mpr (by exact_mod_cast le_trans bz1 bz2))
    · exfalso; revert h; simp only [decide_eq_false_iff_not, not_and, not_le]
      intro h; exact absurd (h (by exact_mod_cast le_trans cx1 cx2) (by exact_mod_cast le_trans cy1 cy2))
        (not_lt.mpr (by exact_mod_cast le_trans cz1 cz2))
    · have h' : ((pedalClearance ^ 2 : ℚ) : ℝ) ≤ ((boxDist2 b c : ℚ) : ℝ) := by exact_mod_cast h
      rw [cast2] at h'
      have gx := gapR_le bx1 bx2 cx1 cx2
      have gy := gapR_le by1 by2 cy1 cy2
      have gz := gapR_le bz1 bz2 cz1 cz2
      simp only [pedalClearance] at h'
      push_cast at h'
      linarith
  · intro hc
    by_contra hn
    simp only [not_or, Bool.not_eq_false, decide_eq_true_eq, not_le] at hn
    obtain ⟨⟨⟨bx, byy, bz⟩, ⟨cx, cy, cz⟩⟩, hlt⟩ := hn
    obtain ⟨s1, t1, a1, a2, a3, a4, e1⟩ := gapR_attained (a := (b.lo.x : ℝ)) (b := b.hi.x) (c := c.lo.x)
      (d := c.hi.x) (by exact_mod_cast bx) (by exact_mod_cast cx)
    obtain ⟨s2, t2, b1, b2, b3, b4, e2⟩ := gapR_attained (a := (b.lo.y : ℝ)) (b := b.hi.y) (c := c.lo.y)
      (d := c.hi.y) (by exact_mod_cast byy) (by exact_mod_cast cy)
    obtain ⟨s3, t3, c1, c2, c3, c4, e3⟩ := gapR_attained (a := (b.lo.z : ℝ)) (b := b.hi.z) (c := c.lo.z)
      (d := c.hi.z) (by exact_mod_cast bz) (by exact_mod_cast cz)
    have key := hc s1 s2 s3 t1 t2 t3 ⟨a1, a2, b1, b2, c1, c2⟩ ⟨a3, a4, b3, b4, c3, c4⟩
    have hlt' : ((boxDist2 b c : ℚ) : ℝ) < ((pedalClearance ^ 2 : ℚ) : ℝ) := by exact_mod_cast hlt
    rw [cast2] at hlt'
    simp only [pedalClearance] at hlt'
    push_cast at hlt'
    linarith

def F_8_6_3_a.Spec (d : Design) : Prop :=
  match d.part? .pedalBox, d.part? .antiIntrusionPlate with
  | some pb, some p => pb.coversFullTravel = true → ClearP (pedalBoxOf pb) (rearFace p)
  | _, _ => True

theorem F_8_6_3_a.decides (d : Design) : Decides (F_8_6_3_a.decide d) (F_8_6_3_a.Spec d) := by
  show Decides (match d.part? .pedalBox, d.part? .antiIntrusionPlate with
    | some pb, some p => if pb.coversFullTravel then clearTri (pedalBoxOf pb) (rearFace p) else .unknown
    | _, _ => .unknown) _
  unfold F_8_6_3_a.Spec
  rcases d.part? .pedalBox with _ | pb <;> rcases d.part? .antiIntrusionPlate with _ | p
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · show Decides (if pb.coversFullTravel = true then clearTri (pedalBoxOf pb) (rearFace p) else .unknown)
      (pb.coversFullTravel = true → ClearP (pedalBoxOf pb) (rearFace p))
    exact (Decides.ite (fun _ => decides_clear _ _) (fun _ => Decides.unknown True)).congr
      (by by_cases hc : pb.coversFullTravel = true <;> simp [hc])

/-! ## F.8.2.1 -/

/-- Solid steel at least 1.5 mm thick, solid aluminium at least 4.0 mm thick, or
composite (F.8.3, not decided here). -/
def F_8_2_1.Spec (d : Design) : Prop :=
  match d.part? .antiIntrusionPlate with
  | some p => p.material = some .composite ∨
      (p.construction = some .solid ∧
        ((p.material = some .steel ∧ 3 / 2 ≤ p.thickness) ∨ (p.material = some .aluminum ∧ 4 ≤ p.thickness)))
  | none => True

theorem F_8_2_1.decides (d : Design) : Decides (F_8_2_1.decide d) (F_8_2_1.Spec d) := by
  show Decides (match d.part? .antiIntrusionPlate with | none => .unknown | some p => plateTri p) _
  unfold F_8_2_1.Spec
  rcases d.part? .antiIntrusionPlate with _ | p
  · exact Decides.unknown _
  · unfold plateTri plateOK
    by_cases hc : p.material = some .composite
    · simp only [hc, ite_true]; exact Decides.unknown _
    · simp only [hc, ite_false, false_or]; exact Decides.ofBoolDecide

/-! ## F.8.5.7 -/

/-- The attenuator's lateral centre is the Front Bulkhead's (middle of its nodes'
y extent, straight members only); with no bulkhead, the plate's (A-PLATE-ON-BULKHEAD). -/
def F_8_5_7_a.Spec (d : Design) : Prop :=
  match d.part? .impactAttenuator with
  | some a =>
    if d.withRole .frontBulkhead = [] then
      (match d.part? .antiIntrusionPlate with | some p => a.midY = p.midY | none => True)
    else bulkheadBent d = false → a.midY = bulkheadMidY d
  | none => True

theorem F_8_5_7_a.decides (d : Design) : Decides (F_8_5_7_a.decide d) (F_8_5_7_a.Spec d) := by
  show Decides (match d.part? .impactAttenuator with | some a => attCentreTri d a | none => .unknown) _
  unfold F_8_5_7_a.Spec
  rcases d.part? .impactAttenuator with _ | a
  · exact Decides.unknown _
  · show Decides (attCentreTri d a) _
    unfold attCentreTri
    by_cases he : d.withRole .frontBulkhead = []
    · simp only [he, List.isEmpty_nil, ite_true]
      rcases d.part? .antiIntrusionPlate with _ | p
      · exact Decides.unknown _
      · exact Decides.ofBoolDecide
    · have he' : (d.withRole .frontBulkhead).isEmpty = false := by simpa using he
      simp only [he, he', ite_false, Bool.false_eq_true]
      cases hb : bulkheadBent d
      · exact (Decides.ofBoolDecide).congr ⟨fun h _ => h, fun h => h rfl⟩
      · exact Decides.unknown _

def F_8_5_7_b.Spec (d : Design) : Prop :=
  match d.part? .impactAttenuator with
  | some a => a.kind = some .standardHoneycomb → a.width = 200 ∧ a.height = 100
  | none => True

theorem F_8_5_7_b.decides (d : Design) : Decides (F_8_5_7_b.decide d) (F_8_5_7_b.Spec d) := by
  show Decides (match d.part? .impactAttenuator with
    | some a => if a.kind = none then .unknown else Tri.ofBool (honeycombOK a) | none => .unknown) _
  unfold F_8_5_7_b.Spec
  rcases d.part? .impactAttenuator with _ | a
  · exact Decides.unknown _
  · by_cases hk : a.kind = none
    · simp only [hk, ite_true]; exact Decides.unknown _
    · simp only [hk, ite_false, honeycombOK]; exact Decides.ofBoolDecide

/-! ## T.3.4.2.c -/

/-- No lower than every wheel centre, no higher than the shoulder circle centre, on the centreline. -/
def LightP (d : Design) (t : DriverTemplate) (l : Vec3) : Prop :=
  (∀ w ∈ d.wheels, w.center.z ≤ l.z) ∧ l.z ≤ t.shoulder.z ∧ l.y = 0

def T_3_4_2_c.Spec (d : Design) : Prop :=
  match d.driverTemplate, d.point? .brakeLight with
  | some t, some l => LightP d t l.at_
  | _, _ => True

theorem decides_light (d : Design) (t : DriverTemplate) (l : Vec3) :
    Decides (lightTri d t l) (LightP d t l) := by
  unfold lightTri lightHeightOK
  have hl : Decides (if l.y = 0 then Tri.yes else .unknown) (l.y = 0) := by
    exact (Decides.ite (fun h => (⟨fun _ => h, fun e => nomatch e⟩ : Decides .yes (l.y = 0)))
      (fun _ => Decides.unknown (l.y = 0))).congr (by rw [ite_self])
  exact (Decides.and Decides.ofBoolDecide hl).congr (by unfold LightP; tauto)

theorem T_3_4_2_c.decides (d : Design) : Decides (T_3_4_2_c.decide d) (T_3_4_2_c.Spec d) := by
  show Decides (match d.driverTemplate, d.point? .brakeLight with
    | some t, some l => if d.wheels.isEmpty then .unknown else lightTri d t l.at_ | _, _ => .unknown) _
  unfold T_3_4_2_c.Spec
  rcases d.driverTemplate with _ | t <;> rcases d.point? .brakeLight with _ | l
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · show Decides (if d.wheels.isEmpty = true then .unknown else lightTri d t l.at_) (LightP d t l.at_)
    exact (Decides.ite (fun _ => Decides.unknown (LightP d t l.at_)) (fun _ => decides_light d t l.at_)).congr
      (by rw [ite_self])

/-! ## T.9.3.1 -/

def T_9_3_1_a.Spec (d : Design) : Prop :=
  match d.point? .primaryMasterSwitch with
  | some s => s.at_.y < 0
  | none => True

theorem T_9_3_1_a.decides (d : Design) : Decides (T_9_3_1_a.decide d) (T_9_3_1_a.Spec d) := by
  show Decides (match d.point? .primaryMasterSwitch with
    | some s => Tri.ofBool (decide (s.at_.y < 0)) | none => .unknown) _
  unfold T_9_3_1_a.Spec
  rcases d.point? .primaryMasterSwitch with _ | s
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

/-- Within the height of the template's shoulder circle. -/
def T_9_3_1_c.Spec (d : Design) : Prop :=
  match d.driverTemplate, d.point? .primaryMasterSwitch with
  | some t, some s => t.shoulder.z - shoulderRadius ≤ s.at_.z ∧ s.at_.z ≤ t.shoulder.z + shoulderRadius
  | _, _ => True

theorem T_9_3_1_c.decides (d : Design) : Decides (T_9_3_1_c.decide d) (T_9_3_1_c.Spec d) := by
  show Decides (match d.driverTemplate, d.point? .primaryMasterSwitch with
    | some t, some s => Tri.ofBool (switchHeightOK t s.at_) | _, _ => .unknown) _
  unfold T_9_3_1_c.Spec
  rcases d.driverTemplate with _ | t <;> rcases d.point? .primaryMasterSwitch with _ | s
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

end Chassis
