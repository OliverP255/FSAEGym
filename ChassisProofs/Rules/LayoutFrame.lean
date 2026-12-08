import ChassisProofs.Rules.Layout
import ChassisProofs.Rules.Geometry

/-!
# Layout and frame together: statements and proofs

F.8.6.3.b is stated over ℝ: every point of the pedal box is at least
`25 + od/2` from every point of a round tube's straight centreline, i.e. at
least 25 mm from the tube's outside. A pass is proved from the gap between the
pedal box and the centreline's bounding box; a fail from a witness pair of
points that the check found and verified.
-/

namespace Chassis

/-! ## Boxes and centrelines -/

/-- Any two points of two boxes are at least `boxDist2` apart (squared). -/
theorem boxDist2_le (b c : Box) {x y z x' y' z' : ℝ} (hb : InBoxR b x y z) (hc : InBoxR c x' y' z') :
    ((boxDist2 b c : ℚ) : ℝ) ≤ (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2 := by
  obtain ⟨bx1, bx2, by1, by2, bz1, bz2⟩ := hb
  obtain ⟨cx1, cx2, cy1, cy2, cz1, cz2⟩ := hc
  have gx := gapR_le bx1 bx2 cx1 cx2
  have gy := gapR_le by1 by2 cy1 cy2
  have gz := gapR_le bz1 bz2 cz1 cz2
  simp only [boxDist2, gap_cast, Rat.cast_add, Rat.cast_pow]
  linarith

theorem lerp_between (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

/-- Points of the centreline lie in its bounding box. -/
theorem inBox_segBox (a b : Vec3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    InBoxR (segBox a b) (a.x + t * (b.x - a.x)) (a.y + t * (b.y - a.y)) (a.z + t * (b.z - a.z)) := by
  obtain ⟨x1, x2⟩ := lerp_between (a.x : ℝ) b.x t h0 h1
  obtain ⟨y1, y2⟩ := lerp_between (a.y : ℝ) b.y t h0 h1
  obtain ⟨z1, z2⟩ := lerp_between (a.z : ℝ) b.z t h0 h1
  simp only [InBoxR, segBox, Rat.cast_min, Rat.cast_max]
  exact ⟨x1, x2, y1, y2, z1, z2⟩

/-- Every point of box `bx` is at least `c + r` from every point of the straight centreline `a b`. -/
def LineClearP (c : ℚ) (bx : Box) (a b : Vec3) (r : ℚ) : Prop :=
  ∀ x y z t : ℝ, InBoxR bx x y z → 0 ≤ t → t ≤ 1 →
    ((c + r : ℚ) : ℝ) ^ 2 ≤ (x - (a.x + t * (b.x - a.x))) ^ 2 + (y - (a.y + t * (b.y - a.y))) ^ 2 +
      (z - (a.z + t * (b.z - a.z))) ^ 2

theorem decides_tubeClear (c : ℚ) (bx : Box) (a b : Vec3) (r : ℚ) :
    Decides (tubeClearTri c bx a b r) (LineClearP c bx a b r) := by
  unfold tubeClearTri
  by_cases hn : bx.nonempty = true
  · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hB : (c + r) ^ 2 ≤ boxDist2 bx (segBox a b)
    · simp only [hB, ↓reduceIte]
      refine ⟨(fun _ x y z t hb h0 h1 => ?_), (fun e => nomatch e)⟩
      have := boxDist2_le bx (segBox a b) hb (inBox_segBox a b t h0 h1)
      have hB' : (((c + r) ^ 2 : ℚ) : ℝ) ≤ ((boxDist2 bx (segBox a b) : ℚ) : ℝ) := by exact_mod_cast hB
      push_cast at hB' ⊢
      linarith
    · simp only [hB, ↓reduceIte]
      split
      · rename_i hw
        refine ⟨(fun e => nomatch e), (fun _ hall => ?_)⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Box.has] at hw
        obtain ⟨⟨⟨t0, t1⟩, px1, px2, py1, py2, pz1, pz2⟩, hlt⟩ := hw
        set t := witnessT bx a b 12 (1 / 2)
        set p := clampBox bx (lerp a b t)
        have := hall p.x p.y p.z t
          ⟨by exact_mod_cast px1, by exact_mod_cast px2, by exact_mod_cast py1, by exact_mod_cast py2,
           by exact_mod_cast pz1, by exact_mod_cast pz2⟩ (by exact_mod_cast t0) (by exact_mod_cast t1)
        have hlt' : ((dist2 p (lerp a b t) : ℚ) : ℝ) < (((c + r) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hlt
        simp only [dist2, lerp] at hlt'
        push_cast at hlt' this
        linarith
      · exact Decides.unknown _
  · have hn' : bx.nonempty = false := by simpa using hn
    simp only [hn', Bool.not_false, ite_true]
    refine ⟨(fun _ x y z t hb _ _ => ?_), (fun e => nomatch e)⟩
    exfalso
    obtain ⟨x1, x2, y1, y2, z1, z2⟩ := hb
    have : bx.nonempty = true := by
      simp only [Box.nonempty, decide_eq_true_eq]
      exact ⟨by exact_mod_cast le_trans x1 x2, by exact_mod_cast le_trans y1 y2, by exact_mod_cast le_trans z1 z2⟩
    rw [hn'] at this; exact absurd this (by decide)

/-! ## F.8.6.3.b -/

/-- Per segment: a straight round tube is clear; other segments are not formalised (no claim). -/
def SegClearP (d : Design) (c : ℚ) (bx : Box) (m : Member) : Segment → Prop
  | .line i j => m.profile.shape = .round → LineClearP c bx (d.pos i) (d.pos j) (m.profile.od / 2)
  | .arc .. => True

theorem decides_segClear (d : Design) (c : ℚ) (bx : Box) (m : Member) (s : Segment) :
    Decides (segClearTri d c bx m s) (SegClearP d c bx m s) := by
  cases s with
  | line i j =>
    show Decides (if m.profile.shape = .round then tubeClearTri c bx (d.pos i) (d.pos j) (m.profile.od / 2)
      else .unknown) (m.profile.shape = .round → LineClearP c bx (d.pos i) (d.pos j) (m.profile.od / 2))
    exact (Decides.ite (fun _ => decides_tubeClear _ _ _ _ _) (fun _ => Decides.unknown True)).congr
      (by by_cases h : m.profile.shape = .round <;> simp [h])
  | arc i v j => exact Decides.unknown _

/-- The pedal box (declared full travel and adjustment) is at least 25 mm from the
outside of every straight, round Front Bulkhead and bulkhead diagonal tube. -/
def F_8_6_3_b.Spec (d : Design) : Prop :=
  match d.part? .pedalBox with
  | some pb => pb.coversFullTravel = true →
      ∀ m ∈ bulkheadStructure d, ∀ s ∈ m.segments, SegClearP d pedalClearance (pedalBoxOf pb) m s
  | none => True

theorem F_8_6_3_b.decides (d : Design) : Decides (F_8_6_3_b.decide d) (F_8_6_3_b.Spec d) := by
  show Decides (match d.part? .pedalBox with
    | some pb => if pb.coversFullTravel && !(bulkheadStructure d).isEmpty then bulkheadClearTri d (pedalBoxOf pb)
                 else .unknown
    | none => .unknown) _
  unfold F_8_6_3_b.Spec
  rcases d.part? .pedalBox with _ | pb
  · exact Decides.unknown _
  · show Decides (if pb.coversFullTravel && !(bulkheadStructure d).isEmpty then _ else _) _
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      unfold bulkheadClearTri
      exact (Decides.all fun m _ => Decides.all fun s _ => decides_segClear d _ _ m s).congr
        ⟨fun hp _ => hp, fun hp => hp h.1⟩
    · exact Decides.unknown _

/-! ## F.8.6.3.c -/

def F_8_6_3_c.Spec (d : Design) : Prop :=
  match d.part? .pedalBox with
  | some pb => pb.coversFullTravel = true → ∀ q ∈ nonCrushables d, ClearP (pedalBoxOf pb) (pedalBoxOf q)
  | none => True

theorem F_8_6_3_c.decides (d : Design) : Decides (F_8_6_3_c.decide d) (F_8_6_3_c.Spec d) := by
  show Decides (match d.part? .pedalBox with
    | some pb => if pb.coversFullTravel && !(nonCrushables d).isEmpty then
        Tri.all (nonCrushables d) fun q => clearTri (pedalBoxOf pb) (pedalBoxOf q) else .unknown
    | none => .unknown) _
  unfold F_8_6_3_c.Spec
  rcases d.part? .pedalBox with _ | pb
  · exact Decides.unknown _
  · show Decides (if pb.coversFullTravel && !(nonCrushables d).isEmpty then _ else _) _
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact (Decides.all fun q _ => decides_clear _ _).congr ⟨fun hp _ => hp, fun hp => hp h.1⟩
    · exact Decides.unknown _

/-! ## F.8.5.6.a -/

/-- The attenuator's bottom is at most 175 mm above the lowest point of the Lower Side Impact members. -/
def F_8_5_6_a.Spec (d : Design) : Prop :=
  match d.part? .impactAttenuator with
  | some a => d.withRole .sideImpactLower ≠ [] → (a.min.z : ℝ) ≤ bottomR d (d.withRole .sideImpactLower) + 175
  | none => True

theorem F_8_5_6_a.decides (d : Design) : Decides (F_8_5_6_a.decide d) (F_8_5_6_a.Spec d) := by
  show Decides (match d.part? .impactAttenuator with
    | some a => if (d.withRole .sideImpactLower).isEmpty then .unknown
                else Interval.geTri (bottomI d (d.withRole .sideImpactLower)) (a.min.z - 175)
    | none => .unknown) _
  unfold F_8_5_6_a.Spec
  rcases d.part? .impactAttenuator with _ | a
  · exact Decides.unknown _
  · show Decides (if (d.withRole .sideImpactLower).isEmpty then _ else _) _
    split
    · exact Decides.unknown _
    · rename_i h
      have hne : d.withRole .sideImpactLower ≠ [] := by simpa using h
      exact (Interval.decides_ge (holds_bottomI d _) (a.min.z - 175)).congr
        ⟨fun hp _ => by push_cast at hp; linarith, fun hp => by have := hp hne; push_cast; linarith⟩

/-! ## F.8.4.3 -/

/-- With a Standard Honeycomb attenuator or a large bulkhead, a diagonal joins two opposite corners. -/
def F_8_4_3.Spec (d : Design) : Prop :=
  d.withRole .frontBulkhead ≠ [] → NeedsDiagonal d → HasDiagonal d

theorem F_8_4_3.decides (d : Design) : Decides (F_8_4_3.decide d) (F_8_4_3.Spec d) := by
  show Decides (if (d.withRole .frontBulkhead).isEmpty then .unknown
    else if decide (NeedsDiagonal d) then (if decide (HasDiagonal d) then .yes else .unknown) else .yes) _
  unfold F_8_4_3.Spec
  split
  · exact Decides.unknown _
  · rename_i hE
    have hne : d.withRole .frontBulkhead ≠ [] := by simpa using hE
    simp only [decide_eq_true_eq]
    have hy : Decides Tri.yes True := Decides.yes_true
    exact (Decides.ite (c := NeedsDiagonal d)
      (fun _ => Decides.ite (c := HasDiagonal d) (fun h => (⟨fun _ => h, (fun e => nomatch e)⟩ : Decides .yes (HasDiagonal d)))
        (fun _ => Decides.unknown (HasDiagonal d))) (fun _ => hy)).congr
      (by by_cases hn : NeedsDiagonal d <;> by_cases hd : HasDiagonal d <;> simp [hn, hd, hne])

end Chassis
