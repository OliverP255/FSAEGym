import ChassisProofs.Rules.LayoutFrame

/-!
# T.1.4.4, T.9.2.1, T.1.5.1, T.9.3.1.b: statements and proofs

Heights are compared with the proved surface extremes of the frame tubes
(`topR`, `bottomR`). T.1.5.1 is stated over the solid tube: every point within
the radius of the centreline, in the plane normal to it.
-/

namespace Chassis

theorem Tri.all_yes {l : List α} {f : α → Tri} (h : Tri.all l f = .yes) : ∀ x ∈ l, f x = .yes := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [Tri.all, List.foldr] at h
    have h' := Tri.and_eq_yes.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact ih h'.2 x hx

/-- A check whose only claims are passes needs only the yes direction. -/
theorem Decides.ofYes {t : Tri} {P : Prop} (h : t = .yes → P) : Decides (t.softenNo true) P := by
  cases t with
  | yes => exact ⟨fun _ => h rfl, (fun e => nomatch e)⟩
  | no => exact Decides.unknown P
  | unknown => exact Decides.unknown P

theorem decides_ltI {I J : Interval} {x y : ℝ} (hx : Interval.Holds I x) (hy : Interval.Holds J y) :
    Decides (ltI I J) (x < y) := by
  unfold ltI
  constructor
  · intro e; split at e
    · rename_i h; exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le (by exact_mod_cast h) hy.1)
    · split at e <;> simp at e
  · intro e; split at e
    · simp at e
    · split at e
      · rename_i _ h; intro hlt
        have : (J.hi : ℝ) ≤ I.lo := by exact_mod_cast h
        linarith [hx.1, hy.2]
      · simp at e

/-! ## T.1.4.4 -/

/-- The steering wheel's outer circle and every control is strictly below the Front Hoop's top. -/
def T_1_4_4.Spec (d : Design) : Prop :=
  d.withRole .frontHoop ≠ [] →
    ((∀ sw, d.steeringWheel = some sw → sw.topR < topR d (d.withRole .frontHoop)) ∧
     ((∀ p ∈ partsWith d .control, (p.max.z : ℝ) < topR d (d.withRole .frontHoop)) ∧
      (∀ q ∈ pointsWith d .control, (q.at_.z : ℝ) < topR d (d.withRole .frontHoop))))

theorem T_1_4_4.decides (d : Design) : Decides (T_1_4_4.decide d) (T_1_4_4.Spec d) := by
  show Decides (if (d.withRole .frontHoop).isEmpty then .unknown else controlsTri d) _
  unfold T_1_4_4.Spec
  split
  · exact Decides.unknown _
  · rename_i hE
    have hne : d.withRole .frontHoop ≠ [] := by simpa using hE
    have hfh := holds_topI d (d.withRole .frontHoop)
    have hsw : Decides (match d.steeringWheel with | some sw => ltI sw.topI (roleTopI d .frontHoop) | none => .yes)
        (∀ sw, d.steeringWheel = some sw → sw.topR < topR d (d.withRole .frontHoop)) := by
      cases h : d.steeringWheel with
      | none => exact Decides.yes_true.congr ⟨(fun _ sw e => nomatch e), (fun _ => trivial)⟩
      | some sw =>
        exact (decides_ltI (holds_swTop sw) hfh).congr
          ⟨fun hl sw' e => by cases e; exact hl, fun hall => hall sw rfl⟩
    unfold controlsTri
    exact (Decides.and hsw (Decides.and (Decides.all fun p _ => Interval.decides_gt hfh p.max.z)
      (Decides.all fun q _ => Interval.decides_gt hfh q.at_.z))).congr ⟨fun h _ => h, fun h => h hne⟩

/-! ## T.9.2.1 -/

/-- Every battery's top is strictly below the lowest point of the shoulder harness bar's surface. -/
def T_9_2_1.Spec (d : Design) : Prop :=
  d.withRole .shoulderHarnessBar ≠ [] →
    ∀ b ∈ partsWith d .lowVoltageBattery, (b.max.z : ℝ) < bottomR d (d.withRole .shoulderHarnessBar)

theorem T_9_2_1.decides (d : Design) : Decides (T_9_2_1.decide d) (T_9_2_1.Spec d) := by
  show Decides (if (d.withRole .shoulderHarnessBar).isEmpty || (partsWith d .lowVoltageBattery).isEmpty then .unknown
    else batteriesTri d) _
  unfold T_9_2_1.Spec
  split
  · exact Decides.unknown _
  · rename_i hE
    have hne : d.withRole .shoulderHarnessBar ≠ [] := by
      intro h; apply hE; simp [h]
    unfold batteriesTri
    exact (Decides.all fun b _ => Interval.decides_gt (holds_bottomI d _) b.max.z).congr
      ⟨fun h _ => h, fun h => h hne⟩

/-! ## T.1.5.1 -/

/-- Every point of the straight tube `i j`'s solid (within radius `r` of the
centreline, normal to it) that lies over the seat in side view is no higher than
the seat's bottom. -/
def SeatSegP (d : Design) (seat : Part) (m : Member) : Segment → Prop
  | .line i j =>
    let a := d.pos i
    let b := d.pos j
    0 ≤ (m.r : ℝ) → ∀ t wx wy wz : ℝ, 0 ≤ t → t ≤ 1 →
      wx * (b.x - a.x) + wy * (b.y - a.y) + wz * (b.z - a.z) = 0 → wx ^ 2 + wy ^ 2 + wz ^ 2 ≤ (m.r : ℝ) ^ 2 →
      (seat.min.x : ℝ) ≤ a.x + t * (b.x - a.x) + wx → a.x + t * (b.x - a.x) + wx ≤ seat.max.x →
      (a.z : ℝ) + t * (b.z - a.z) + wz ≤ seat.min.z
  | .arc .. => True

/-- `m` is (one of) the lowest tubes in `ms`: no tube's surface goes lower. -/
def LowestIn (d : Design) (ms : List Member) (m : Member) : Prop :=
  ∀ m' ∈ ms, bottomR d [m] ≤ bottomR d [m']

/-- (a): for every seat, the lowest structural tubes under it are nowhere above its bottom
under it. (b) is not formalised; this check only ever passes or is undetermined. -/
def T_1_5_1.Spec (d : Design) : Prop :=
  ∀ seat ∈ partsWith d .seat, ∀ m ∈ underSeat d seat, LowestIn d (underSeat d seat) m →
    ∀ s ∈ m.segments, SeatSegP d seat m s

theorem abs_le_of_sq (w r : ℝ) (hr : 0 ≤ r) (h : w ^ 2 ≤ r ^ 2) : -r ≤ w ∧ w ≤ r := by
  constructor <;> nlinarith [sq_nonneg (w - r), sq_nonneg (w + r)]

theorem seatSeg_yes (d : Design) (seat : Part) (m : Member) (s : Segment)
    (h : seatSegTri d seat m s = .yes) : SeatSegP d seat m s := by
  cases s with
  | arc i v j => trivial
  | line i j =>
    simp only [seatSegTri] at h
    intro hr t wx wy wz t0 t1 _ hw q1 q2
    have hx := abs_le_of_sq wx _ hr (by nlinarith [sq_nonneg wy, sq_nonneg wz])
    have hz := abs_le_of_sq wz _ hr (by nlinarith [sq_nonneg wx, sq_nonneg wy])
    obtain ⟨px1, px2⟩ := lerp_between ((d.pos i).x : ℝ) (d.pos j).x t t0 t1
    obtain ⟨pz1, pz2⟩ := lerp_between ((d.pos i).z : ℝ) (d.pos j).z t t0 t1
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, xOverlapR, decide_eq_false_iff_not,
        not_and_or, not_le] at hc
      rcases hc with (hc | hc) | hc
      · have : ((min (d.pos i).x (d.pos j).x - m.r : ℚ) : ℝ) > seat.max.x := by exact_mod_cast hc
        push_cast at this; linarith
      · have : (seat.min.x : ℝ) > ((max (d.pos i).x (d.pos j).x + m.r : ℚ) : ℝ) := by exact_mod_cast hc
        push_cast at this; linarith
      · have : ((m.r : ℚ) : ℝ) < 0 := by exact_mod_cast hc
        linarith
    · split at h
      · rename_i _ hc
        have : ((max (d.pos i).z (d.pos j).z + m.r : ℚ) : ℝ) ≤ seat.min.z := by exact_mod_cast hc
        push_cast at this; linarith
      · split at h <;> simp at h

theorem seatMember_yes (d : Design) (seat : Part) (m : Member) (h : seatMemberTri d seat m = .yes) :
    LowestIn d (underSeat d seat) m → ∀ s ∈ m.segments, SeatSegP d seat m s := by
  unfold seatMemberTri at h
  dsimp only at h
  intro hl s hs
  split at h
  · rename_i hm
    exfalso
    simp only [mayBeLowest, Bool.not_not, List.any_eq_true, decide_eq_true_eq] at hm
    obtain ⟨m', hm', hlt⟩ := hm
    have := hl m' hm'
    have h1 := (holds_bottomI d [m']).2
    have h2 := (holds_bottomI d [m]).1
    have : ((memberBottomI d m').hi : ℝ) < (memberBottomI d m).lo := by exact_mod_cast hlt
    simp only [memberBottomI] at this
    linarith
  · have ht : Tri.all m.segments (seatSegTri d seat m) = .yes := by
      split at h
      · exact h
      · cases ht : Tri.all m.segments (seatSegTri d seat m) <;> simp_all [Tri.onlyYes]
    exact seatSeg_yes d seat m s (Tri.all_yes ht s hs)

theorem seatTri_yes (d : Design) (seat : Part) (h : seatTri d seat = .yes) :
    ∀ m ∈ underSeat d seat, LowestIn d (underSeat d seat) m → ∀ s ∈ m.segments, SeatSegP d seat m s := by
  unfold seatTri at h
  split at h
  · simp at h
  · intro m hm; exact seatMember_yes d seat m (Tri.all_yes h m hm)

theorem T_1_5_1.decides (d : Design) : Decides (T_1_5_1.decide d) (T_1_5_1.Spec d) := by
  show Decides (if (partsWith d .seat).isEmpty then .unknown else (seatATri d).softenNo true) _
  split
  · exact Decides.unknown _
  · exact Decides.ofYes fun h seat hs => seatTri_yes d seat (Tri.all_yes h seat hs)

/-! ## T.9.3.1.b: reported, never decided -/

def T_9_3_1_b.Spec (_ : Design) : Prop := True

theorem T_9_3_1_b.decides (d : Design) : Decides (T_9_3_1_b.decide d) (T_9_3_1_b.Spec d) := Decides.unknown _

end Chassis
