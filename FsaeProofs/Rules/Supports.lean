import ChassisProofs.Rules.Triangulation
import ChassisProofs.Rules.Geometry
import ChassisProofs.Bridge.Surface

/-!
# Front bulkhead supports (F.6.2.3.a–c), F.6.3.5, F.6.5.2, F.5.2.3: statements and proofs
-/

namespace Chassis

open Interval

/-- The top of `m`'s cross section at `p`, its axis along `t`. -/
noncomputable def topAtR (m : Member) (p t : Vec3) : ℝ := edgeR .up m.r p.toR t.toR

/-- The side's member chosen by `pick` exists, is one straight segment (rear, front), the side has an
upper side impact member, and `Q` holds of it. -/
def SupportP (d : Design) (pick : Design → Side → Option Member) (Q : Member → Vec3 × Vec3 → Prop)
    (sd : Side) : Prop :=
  match pick d sd with
  | none => False
  | some m => match straightRF d m with
    | none => False
    | some rf => d.withRoleOn .sideImpactUpper sd ≠ [] ∧ Q m rf

theorem decides_onSupport (d : Design) (pick : Design → Side → Option Member) (f : Member → Vec3 × Vec3 → Tri)
    (Q : Member → Vec3 × Vec3 → Prop) (hf : ∀ m rf, Decides (f m rf) (Q m rf)) (sd : Side) :
    Decides (onSupport d pick f sd) (SupportP d pick Q sd) := by
  unfold onSupport SupportP
  rcases pick d sd with _ | m
  · exact Decides.unknown _
  dsimp only
  rcases straightRF d m with _ | rf
  · exact Decides.unknown _
  dsimp only
  by_cases h : (d.withRoleOn .sideImpactUpper sd).isEmpty = true
  · rw [if_pos h]; exact Decides.unknown _
  · rw [if_neg h]
    have hne : d.withRoleOn .sideImpactUpper sd ≠ [] := by simpa using h
    exact (hf m rf).congr ⟨fun q => ⟨hne, q⟩, fun p => p.2⟩

/-- Bulkhead top surface minus the support's top at its front end, and the side's upper side impact
top surface minus the support's top at its rear end. -/
noncomputable def fbGapR (d : Design) (m : Member) (rf : Vec3 × Vec3) : ℝ :=
  topR d (d.withRole .frontBulkhead) - topAtR m rf.2 (rf.2 - rf.1)

noncomputable def siuGapR (d : Design) (sd : Side) (m : Member) (rf : Vec3 × Vec3) : ℝ :=
  topR d (d.withRoleOn .sideImpactUpper sd) - topAtR m rf.1 (rf.2 - rf.1)

theorem holds_fbGap (d : Design) (m : Member) (rf : Vec3 × Vec3) : Holds (fbGapI d m rf) (fbGapR d m rf) :=
  holds_sub (holds_topI d _) (holds_edgeI .up m.r rf.2 (rf.2 - rf.1))

theorem holds_siuGap (d : Design) (sd : Side) (m : Member) (rf : Vec3 × Vec3) :
    Holds (siuGapI d sd m rf) (siuGapR d sd m rf) :=
  holds_sub (holds_topI d _) (holds_edgeI .up m.r rf.1 (rf.2 - rf.1))

/-- On each side the upper support's top is within 50 mm of the bulkhead top at its front end, and at
most 50 mm below the upper side impact top at its rear end. -/
def F_6_2_3_a.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, SupportP d upperFBS (fun m rf =>
    (((-50 : ℚ) : ℝ) ≤ fbGapR d m rf ∧ fbGapR d m rf ≤ ((50 : ℚ) : ℝ)) ∧ siuGapR d sd m rf ≤ ((50 : ℚ) : ℝ)) sd

theorem F_6_2_3_a.decides (d : Design) : Decides (F_6_2_3_a.decide d) (F_6_2_3_a.Spec d) :=
  Decides.all fun sd _ => decides_onSupport d upperFBS _ _ (fun m rf =>
    Decides.and (Decides.and (decides_ge (holds_fbGap d m rf) _) (decides_le (holds_fbGap d m rf) _))
      (decides_le (holds_siuGap d sd m rf) _)) sd

/-- On each side the upper support's top at its rear end is at most 100 mm above the upper side impact
top. -/
def F_6_2_3_b.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, SupportP d upperFBS (fun m rf => ((-100 : ℚ) : ℝ) ≤ siuGapR d sd m rf) sd

theorem F_6_2_3_b.decides (d : Design) : Decides (F_6_2_3_b.decide d) (F_6_2_3_b.Spec d) :=
  Decides.all fun sd _ => decides_onSupport d upperFBS _ _ (fun m rf =>
    Decides.onlyYes (decides_ge (holds_siuGap d sd m rf) _)) sd

/-- The lower support's front end is on a Front Bulkhead member at the bulkhead's base height and its rear
end on the Front Hoop at the hoop's base height (within `onTol`). -/
def CSideP (d : Design) (sd : Side) : Prop :=
  match lowerFBS d sd, roleBase d .frontBulkhead, roleBase d .frontHoop with
  | some m, some zb, some zh => match straightRF d m with
    | some rf => (OnRole d rf.2.toR .frontBulkhead ∧ (rf.2.z - zb) * (rf.2.z - zb) ≤ onTol * onTol) ∧
        (OnRole d rf.1.toR .frontHoop ∧ (rf.1.z - zh) * (rf.1.z - zh) ≤ onTol * onTol)
    | none => False
  | _, _, _ => False

def F_6_2_3_c.Spec (d : Design) : Prop := ∀ sd ∈ Side.all, CSideP d sd

theorem decides_atZ (p : Vec3) (z : ℚ) :
    Decides (Tri.ofBool (atZ p z)) ((p.z - z) * (p.z - z) ≤ onTol * onTol) := by
  unfold atZ; exact Decides.ofDecide _

theorem decides_cSide (d : Design) (sd : Side) : Decides (cTri d sd) (CSideP d sd) := by
  unfold cTri CSideP
  rcases lowerFBS d sd with _ | m <;> rcases roleBase d .frontBulkhead with _ | zb <;>
    rcases roleBase d .frontHoop with _ | zh
  all_goals try exact Decides.unknown _
  dsimp only
  rcases straightRF d m with _ | rf
  · exact Decides.unknown _
  · exact Decides.and (Decides.and (decides_onRole d _ _) (decides_atZ _ _))
      (Decides.and (decides_onRole d _ _) (decides_atZ _ _))

theorem F_6_2_3_c.decides (d : Design) : Decides (F_6_2_3_c.decide d) (F_6_2_3_c.Spec d) :=
  Decides.all fun sd _ => decides_cSide d sd

/-! ## F.6.3.5 -/

/-- Every part of the Front Hoop above an upper side impact attachment is inclined less than 10° from
vertical in side view (so none leans rearward by more than 10°). -/
def F_6_3_5.Spec (d : Design) : Prop :=
  ∀ h ∈ d.withRole .frontHoop, HoopAttachP d .sideImpactUpper (AboveP d (Real.pi / 18)) h

theorem F_6_3_5.decides (d : Design) : Decides (F_6_3_5.decide d) (F_6_3_5.Spec d) :=
  Decides.onlyYes (Decides.all fun h _ => decides_hoopAttach d _ _ _
    (decides_above d within10 (Real.pi / 18) (by positivity) (fun _ _ hn => within10_iff hn)) h)

/-! ## Straight members -/

/-- Every piece of `m` is straight and every node lies on the line through its first piece's
(distinct) ends. -/
def StraightP (d : Design) (m : Member) : Prop :=
  ∃ s rest, m.segments = s :: rest ∧ d.pos s.start ≠ d.pos s.stop ∧ ∀ t ∈ m.segments, ∃ i j, t = .line i j ∧
    Vec3.cross (d.pos i - d.pos s.start) (d.pos s.stop - d.pos s.start) = Vec3.zero ∧
    Vec3.cross (d.pos j - d.pos s.start) (d.pos s.stop - d.pos s.start) = Vec3.zero

theorem straight_spec {d : Design} {m : Member} (h : straightMember d m = true) : StraightP d m := by
  unfold straightMember at h
  split at h
  · simp at h
  · rename_i s rest hseg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
    refine ⟨s, rest, hseg, h.1, fun t ht => ?_⟩
    have := h.2 t ht
    cases t with
    | line i j =>
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨i, j, rfl, this.1, this.2⟩
    | arc => simp at this

/-- There is a Shoulder Harness Mounting Bar and every one is straight. -/
def F_6_5_2.Spec (d : Design) : Prop :=
  d.withRole .shoulderHarnessBar ≠ [] ∧ ∀ m ∈ d.withRole .shoulderHarnessBar, StraightP d m

theorem F_6_5_2.decides (d : Design) : Decides (F_6_5_2.decide d) (F_6_5_2.Spec d) := by
  show Decides (if !(d.withRole .shoulderHarnessBar).isEmpty &&
    (d.withRole .shoulderHarnessBar).all (straightMember d) then .yes else .unknown) _
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    exact ⟨fun _ => ⟨h.1, fun m hm => straight_spec (h.2 m hm)⟩, fun h => nomatch h⟩
  · exact Decides.unknown _

/-- Every structural member other than the Roll Hoops is straight. -/
def F_5_2_3.Spec (d : Design) : Prop :=
  ∀ m ∈ d.members, m.isStructural = true → notHoop m = true → StraightP d m

theorem F_5_2_3.decides (d : Design) : Decides (F_5_2_3.decide d) (F_5_2_3.Spec d) := by
  show Decides (if ((d.members.filter (·.isStructural)).filter notHoop).all (straightMember d) then .yes
    else .unknown) _
  split
  · rename_i h
    refine ⟨fun _ m hm hs hn => straight_spec (List.all_eq_true.mp h m ?_), fun h => nomatch h⟩
    simp only [List.mem_filter]
    exact ⟨⟨hm, hs⟩, hn⟩
  · exact Decides.unknown _

end Chassis
