import ChassisProofs.Prelude

/-!
# What input assumption A-LATERAL-PLANE changes

`Chassis.idealise` (in `Chassis/Idealise.lean`) moves the via point of a bend
onto the plane through the bend's end nodes that contains the lateral direction.
It does this only when the via point is at most `bendPlaneTol` = 10⁻⁹ mm off
that plane. Proved here:

* `idealise_close`: the idealised design is the exported one with every segment
  `s` replaced by a segment that keeps its kind and end nodes. A line is
  unchanged; an arc's via point moves by at most `bendPlaneTol`.
* `idealiseSeg_lateral`: a bend that moves ends up with rotation axis y = 0, so
  its plane contains the lateral direction exactly. That is the case the
  side-view angle checks decide exactly (`tilt_tangent`).
* `bendMoves_moved2`: the distance the report prints for a move is the
  distance the via point actually moved.
-/

namespace Chassis

/-- What A-LATERAL-PLANE may do to one segment: a line stays as it is; an arc
keeps its end nodes and its via point moves at most `tol`. -/
def SegClose (tol : ℚ) : Segment → Segment → Prop
  | .line i j, s' => s' = .line i j
  | .arc i v j, s' => ∃ v', s' = .arc i v' j ∧ (v' - v).normSq ≤ tol * tol

/-- `d'` is `d` with each segment replaced through a map that is `SegClose tol`;
nodes, wheels, the steering wheel, certificates and every member's other data
are unchanged. -/
def ViaClose (tol : ℚ) (d d' : Design) : Prop :=
  ∃ f : Segment → Segment, (∀ s, SegClose tol s (f s)) ∧
    d' = { d with members := d.members.map fun m => { m with segments := m.segments.map f } }

namespace Vec3

private theorem ext' {a b : Vec3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

@[simp] private theorem sx (a b : Vec3) : (a - b).x = a.x - b.x := rfl
@[simp] private theorem sy (a b : Vec3) : (a - b).y = a.y - b.y := rfl
@[simp] private theorem sz (a b : Vec3) : (a - b).z = a.z - b.z := rfl
@[simp] private theorem kx (k : ℚ) (a : Vec3) : (Vec3.smul k a).x = k * a.x := rfl
@[simp] private theorem ky (k : ℚ) (a : Vec3) : (Vec3.smul k a).y = k * a.y := rfl
@[simp] private theorem kz (k : ℚ) (a : Vec3) : (Vec3.smul k a).z = k * a.z := rfl
@[simp] private theorem nx (a b : Vec3) : (lateralNormal a b).x = -(b.z - a.z) := rfl
@[simp] private theorem ny (a b : Vec3) : (lateralNormal a b).y = 0 := rfl
@[simp] private theorem nz (a b : Vec3) : (lateralNormal a b).z = b.x - a.x := rfl

end Vec3

@[simp] theorem lateralSnap_nodes (d : Design) : (lateralSnap d).nodes = d.nodes := rfl
@[simp] theorem lateralSnap_pos (d : Design) : (lateralSnap d).pos = d.pos := rfl

theorem snapVia_eq (a v b : Vec3) :
    snapVia a v b = v - Vec3.smul (lateralOffsetNum a v b / (lateralNormal a b).normSq) (lateralNormal a b) := rfl

theorem sub_smul_sub (v n : Vec3) (c : ℚ) : (v - Vec3.smul c n) - v = Vec3.smul (-c) n := by
  apply Vec3.ext' <;> simp

theorem smul_normSq (c : ℚ) (n : Vec3) : (Vec3.smul c n).normSq = c * c * n.normSq := by
  simp [Vec3.normSq, Vec3.dot]; ring

/-- The offset is linear in the via point. -/
theorem offset_sub_smul (a v b : Vec3) (c : ℚ) :
    lateralOffsetNum a (v - Vec3.smul c (lateralNormal a b)) b =
      lateralOffsetNum a v b - c * (lateralNormal a b).normSq := by
  simp [lateralOffsetNum, Vec3.dot, Vec3.normSq]; ring

theorem normSq_nonneg' (n : Vec3) : 0 ≤ n.normSq :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- The via point moves by exactly its distance from the plane. -/
theorem snapVia_moved2 (a v b : Vec3) (h : (lateralNormal a b).normSq ≠ 0) :
    (snapVia a v b - v).normSq = lateralOffset2 a v b := by
  rw [snapVia_eq, sub_smul_sub, smul_normSq]
  simp only [lateralOffset2, h, ite_false]
  generalize lateralOffsetNum a v b = k
  generalize (lateralNormal a b).normSq = N at h ⊢
  field_simp

/-- After the move the via point is on the plane. -/
theorem offset_snapVia (a v b : Vec3) (h : (lateralNormal a b).normSq ≠ 0) :
    lateralOffsetNum a (snapVia a v b) b = 0 := by
  rw [snapVia_eq, offset_sub_smul, div_mul_cancel₀ _ h, sub_self]

theorem snapsTo_spec {a v b : Vec3} (h : snapsTo a v b = true) :
    (lateralNormal a b).normSq ≠ 0 ∧ lateralOffsetNum a v b ≠ 0 ∧
      lateralOffsetNum a v b * lateralOffsetNum a v b ≤
        bendPlaneTol * bendPlaneTol * (lateralNormal a b).normSq := by
  simpa [snapsTo, and_assoc] using h

theorem lateralOffset2_le {a v b : Vec3} (h : snapsTo a v b = true) :
    lateralOffset2 a v b ≤ bendPlaneTol * bendPlaneTol := by
  obtain ⟨hn, -, hle⟩ := snapsTo_spec h
  have hpos : 0 < (lateralNormal a b).normSq := lt_of_le_of_ne (normSq_nonneg' _) (Ne.symm hn)
  simp only [lateralOffset2, hn, ite_false]
  rw [div_le_iff₀ hpos]
  exact hle

theorem idealiseSeg_close (d : Design) (s : Segment) : SegClose bendPlaneTol s (idealiseSeg d s) := by
  cases s with
  | line i j => rfl
  | arc i v j =>
    simp only [idealiseSeg]
    split
    · next h =>
      refine ⟨_, rfl, ?_⟩
      rw [snapVia_moved2 _ _ _ (snapsTo_spec h).1]
      exact lateralOffset2_le h
    · refine ⟨v, rfl, ?_⟩
      have : (v - v).normSq = 0 := by simp [Vec3.normSq, Vec3.dot]
      rw [this]; exact mul_self_nonneg _

/-- A-LATERAL-PLANE changes only arc via points, each by at most `bendPlaneTol` = 10⁻⁹ mm. -/
theorem lateralSnap_close (d : Design) : ViaClose bendPlaneTol d (lateralSnap d) :=
  ⟨idealiseSeg d, idealiseSeg_close d, rfl⟩

/-- The y component of the arc axis is the via point's offset numerator. -/
theorem arcAxis_y (a v b : Vec3) : (arcAxis a v b).y = lateralOffsetNum a v b := by
  simp [arcAxis, Vec3.cross, lateralOffsetNum, Vec3.dot]
  ring

/-- A bend A-LATERAL-PLANE moves lies, afterwards, exactly in a plane containing
the lateral direction: its rotation axis has y = 0. -/
theorem idealiseSeg_lateral (d : Design) (s : Segment) (h : idealiseSeg d s ≠ s) :
    (Segment.axisN (lateralSnap d) (idealiseSeg d s)).y = 0 := by
  cases s with
  | line i j => exact absurd rfl h
  | arc i v j =>
    simp only [idealiseSeg] at h ⊢
    split at h
    · next hs =>
      simp only [hs, ite_true, Segment.axisN, Segment.a, Segment.b, Segment.start, Segment.stop,
        lateralSnap_pos]
      rw [arcAxis_y, offset_snapVia _ _ _ (snapsTo_spec hs).1]
    · exact absurd rfl h

/-- `segMove` records a move exactly when `idealiseSeg` moves the via point, and
records the distance it moved. -/
theorem segMove_moved2 (d : Design) (m : Member) (j : ℕ) (s : Segment) (b : BendMove)
    (h : segMove d m j s = some b) :
    ∃ i v k, s = .arc i v k ∧ idealiseSeg d s = .arc i (snapVia (d.pos i) v (d.pos k)) k ∧
      b.moved2 = (snapVia (d.pos i) v (d.pos k) - v).normSq := by
  cases s with
  | line _ _ => simp [segMove] at h
  | arc i v k =>
    simp only [segMove] at h
    split at h
    · next hs =>
      refine ⟨i, v, k, rfl, by simp [idealiseSeg, hs], ?_⟩
      cases h
      rw [snapVia_moved2 _ _ _ (snapsTo_spec hs).1]
    · cases h

/-- Every move in the report is a real move of a segment of the design, by the
distance it states. -/
theorem bendMoves_moved2 (d : Design) (b : BendMove) (hb : b ∈ bendMoves d) :
    ∃ m ∈ d.members, ∃ s ∈ m.segments, ∃ i v k, s = .arc i v k ∧
      idealiseSeg d s = .arc i (snapVia (d.pos i) v (d.pos k)) k ∧
      b.moved2 = (snapVia (d.pos i) v (d.pos k) - v).normSq := by
  simp only [bendMoves, List.mem_flatMap, List.mem_filterMap] at hb
  obtain ⟨m, hm, ⟨s, j⟩, hsj, hmove⟩ := hb
  exact ⟨m, hm, s, List.mem_zipIdx hsj |>.2.2 ▸ List.getElem_mem _, segMove_moved2 d m j s b hmove⟩

/-! ## A-FRONT-PLANE -/

/-- What A-FRONT-PLANE may do to a node: move it in x by at most `tol`. -/
def NodeXClose (tol : ℚ) (n n' : Node) : Prop :=
  n'.id = n.id ∧ n'.pos.y = n.pos.y ∧ n'.pos.z = n.pos.z ∧
    (n'.pos.x - n.pos.x) * (n'.pos.x - n.pos.x) ≤ tol * tol

/-- What A-FRONT-PLANE may do to a segment: a line stays as it is; an arc keeps
its end nodes and its via point moves in x by at most `tol`. -/
def SegXClose (tol : ℚ) : Segment → Segment → Prop
  | .line i j, s' => s' = .line i j
  | .arc i v j, s' => ∃ v', s' = .arc i v' j ∧ v'.y = v.y ∧ v'.z = v.z ∧ (v'.x - v.x) * (v'.x - v.x) ≤ tol * tol

/-- `d'` is `d` with every node and segment changed as `NodeXClose` / `SegXClose`
allow; everything else (ids, roles, sections, wheels, ...) is unchanged. -/
def FrontClose (tol : ℚ) (d d' : Design) : Prop :=
  ∃ (f : ℕ → Node → Node) (k : Member → Segment → Segment),
    (∀ i (h : i < d.nodes.length), NodeXClose tol d.nodes[i] (f i d.nodes[i])) ∧
    (∀ m ∈ d.members, ∀ s ∈ m.segments, SegXClose tol s (k m s)) ∧
    d' = { d with nodes := d.nodes.mapIdx f,
                  members := d.members.map fun m => { m with segments := m.segments.map (k m) } }

theorem frontPlaneX_all {d : Design} {r : Role} {x0 : ℚ} (h : frontPlaneX? d r = some x0) :
    ∀ x ∈ roleXs d r, (x - x0) * (x - x0) ≤ bendPlaneTol * bendPlaneTol := by
  unfold frontPlaneX? at h
  simp only at h
  split at h
  · cases h
  · rename_i x1 _
    split at h
    · rename_i hc
      cases h
      intro x hx
      have := (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hc).1) x hx
      simpa [withinTol] using this
    · cases h

theorem pos_eq_getElem (d : Design) (i : ℕ) (h : i < d.nodes.length) : d.pos i = d.nodes[i].pos := by
  simp [Design.pos, List.getElem?_eq_getElem h]

theorem frontSnap_close (d : Design) (r : Role) : FrontClose bendPlaneTol d (frontSnap d r) := by
  unfold frontSnap
  cases hx : frontPlaneX? d r with
  | none =>
    refine ⟨fun _ n => n, fun _ s => s, fun i _ => ?_, fun m _ s _ => ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, by simp; exact mul_self_nonneg _⟩
    · cases s with
      | line i j => rfl
      | arc i v j => exact ⟨v, rfl, rfl, rfl, by simp; exact mul_self_nonneg _⟩
    · have hn : d.nodes.mapIdx (fun _ n => n) = d.nodes :=
        List.ext_getElem (by simp) (fun i h1 h2 => by simp)
      simp only [List.map_id', hn]
  | some x0 =>
    have hall := frontPlaneX_all hx
    refine ⟨snapNode (roleNodeIdxs d r) x0, fun m s => if m.role == r then snapSegX x0 s else s,
      fun i hi => ?_, fun m hm s hs => ?_, ?_⟩
    · unfold snapNode
      split
      · rename_i hin
        refine ⟨rfl, rfl, rfl, ?_⟩
        have hmem : (d.pos i).x ∈ roleXs d r :=
          List.mem_append_left _ (List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hin, rfl⟩)
        have := hall _ hmem
        rw [pos_eq_getElem d i hi] at this
        show (x0 - d.nodes[i].pos.x) * (x0 - d.nodes[i].pos.x) ≤ _
        nlinarith [this]
      · exact ⟨rfl, rfl, rfl, by simp; exact mul_self_nonneg _⟩
    · show SegXClose _ s (if (m.role == r) = true then snapSegX x0 s else s)
      split
      · rename_i hr
        cases s with
        | line i j => rfl
        | arc i v j =>
          refine ⟨_, rfl, rfl, rfl, ?_⟩
          have hmr : m ∈ d.withRole r := List.mem_filter.mpr ⟨hm, hr⟩
          have hv : v ∈ roleVias d r :=
            List.mem_flatMap.mpr ⟨m, hmr, List.mem_filterMap.mpr ⟨_, hs, rfl⟩⟩
          have := hall v.x (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
          show (x0 - v.x) * (x0 - v.x) ≤ _
          nlinarith [this]
      · cases s with
        | line i j => rfl
        | arc i v j => exact ⟨v, rfl, rfl, rfl, by simp; exact mul_self_nonneg _⟩
    · dsimp only
      congr 1
      apply List.map_congr_left
      intro m _
      by_cases hr : (m.role == r) = true
      · simp [hr]
      · simp [hr]

/-! ## A-LEVEL-TUBE -/

/-- What A-LEVEL-TUBE may do to a node: move it in z by at most `tol`. -/
def NodeZClose (tol : ℚ) (n n' : Node) : Prop :=
  n'.id = n.id ∧ n'.pos.x = n.pos.x ∧ n'.pos.y = n.pos.y ∧
    (n'.pos.z - n.pos.z) * (n'.pos.z - n.pos.z) ≤ tol * tol

/-- `d'` is `d` with every node changed as `NodeZClose` allows; members, wheels
and everything else unchanged. -/
def LevelClose (tol : ℚ) (d d' : Design) : Prop :=
  ∃ f : ℕ → Node → Node, (∀ i (h : i < d.nodes.length), NodeZClose tol d.nodes[i] (f i d.nodes[i])) ∧
    d' = { d with nodes := d.nodes.mapIdx f }

theorem levelNode_close (z? : Option ℚ) (n : Node) : NodeZClose bendPlaneTol n (levelNode z? n) := by
  unfold levelNode
  split
  · rename_i z0
    split
    · rename_i h
      simp only [withinTol, decide_eq_true_eq] at h
      refine ⟨rfl, rfl, rfl, ?_⟩
      show (z0 - n.pos.z) * (z0 - n.pos.z) ≤ _
      nlinarith [h]
    · exact ⟨rfl, rfl, rfl, by simp; exact mul_self_nonneg _⟩
  · exact ⟨rfl, rfl, rfl, by simp; exact mul_self_nonneg _⟩

theorem levelSnap_close (d : Design) : LevelClose bendPlaneTol d (levelSnap d) :=
  ⟨fun i n => levelNode (levelZ? d (levelEdges d) i) n, fun i _ => levelNode_close _ _, rfl⟩

/-- The idealised design is reached in four steps (A-FRONT-PLANE for the Main
Hoop, then for the Front Hoop, A-LEVEL-TUBE, then A-LATERAL-PLANE), each moving
points by at most `tol` and changing nothing else. -/
def IdealiseClose (tol : ℚ) (d d' : Design) : Prop :=
  ∃ d1 d2 d3, FrontClose tol d d1 ∧ FrontClose tol d1 d2 ∧ LevelClose tol d2 d3 ∧ ViaClose tol d3 d'

theorem idealise_close (d : Design) : IdealiseClose bendPlaneTol d (idealise d) :=
  ⟨frontSnap d .mainHoop, frontSnapHoops d, levelSnap (frontSnapHoops d), frontSnap_close d _, frontSnap_close _ _,
    levelSnap_close _, lateralSnap_close _⟩

end Chassis
