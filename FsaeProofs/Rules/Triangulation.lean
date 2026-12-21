import ChassisProofs.Rules.Envelope
import ChassisProofs.Rules.Structure

/-!
# Triangulation (F.1.17): statements and proofs

`Triangulated d σ P`: the side-view polygon `P` splits, along chords that are
straight pieces of structural members, into triangles whose sides are chains
of straight member pieces, every triangle wound as the sign of `σ` says and
thicker than `onTol` (`ThickP`). Rotating a polygon's list of points does not change it.
-/

namespace Chassis

/-! ## Statements -/

/-- `p` and `q` both lie (within `onTol`) on one straight segment of a structural member. -/
def Joined (d : Design) (p q : Vec3) : Prop :=
  ∃ m ∈ d.members, m.isStructural = true ∧ ∃ i j : Nat, Segment.line i j ∈ m.segments ∧
    OnPiece d p.toR (.line i j) ∧ OnPiece d q.toR (.line i j)

/-- In side view, `v` lies within `onTol` of the segment a b. -/
def NearSideP (a b v : Vec3) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    ((v.x : ℝ) - (a.x + t * (b.x - a.x))) ^ 2 + ((v.z : ℝ) - (a.z + t * (b.z - a.z))) ^ 2 ≤ (onTol : ℝ) ^ 2

/-- Every side of the polygon (consecutive points, cyclically) is joined. -/
def EdgesP (d : Design) (P : List Vec3) : Prop := ∀ e ∈ P.zip (rotL P 1), Joined d e.1 e.2

inductive Triangulated (d : Design) (σ : ℝ) : List Vec3 → Prop
  /-- A triangle a b c, any other points lying on its sides in side view. -/
  | tri (a b c : Vec3) (ab bc ca : List Vec3) :
      EdgesP d (a :: (ab ++ b :: (bc ++ c :: ca))) → 0 < σ * (orientS a b c : ℝ) → ThickP a b c →
      (∀ v ∈ ab, NearSideP a b v) → (∀ v ∈ bc, NearSideP b c v) → (∀ v ∈ ca, NearSideP c a v) →
      Triangulated d σ (a :: (ab ++ b :: (bc ++ c :: ca)))
  /-- A joined chord from a to b splits the polygon in two. -/
  | split (a b : Vec3) (l1 l2 : List Vec3) : Joined d a b →
      Triangulated d σ (a :: l1 ++ [b]) → Triangulated d σ (b :: l2 ++ [a]) →
      Triangulated d σ (a :: (l1 ++ b :: l2))
  /-- The same polygon read from another point. -/
  | rot (P : List Vec3) (r : Nat) : Triangulated d σ (rotL P r) → Triangulated d σ P

/-- Every side's bay exists and is triangulated. -/
def BaysP (bay : Side → Option (List Vec3)) (d : Design) : Prop :=
  ∀ sd ∈ Side.all, ∃ P, bay sd = some P ∧ ∃ σ : ℝ, Triangulated d σ P

def F_6_4_6_b.Spec (d : Design) : Prop := BaysP (siBay d) d
def F_6_2_3_d.Spec (d : Design) : Prop := BaysP (supportBay d .frontBulkheadSupport) d
def F_6_6_2.Spec (d : Design) : Prop := BaysP (supportBay d .mainHoopBraceSupport) d
def F_5_6_2.Spec (d : Design) : Prop := F_6_4_6_b.Spec d ∧ F_6_2_3_d.Spec d ∧ F_6_6_2.Spec d

/-- The points of a bend. -/
def BendSet (d : Design) : Bend → Set RV
  | .arc i v j => pieceSet d (.arc i v j)
  | .kink p => {p.toR}

/-- `n` lies on the bend (within `onTol`). -/
def NearBendP (d : Design) (n : Vec3) : Bend → Prop
  | .arc i v j => OnPiece d n.toR (.arc i v j)
  | .kink p => RV.normSq (n.toR - p.toR) ≤ (onTol : ℝ) ^ 2

/-- A frame node on the bend is a corner of a triangle of joined frame nodes, thicker than `onTol` in side view. -/
def TriAtP (d : Design) (b : Bend) : Prop :=
  ∃ n ∈ frameNodes d, NearBendP d n b ∧ ∃ p ∈ frameNodes d, Joined d n p ∧ ∃ q ∈ frameNodes d,
    Joined d p q ∧ Joined d q n ∧ ThickP n p q

/-- The hoop has braces, and every bend of it with a point lower than the braces' highest end is
triangulated at a side view node. -/
def HoopBendsP (d : Design) (hoop brace : Role) : Prop :=
  ∃ h, braceTop d brace = some h ∧ d.withRole hoop ≠ [] ∧
    ∀ m ∈ d.withRole hoop, ∀ b ∈ hoopBends d m, (∃ q ∈ BendSet d b, q.z < (h : ℝ)) → TriAtP d b

def F_5_6_3.Spec (d : Design) : Prop :=
  HoopBendsP d .mainHoop .mainHoopBrace ∧ HoopBendsP d .frontHoop .frontHoopBrace

/-- On each side, each Main Hoop Brace's lower end is on the side of the hoop line the lean says. -/
def F_5_9_3.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, ∃ bt, mhLine d sd = some bt ∧ ∀ m ∈ membersOn d .mainHoopBrace sd, ∃ p, braceLow d m = some p ∧
    (0 < leanOf bt → 0 < fwdOf bt p) ∧ (leanOf bt < 0 → fwdOf bt p < 0)

/-! ## Lists -/

theorem picks_mem {α : Type} : ∀ {L l r : List α} {y : α}, (l, y, r) ∈ picks L → L = l ++ y :: r
  | [], _, _, _, h => by simp [picks] at h
  | x :: xs, l, r, y, h => by
    simp only [picks, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨⟨l', y', r'⟩, hm, rfl, rfl, rfl⟩
    · rfl
    · rw [picks_mem hm]; rfl

/-! ## Joined points and triangles -/

theorem onLine_spec {d : Design} {p : Vec3} {s : Segment} (h : onLine d p s = true) :
    ∃ i j, s = .line i j ∧ OnPiece d p.toR (.line i j) := by
  cases s with
  | line i j =>
    refine ⟨i, j, rfl, (decides_onPiece d p _).yes ?_⟩
    simpa [onLine] using h
  | arc => simp [onLine] at h

theorem joined_spec {d : Design} {p q : Vec3} (h : joined d p q = true) : Joined d p q := by
  simp only [joined, segsAt, List.any_eq_true, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨s, ⟨m, hm, hsm, hp⟩, hq⟩ := h
  obtain ⟨i, j, rfl, hp'⟩ := onLine_spec hp
  obtain ⟨i', j', he, hq'⟩ := onLine_spec hq
  cases he
  exact ⟨m, hm.1, hm.2, i, j, hsm, hp', hq'⟩

theorem Joined.symm {d : Design} {p q : Vec3} (h : Joined d p q) : Joined d q p := by
  obtain ⟨m, hm, hs, i, j, hseg, hp, hq⟩ := h
  exact ⟨m, hm, hs, i, j, hseg, hq, hp⟩

theorem joinedPairs_spec {d : Design} {P : List Vec3} : ∀ e ∈ joinedPairs d P, Joined d e.1 e.2 := by
  intro e he
  simp only [joinedPairs, List.mem_flatMap, List.mem_map, List.mem_filter] at he
  obtain ⟨a, _, b, ⟨_, hb⟩, rfl⟩ := he
  exact joined_spec hb

theorem nearSide_spec {a b v : Vec3} (h : nearSide a b v = true) : NearSideP a b v := by
  simp only [nearSide, decide_eq_true_eq] at h
  obtain ⟨_, t, h0, h1, heq⟩ := lineDist2_spec (flatS v) (flatS a) (flatS b)
  refine ⟨t, h0, h1, ?_⟩
  have h' : ((lineDist2 (flatS v) (flatS a) (flatS b) : ℚ) : ℝ) ≤ ((onTol * onTol : ℚ) : ℝ) := by exact_mod_cast h
  rw [heq, RV.normSq_eq] at h'
  simp only [flatS, RV.sub_x, RV.sub_y, RV.sub_z, RV.add_x, RV.add_y, RV.add_z, RV.smul_x, RV.smul_y, RV.smul_z,
    Vec3.toR_x, Vec3.toR_y, Vec3.toR_z] at h'
  push_cast at h'
  nlinarith [h']

theorem edgesOK_spec {d : Design} {J : List (Vec3 × Vec3)} (hJ : ∀ e ∈ J, Joined d e.1 e.2) {P : List Vec3}
    (h : edgesOK J P = true) : EdgesP d P :=
  fun e he => hJ e (List.elem_iff.mp (List.all_eq_true.mp h e he))

theorem triangleOK_spec {d : Design} {J : List (Vec3 × Vec3)} (hJ : ∀ e ∈ J, Joined d e.1 e.2) {σ : ℚ}
    {P : List Vec3} (h : triangleOK J σ P = true) :
    Triangulated d σ P := by
  cases P with
  | nil => simp [triangleOK] at h
  | cons a rest =>
    simp only [triangleOK, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨ab, b, rest2⟩, hm1, ⟨bc, c, ca⟩, hm2, hh⟩, he⟩ := h
    simp only [decide_eq_true_eq, List.all_eq_true] at hh
    obtain ⟨⟨⟨⟨ho, hth⟩, hab⟩, hbc⟩, hca⟩ := hh
    have e1 := picks_mem hm1
    have e2 := picks_mem hm2
    subst e2
    subst e1
    exact Triangulated.tri a b c ab bc ca (edgesOK_spec hJ he) (by exact_mod_cast ho) hth
      (fun v hv => nearSide_spec (hab v hv)) (fun v hv => nearSide_spec (hbc v hv))
      (fun v hv => nearSide_spec (hca v hv))

theorem triangulatedOK_spec {d : Design} {J : List (Vec3 × Vec3)} (hJ : ∀ e ∈ J, Joined d e.1 e.2) {σ : ℚ} :
    ∀ (n : Nat) (P : List Vec3), triangulatedOK J σ n P = true → Triangulated d σ P
  | 0, P, h => by simp [triangulatedOK] at h
  | n + 1, P, h => by
    simp only [triangulatedOK, List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨r, _, h⟩ := h
    apply Triangulated.rot P r
    rcases h with h | h
    · exact triangleOK_spec hJ h
    · revert h
      generalize rotL P r = Q
      intro h
      cases Q with
      | nil => simp at h
      | cons a rest =>
        simp only [List.any_eq_true, Bool.and_eq_true] at h
        obtain ⟨⟨l1, b, l2⟩, hm, ⟨⟨⟨⟨_, hj⟩, _⟩, _⟩, h1⟩, h2⟩ := h
        rw [picks_mem hm]
        exact Triangulated.split a b l1 l2 (hJ _ (List.elem_iff.mp hj)) (triangulatedOK_spec hJ n _ h1)
          (triangulatedOK_spec hJ n _ h2)

theorem bayTriangulated_spec {d : Design} {P : List Vec3} (h : bayTriangulated d P = true) :
    ∃ σ : ℝ, Triangulated d σ P := by
  unfold bayTriangulated at h
  split_ifs at h
  · exact ⟨_, triangulatedOK_spec joinedPairs_spec _ _ h⟩
  · exact ⟨_, triangulatedOK_spec joinedPairs_spec _ _ h⟩

theorem baysTri_decides (bay : Side → Option (List Vec3)) (d : Design) : Decides (baysTri bay d) (BaysP bay d) := by
  unfold baysTri
  split
  · rename_i hall
    refine ⟨fun _ sd hsd => ?_, fun h => nomatch h⟩
    have := List.all_eq_true.mp hall sd hsd
    revert this
    cases hb : bay sd with
    | none => simp
    | some P => intro hP; exact ⟨P, rfl, bayTriangulated_spec hP⟩
  · exact Decides.unknown _

theorem F_6_4_6_b.decides (d : Design) : Decides (F_6_4_6_b.decide d) (F_6_4_6_b.Spec d) := baysTri_decides _ d
theorem F_6_2_3_d.decides (d : Design) : Decides (F_6_2_3_d.decide d) (F_6_2_3_d.Spec d) := baysTri_decides _ d
theorem F_6_6_2.decides (d : Design) : Decides (F_6_6_2.decide d) (F_6_6_2.Spec d) := baysTri_decides _ d

theorem F_5_6_2.decides (d : Design) : Decides (F_5_6_2.decide d) (F_5_6_2.Spec d) := by
  show Decides (if baysTri (siBay d) d == .yes && baysTri (supportBay d .frontBulkheadSupport) d == .yes &&
      baysTri (supportBay d .mainHoopBraceSupport) d == .yes then .yes else .unknown) _
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun _ => ⟨(baysTri_decides _ d).yes h.1.1, (baysTri_decides _ d).yes h.1.2,
      (baysTri_decides _ d).yes h.2⟩, fun h => nomatch h⟩
  · exact Decides.unknown _

/-! ## F.5.6.3: the height of a bend -/

theorem certCheck_spec {gi gj n : Vec3} {hi hj hn a b k L : ℚ} (h : certCheck gi gj n hi hj hn a b k = some L)
    (q : RV) (h1 : 0 ≤ RV.dot gi.toR q + hi) (h2 : 0 ≤ RV.dot gj.toR q + hj) (h3 : RV.dot n.toR q + hn = 0) :
    (L : ℝ) ≤ q.z := by
  unfold certCheck at h
  split_ifs at h with hc
  obtain ⟨ha, hb, hv⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  have hx := congrArg Vec3.x hv
  have hy := congrArg Vec3.y hv
  have hz := congrArg Vec3.z hv
  simp only [Vec3.smul, Vec3.add_x'] at hx
  simp only [Vec3.smul, Vec3.add_y'] at hy
  simp only [Vec3.smul, Vec3.add_z'] at hz
  have hx' : (a : ℝ) * gi.x + b * gj.x + k * n.x = 0 := by exact_mod_cast hx
  have hy' : (a : ℝ) * gi.y + b * gj.y + k * n.y = 0 := by exact_mod_cast hy
  have hz' : (a : ℝ) * gi.z + b * gj.z + k * n.z = 1 := by exact_mod_cast hz
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  simp only [RV.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z] at h1 h2 h3
  have key : (a : ℝ) * (gi.x * q.x + gi.y * q.y + gi.z * q.z) + b * (gj.x * q.x + gj.y * q.y + gj.z * q.z) +
      k * (n.x * q.x + n.y * q.y + n.z * q.z) = q.z := by
    linear_combination q.x * hx' + q.y * hy' + q.z * hz'
  have m1 := mul_nonneg ha' h1
  have m2 := mul_nonneg hb' h2
  have m3 : (k : ℝ) * (n.x * q.x + n.y * q.y + n.z * q.z + hn) = 0 := by rw [h3, mul_zero]
  push_cast
  nlinarith [m1, m2, m3, key]

theorem certLow_spec {gi gj n : Vec3} {hi hj hn L : ℚ} (h : certLow gi gj n hi hj hn = some L)
    (q : RV) (h1 : 0 ≤ RV.dot gi.toR q + hi) (h2 : 0 ≤ RV.dot gj.toR q + hj) (h3 : RV.dot n.toR q + hn = 0) :
    (L : ℝ) ≤ q.z := by
  unfold certLow at h
  simp only at h
  split_ifs at h
  exact certCheck_spec h q h1 h2 h3

theorem arc_f1 (A c : Vec3) (q : RV) (h : RV.normSq (q - c.toR) = RV.normSq (A.toR - c.toR)) :
    0 ≤ RV.dot (c - A).toR q + (((A - c).normSq + Vec3.dot c (A - c) : ℚ) : ℝ) := by
  simp only [RV.normSq_eq, RV.sub_x, RV.sub_y, RV.sub_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z] at h
  simp only [RV.dot, Vec3.normSq, Vec3.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z, Vec3.sub_x', Vec3.sub_y',
    Vec3.sub_z']
  push_cast
  nlinarith [sq_nonneg (q.x - A.x), sq_nonneg (q.y - A.y), sq_nonneg (q.z - A.z)]

theorem arc_f2 (A B c : Vec3) (q : RV) (h : RV.normSq (q - c.toR) = RV.normSq (A.toR - c.toR)) :
    0 ≤ RV.dot (c - B).toR q + ((((A - c).normSq + (B - c).normSq) / 2 + Vec3.dot c (B - c) : ℚ) : ℝ) := by
  simp only [RV.normSq_eq, RV.sub_x, RV.sub_y, RV.sub_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z] at h
  simp only [RV.dot, Vec3.normSq, Vec3.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z, Vec3.sub_x', Vec3.sub_y',
    Vec3.sub_z']
  push_cast
  nlinarith [sq_nonneg (q.x - B.x), sq_nonneg (q.y - B.y), sq_nonneg (q.z - B.z)]

theorem arc_f3 (A B n : Vec3) (q : RV) (h : RV.dot (RV.cross (B.toR - A.toR) (q - A.toR)) n.toR < 0) :
    0 ≤ RV.dot (Vec3.smul (-1) (Vec3.cross n (B - A))).toR q + ((Vec3.dot A (Vec3.cross n (B - A)) : ℚ) : ℝ) := by
  simp only [RV.dot, RV.cross, RV.sub_x, RV.sub_y, RV.sub_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z] at h
  simp only [RV.dot, Vec3.dot, Vec3.cross, Vec3.smul, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z, Vec3.sub_x', Vec3.sub_y',
    Vec3.sub_z']
  push_cast
  nlinarith [h]

theorem arc_f4 (c n : Vec3) (q : RV) (h : RV.dot (q - c.toR) n.toR = 0) :
    RV.dot n.toR q + ((-Vec3.dot c n : ℚ) : ℝ) = 0 := by
  simp only [RV.dot, RV.sub_x, RV.sub_y, RV.sub_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z] at h
  simp only [RV.dot, Vec3.dot, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
  push_cast
  linarith [h]

theorem foldl_max_le_R (l : List ℚ) (i : ℚ) (c : ℝ) (hl : ∀ x ∈ l, (x : ℝ) ≤ c) (hi : (i : ℝ) ≤ c) :
    ((l.foldl max i : ℚ) : ℝ) ≤ c := by
  induction l generalizing i with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    push_cast
    exact max_le hi (hl x List.mem_cons_self)

theorem arcLow_le (d : Design) (i : Nat) (v : Vec3) (j : Nat) {q : RV} (hq : q ∈ pieceSet d (.arc i v j)) :
    ((arcLow d i v j : ℚ) : ℝ) ≤ q.z := by
  have hcirc : ((-(pairsSupI d Dir.down [(0, .arc i v j)]).hi : ℚ) : ℝ) ≤ q.z := by
    have := le_pairsSupI_hi d Dir.down [(0, .arc i v j)] (v := -q.z)
      ⟨(0, .arc i v j), List.mem_singleton_self _, q, hq, by simp [edgeR, Dir.dotR, Dir.down]⟩
    push_cast; linarith
  unfold arcLow
  simp only []
  have hq' := hq
  simp only [pieceSet, arcSet, Segment.a, Segment.b, Segment.start, Segment.stop, Set.mem_ofPred_eq] at hq'
  rcases hq' with rfl | rfl | ⟨h1, h2, h3⟩
  · push_cast
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by simp))
  · push_cast
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by simp))
  · push_cast
    refine le_trans (min_le_right _ _) (foldl_max_le_R _ _ q.z ?_ hcirc)
    intro x hx
    simp only [List.mem_filterMap, List.mem_cons, List.mem_nil_iff, or_false, id] at hx
    obtain ⟨_, hc, hs⟩ := hx
    have F1 := arc_f1 (d.pos i) (circumcentre (d.pos i) v (d.pos j)) q h1
    have F2 := arc_f2 (d.pos i) (d.pos j) (circumcentre (d.pos i) v (d.pos j)) q h1
    have F3 := arc_f3 (d.pos i) (d.pos j) (arcAxis (d.pos i) v (d.pos j)) q h3
    have F4 := arc_f4 (circumcentre (d.pos i) v (d.pos j)) (arcAxis (d.pos i) v (d.pos j)) q h2
    rcases hc with rfl | rfl | rfl
    · exact certLow_spec hs q F1 F2 F4
    · exact certLow_spec hs q F1 F3 F4
    · exact certLow_spec hs q F2 F3 F4

theorem bendLow_le (d : Design) (b : Bend) {q : RV} (hq : q ∈ BendSet d b) : ((bendLow d b : ℚ) : ℝ) ≤ q.z := by
  cases b with
  | arc i v j => exact arcLow_le d i v j hq
  | kink p =>
    simp only [BendSet, Set.mem_singleton_iff] at hq
    subst hq
    simp [bendLow]

theorem nearBend_spec {d : Design} {n : Vec3} {b : Bend} (h : nearBend d n b = true) : NearBendP d n b := by
  cases b with
  | arc i v j =>
    exact (decides_onPiece d n _).yes (by simpa [nearBend] using h)
  | kink p =>
    simp only [nearBend, decide_eq_true_eq] at h
    show RV.normSq (n.toR - p.toR) ≤ (onTol : ℝ) ^ 2
    rw [← Vec3.toR_sub, ← Vec3.cast_normSq]
    have : (((n - p).normSq : ℚ) : ℝ) ≤ ((onTol * onTol : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢
    nlinarith [this]

theorem triAt_spec {d : Design} {b : Bend} (h : triAt d b = true) : TriAtP d b := by
  simp only [triAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨n, hn, hb, p, hp, hnp, q, hq, ⟨⟨hpq, hnq⟩, ho⟩⟩ := h
  have J : ∀ {a b : Vec3}, (∃ x ∈ segsAt d a, onLine d b x = true) → Joined d a b :=
    fun h => joined_spec (by unfold joined; exact List.any_eq_true.mpr h)
  exact ⟨n, hn, nearBend_spec hb, p, hp, J hnp, q, hq, J hpq, (J hnq).symm, ho⟩

theorem hoopBendsTri_yes {d : Design} {hoop brace : Role} (h : hoopBendsTri d hoop brace = .yes) :
    HoopBendsP d hoop brace := by
  unfold hoopBendsTri at h
  split at h
  · exact nomatch h
  · rename_i ht hbt
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hc
      refine ⟨ht, hbt, hc.1, fun m hm b hb ⟨q, hq, hlt⟩ => ?_⟩
      have hok := hc.2 m hm b hb
      simp only [bendOK, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hok
      rcases hok with hge | ht'
      · exfalso
        have h1 := bendLow_le d b hq
        have h2 : ((ht : ℚ) : ℝ) ≤ ((bendLow d b : ℚ) : ℝ) := by exact_mod_cast hge
        linarith
      · exact triAt_spec ht'
    · exact nomatch h

theorem F_5_6_3.decides (d : Design) : Decides (F_5_6_3.decide d) (F_5_6_3.Spec d) := by
  show Decides (if hoopBendsTri d .mainHoop .mainHoopBrace == .yes &&
    hoopBendsTri d .frontHoop .frontHoopBrace == .yes then .yes else .unknown) _
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun _ => ⟨hoopBendsTri_yes h.1, hoopBendsTri_yes h.2⟩, fun h => nomatch h⟩
  · exact Decides.unknown _

/-! ## F.5.9.3 -/

theorem leanOK_iff (bt : Vec3 × Vec3) (p : Vec3) :
    leanOK bt p = true ↔ (0 < leanOf bt → 0 < fwdOf bt p) ∧ (leanOf bt < 0 → fwdOf bt p < 0) := by
  simp only [leanOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, imp_iff_not_or]

theorem leanAll_iff (d : Design) : leanAll d = true ↔ F_5_9_3.Spec d := by
  unfold leanAll F_5_9_3.Spec
  simp only [List.all_eq_true]
  apply forall_congr'; intro sd; apply imp_congr_right; intro _
  cases hl : mhLine d sd with
  | none => simp
  | some bt =>
    simp only [List.all_eq_true, Option.some.injEq, exists_eq_left']
    apply forall_congr'; intro m; apply imp_congr_right; intro _
    cases hb : braceLow d m with
    | none => simp
    | some p => simp only [Option.some.injEq, exists_eq_left', leanOK_iff]

theorem F_5_9_3.decides (d : Design) : Decides (F_5_9_3.decide d) (F_5_9_3.Spec d) := by
  show Decides (if leanReady d then Tri.ofBool (leanAll d) else .unknown) _
  split
  · exact Decides.ofBool (leanAll_iff d)
  · exact Decides.unknown _

/-! ## F.6.3.3 -/

/-- A frame node within `onTol` of `e` is a corner of two thick member triangles not in one plane. -/
def TriNodeP (d : Design) (e : Vec3) : Prop :=
  ∃ n ∈ frameNodes d, (n - e).normSq ≤ onTol * onTol ∧ ∃ p q r s : Vec3,
    Joined d n p ∧ Joined d n q ∧ Joined d p q ∧ Thick3 n p q ∧
    Joined d n r ∧ Joined d n s ∧ Joined d r s ∧ Thick3 n r s ∧ (OffPlane n p q r ∨ OffPlane n p q s)

/-- Every Front Hoop Brace reaches the Front Bulkhead (a) or ends forward at a triangulated node (b). -/
def F_6_3_3.Spec (d : Design) : Prop :=
  ∀ b ∈ d.withRole .frontHoopBrace,
    (∃ e ∈ b.ends d, OnRole d e.toR .frontBulkhead) ∨ ∃ e, braceFwd d b = some e ∧ TriNodeP d e

theorem nbrs_spec {d : Design} {n p : Vec3} (h : p ∈ nbrs d n) : Joined d n p :=
  joined_spec (List.mem_filter.mp h).2

theorem trisAt_spec {d : Design} {n : Vec3} {t : Vec3 × Vec3} (h : t ∈ trisAt d n) :
    Joined d n t.1 ∧ Joined d n t.2 ∧ Joined d t.1 t.2 ∧ Thick3 n t.1 t.2 := by
  simp only [trisAt, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, q, ⟨hq, hpq, hth⟩, rfl⟩ := h
  exact ⟨nbrs_spec hp, nbrs_spec hq, joined_spec hpq, hth⟩

theorem triNodeAt_spec {d : Design} {e : Vec3} (h : triNodeAt d e = true) : TriNodeP d e := by
  simp only [triNodeAt, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨n, hn, hd, t, ht, u, hu, ho⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := trisAt_spec ht
  obtain ⟨b1, b2, b3, b4⟩ := trisAt_spec hu
  exact ⟨n, hn, hd, t.1, t.2, u.1, u.2, a1, a2, a3, a4, b1, b2, b3, b4, ho⟩

theorem fhbTri_decides (d : Design) (b : Member) : Decides (fhbTri d b)
    ((∃ e ∈ b.ends d, OnRole d e.toR .frontBulkhead) ∨ ∃ e, braceFwd d b = some e ∧ TriNodeP d e) := by
  unfold fhbTri
  split
  · rename_i h
    refine ⟨fun _ => ?_, fun h => nomatch h⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inl ((bulkheadEnd_decides d b).yes h)
    · right
      unfold fwdTriNode at h
      split at h
      · rename_i e he; exact ⟨e, he, triNodeAt_spec h⟩
      · exact nomatch h
  · exact Decides.unknown _

theorem F_6_3_3.decides (d : Design) : Decides (F_6_3_3.decide d) (F_6_3_3.Spec d) :=
  Decides.all fun b _ => fhbTri_decides d b

/-! ## F.5.7.8 -/

/-- The Front Hoop exists, and each of its members, read in front view with one turning sign and one
side, has the conditions of `SegConvex` on every segment and `JoinConvex` at every node. -/
def F_5_7_8.Spec (d : Design) : Prop :=
  d.withRole .frontHoop ≠ [] ∧ ∀ m ∈ d.withRole .frontHoop, ∃ σs ∈ signs, m.segments ≠ [] ∧
    (∀ s ∈ m.segments, SegConvex d σs.1 σs.2 s) ∧ ∀ p ∈ m.segments.zip m.segments.tail, JoinConvex d σs.1 p

theorem hoopConvex_spec {d : Design} {m : Member} (h : hoopConvex d m = true) : ∃ σs ∈ signs, m.segments ≠ [] ∧
    (∀ s ∈ m.segments, SegConvex d σs.1 σs.2 s) ∧ ∀ p ∈ m.segments.zip m.segments.tail, JoinConvex d σs.1 p := by
  simp only [hoopConvex, List.any_eq_true] at h
  obtain ⟨σs, hm, hc⟩ := h
  simp only [hoopConvexWith, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at hc
  exact ⟨σs, hm, hc.1.1, hc.1.2, hc.2⟩

theorem F_5_7_8.decides (d : Design) : Decides (F_5_7_8.decide d) (F_5_7_8.Spec d) := by
  show Decides (if !(d.withRole .frontHoop).isEmpty && (d.withRole .frontHoop).all (hoopConvex d) then .yes
    else .unknown) _
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    exact ⟨fun _ => ⟨h.1, fun m hm => hoopConvex_spec (h.2 m hm)⟩, fun h => nomatch h⟩
  · exact Decides.unknown _

end Chassis
