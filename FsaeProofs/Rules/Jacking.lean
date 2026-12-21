import ChassisProofs.Rules.Bodywork

/-! # VE.2.1.2 Jacking Point and IC.7.2.2 Exhaust Outlet: statements and proofs -/

namespace Chassis

/-! ## The Jacking Point tube runs along y -/

theorem jack?_spec {d : Design} {t : JackTube} (h : jack? d = some t) :
    t.m ∈ d.members ∧ ∃ i j, t.m.segments = [.line i j] ∧ (d.pos i).x = (d.pos j).x ∧
      (d.pos i).z = (d.pos j).z ∧ (d.pos i).y ≠ (d.pos j).y := by
  unfold jack? at h
  split at h
  · rename_i b _
    split at h
    · rename_i t' hl
      cases h
      have hm : t ∈ d.members.filterMap (jackMatch d b) := by rw [hl]; simp
      obtain ⟨m, hmem, hj⟩ := List.mem_filterMap.mp hm
      unfold jackMatch at hj
      split at hj
      · rename_i i j hs
        dsimp only at hj
        split at hj
        · rename_i hc
          cases hj
          exact ⟨hmem, i, j, hs, hc.1, hc.2.1, hc.2.2.1⟩
        · cases hj
      · cases hj
    · cases h
  · cases h

def VE_2_1_2_d.Spec (d : Design) : Prop :=
  ∀ t, jack? d = some t → ∃ i j, t.m.segments = [.line i j] ∧ (d.pos i).x = (d.pos j).x ∧
    (d.pos i).z = (d.pos j).z ∧ (d.pos i).y ≠ (d.pos j).y

theorem VE_2_1_2_d.decides (d : Design) : Decides (VE_2_1_2_d.decide d) (VE_2_1_2_d.Spec d) := by
  show Decides (match jack? d with | some _ => .yes | none => .unknown) _
  unfold VE_2_1_2_d.Spec
  cases h : jack? d with
  | none => exact Decides.unknown _
  | some t =>
    refine ⟨fun _ t' ht' => ?_, fun e => nomatch e⟩
    cases ht'
    exact (jack?_spec h).2

def VE_2_1_2_e.Spec (d : Design) : Prop :=
  match jack? d with
  | some t => 25 ≤ t.m.profile.od ∧ t.m.profile.od ≤ 30 ∧ t.m.profile.shape = .round
  | none => True

theorem VE_2_1_2_e.decides (d : Design) : Decides (VE_2_1_2_e.decide d) (VE_2_1_2_e.Spec d) := by
  show Decides (match jack? d with
    | some t => Tri.ofBool (decide (25 ≤ t.m.profile.od ∧ t.m.profile.od ≤ 30 ∧ t.m.profile.shape = .round))
    | none => .unknown) _
  unfold VE_2_1_2_e.Spec
  rcases jack? d with _ | t
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

def VE_2_1_2_h.Spec (d : Design) : Prop :=
  match jack? d with
  | some t => 75 ≤ t.z - t.r
  | none => True

theorem VE_2_1_2_h.decides (d : Design) : Decides (VE_2_1_2_h.decide d) (VE_2_1_2_h.Spec d) := by
  show Decides (match jack? d with
    | some t => Tri.ofBool (decide (75 ≤ t.z - t.r))
    | none => .unknown) _
  unfold VE_2_1_2_h.Spec
  rcases jack? d with _ | t
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

/-! ## Open regions and obstacles -/

def lowR : Option ℚ → ℝ → Prop
  | none, _ => True
  | some a, v => (a : ℝ) < v

def highR : Option ℚ → ℝ → Prop
  | none, _ => True
  | some b, v => v < (b : ℝ)

def ORegion.Mem (R : ORegion) (q : RV) : Prop :=
  lowR R.xlo q.x ∧ highR R.xhi q.x ∧ (R.ylo : ℝ) < q.y ∧ q.y < (R.yhi : ℝ) ∧ lowR R.zlo q.z ∧ highR R.zhi q.z

def InBoxV (lo hi : Vec3) (q : RV) : Prop :=
  (lo.x : ℝ) ≤ q.x ∧ q.x ≤ hi.x ∧ (lo.y : ℝ) ≤ q.y ∧ q.y ≤ hi.y ∧ (lo.z : ℝ) ≤ q.z ∧ q.z ≤ hi.z

theorem belowO_of {a : Option ℚ} {v : ℚ} {w : ℝ} (h : lowR a w) (hw : w ≤ v) : belowO a v = true := by
  cases a with
  | none => rfl
  | some a =>
    simp only [belowO, decide_eq_true_eq]
    exact_mod_cast lt_of_lt_of_le (show (a : ℝ) < w from h) hw

theorem aboveO_of {b : Option ℚ} {v : ℚ} {w : ℝ} (h : highR b w) (hw : (v : ℝ) ≤ w) : aboveO b v = true := by
  cases b with
  | none => rfl
  | some b =>
    simp only [aboveO, decide_eq_true_eq]
    exact_mod_cast lt_of_le_of_lt hw (show w < (b : ℝ) from h)

/-- A point of the box in the region makes `boxMeets` true. -/
theorem boxMeets_of (R : ORegion) (b : Box) (q : RV) (hb : InBoxV b.lo b.hi q) (hR : R.Mem q) :
    boxMeets R b = true := by
  obtain ⟨x1, x2, y1, y2, z1, z2⟩ := hb
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hR
  unfold boxMeets
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨belowO_of r1 x2, aboveO_of r2 x1⟩, ?_, ?_⟩, belowO_of r5 z2⟩, aboveO_of r6 z1⟩
  · exact_mod_cast lt_of_lt_of_le r3 y2
  · exact_mod_cast lt_of_le_of_lt y1 r4

theorem clearIn_spec {obs : List Box} {R : ORegion} (h : clearIn obs R = true) :
    ∀ b ∈ obs, ∀ q, InBoxV b.lo b.hi q → ¬ R.Mem q := by
  intro b hb q hq hR
  unfold clearIn at h
  have := List.all_eq_true.mp h b hb
  rw [boxMeets_of R b q hq hR] at this
  simp at this

/-- `q` lies within `m.r` of a point of `m`'s centreline (a ball swept along it, which holds the tube). -/
def InBall (d : Design) (m : Member) (q : RV) : Prop :=
  ∃ s ∈ m.segments, ∃ p ∈ pieceSet d s, RV.normSq (q - p) ≤ (m.r : ℝ) ^ 2

theorem piece_le (d : Design) (e : Dir) (s : Segment) {p : RV} (hp : p ∈ pieceSet d s) :
    e.dotR p ≤ ((pieceSupI d e 0 s).hi : ℝ) :=
  (pieceBound d e 0 s).1 _ ⟨p, hp, by simp [edgeR]⟩

theorem le_absQ {a r : ℝ} (h : a ^ 2 ≤ r ^ 2) : a ≤ max r (-r) := by
  by_contra hc
  push_neg at hc
  nlinarith [le_max_left r (-r), le_max_right r (-r)]

theorem inBall_box (d : Design) (m : Member) (q : RV) (h : InBall d m q) :
    ∃ b ∈ tubeBoxes d m, InBoxV b.lo b.hi q := by
  obtain ⟨s, hs, p, hp, hn⟩ := h
  refine ⟨pieceBallBox d m.id m.r s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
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

/-- Nothing that can block the Jacking Point meets region `R`. -/
def RegionClear (d : Design) (t : JackTube) (R : ORegion) : Prop :=
  (∀ p ∈ d.parts, p.role ≠ .jackingPoint → ∀ q, InBoxV p.min p.max q → ¬ R.Mem q) ∧
  (∀ n ∈ d.points, ¬ R.Mem n.at_.toR) ∧
  (∀ m ∈ d.members, m ≠ t.m → ∀ q, InBall d m q → ¬ R.Mem q)

theorem regionClear_of (d : Design) (t : JackTube) (R : ORegion) (h : clearIn (jackObstacles d t) R = true) :
    RegionClear d t R := by
  have H := clearIn_spec h
  refine ⟨fun p hp hr q hq => H ⟨p.name, p.min, p.max⟩ ?_ q hq, fun n hn => H ⟨n.name, n.at_, n.at_⟩ ?_ _ ?_,
    fun m hm hne q hq => ?_⟩
  · simp only [jackObstacles, List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inl (Or.inl ⟨p, ⟨hp, by simpa using hr⟩, rfl⟩)
  · simp only [jackObstacles, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨n, hn, rfl⟩)
  · simp [InBoxV]
  · obtain ⟨b, hb, hq'⟩ := inBall_box d m q hq
    refine H b ?_ q hq'
    simp only [jackObstacles, List.mem_append, List.mem_flatMap, List.mem_filter]
    exact Or.inr ⟨m, ⟨hm, by simpa using hne⟩, hb⟩

theorem findWindow_spec {t : JackTube} {obs : List Box} {L : ℚ} {R : ℚ → ORegion} {y1 : ℚ}
    (h : findWindow t obs L R = some y1) : t.ya ≤ y1 ∧ y1 + L ≤ t.yb ∧ clearIn obs (R y1) = true := by
  unfold findWindow at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

def VE_2_1_2_f.Spec (d : Design) : Prop :=
  match jack? d with
  | some t => ∃ y1 : ℚ, t.ya ≤ y1 ∧ y1 + 280 ≤ t.yb ∧ RegionClear d t (underRegion t y1)
  | none => True

theorem VE_2_1_2_f.decides (d : Design) : Decides (VE_2_1_2_f.decide d) (VE_2_1_2_f.Spec d) := by
  show Decides (match jack? d with
    | some t => if (findWindow t (jackObstacles d t) 280 (underRegion t)).isSome then .yes else .unknown
    | none => .unknown) _
  unfold VE_2_1_2_f.Spec
  rcases jack? d with _ | t
  · exact Decides.unknown _
  · show Decides (if (findWindow t (jackObstacles d t) 280 (underRegion t)).isSome then .yes else .unknown) _
    split
    · rename_i hs
      obtain ⟨y1, hy⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨a, b, c⟩ := findWindow_spec hy
      exact ⟨fun _ => ⟨y1, a, b, regionClear_of d t _ c⟩, fun e => nomatch e⟩
    · exact Decides.unknown _

def VE_2_1_2_g.Spec (d : Design) : Prop :=
  match jack? d with
  | some t => ∃ y1 : ℚ, t.ya ≤ y1 ∧ y1 + 300 ≤ t.yb ∧ RegionClear d t (behindRegion t y1)
  | none => True

theorem VE_2_1_2_g.decides (d : Design) : Decides (VE_2_1_2_g.decide d) (VE_2_1_2_g.Spec d) := by
  show Decides (match jack? d with
    | some t => if (findWindow t (jackObstacles d t) 300 (behindRegion t)).isSome then .yes else .unknown
    | none => .unknown) _
  unfold VE_2_1_2_g.Spec
  rcases jack? d with _ | t
  · exact Decides.unknown _
  · show Decides (if (findWindow t (jackObstacles d t) 300 (behindRegion t)).isSome then .yes else .unknown) _
    split
    · rename_i hs
      obtain ⟨y1, hy⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨a, b, c⟩ := findWindow_spec hy
      exact ⟨fun _ => ⟨y1, a, b, regionClear_of d t _ c⟩, fun e => nomatch e⟩
    · exact Decides.unknown _

/-! ## i: the lift -/

/-- `K < √A · X`, exactly. -/
theorem sqrtMulGt_iff (A X K : ℚ) (hA : 0 ≤ A) :
    sqrtMulGt A X K = true ↔ (K : ℝ) < Real.sqrt A * X := by
  have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA
  have hs := Real.sqrt_nonneg (A : ℝ)
  have hss := Real.sq_sqrt hA'
  unfold sqrtMulGt
  split
  · rename_i hX
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    simp only [decide_eq_true_eq]
    constructor
    · rintro (hK | hK)
      · have hK' : (K : ℝ) < 0 := by exact_mod_cast hK
        nlinarith [mul_nonneg hs hX'.le]
      · have hK' : (K : ℝ) ^ 2 < A * X ^ 2 := by exact_mod_cast hK
        by_contra hc
        push_neg at hc
        have h0 : 0 ≤ Real.sqrt A * X := mul_nonneg hs hX'.le
        have : (Real.sqrt A * X) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ h0 hc 2
        nlinarith
    · intro h
      by_cases hK : K < 0
      · exact Or.inl hK
      · right
        have hK' : (0 : ℝ) ≤ K := by exact_mod_cast not_lt.mp hK
        have : (K : ℝ) ^ 2 < (Real.sqrt A * X) ^ 2 := pow_lt_pow_left₀ h hK' two_ne_zero
        have e : (Real.sqrt A * X) ^ 2 = A * X ^ 2 := by rw [mul_pow, hss]
        exact_mod_cast (e ▸ this)
  · split
    · rename_i _ hX
      subst hX
      simp
    · rename_i hX1 hX2
      have hX' : (X : ℝ) < 0 := by
        have : X < 0 := lt_of_le_of_ne (not_lt.mp hX1) hX2
        exact_mod_cast this
      simp only [decide_eq_true_eq]
      have e : (Real.sqrt A * X) ^ 2 = A * X ^ 2 := by rw [mul_pow, hss]
      have hn : Real.sqrt A * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hX'.le
      constructor
      · rintro ⟨hK, hK2⟩
        have hK' : (K : ℝ) < 0 := by exact_mod_cast hK
        have hK2' : (A : ℝ) * X ^ 2 < K ^ 2 := by exact_mod_cast hK2
        rw [← e] at hK2'
        nlinarith
      · intro h
        have hK' : (K : ℝ) < 0 := lt_of_lt_of_le h hn
        refine ⟨by exact_mod_cast hK', ?_⟩
        have : (Real.sqrt A * X) ^ 2 < (K : ℝ) ^ 2 := by nlinarith
        rw [e] at this
        exact_mod_cast this

/-- Cosine and sine of the tilt that puts the tube centre at height ρ (tube bottom at 200). -/
noncomputable def Lift.S (L : Lift) : ℝ := Real.sqrt (L.A : ℝ)
noncomputable def Lift.cosR (L : Lift) : ℝ := ((L.v : ℝ) * L.ρ - L.u * L.S) / L.D2
noncomputable def Lift.sinR (L : Lift) : ℝ := (-(L.u : ℝ) * L.ρ - L.v * L.S) / L.D2
/-- Height above the tilted ground of the point (uq, vq) measured from the pivot. -/
noncomputable def Lift.height (L : Lift) (uq vq : ℝ) : ℝ := vq * L.cosR - uq * L.sinR

theorem Lift.D2_pos (L : Lift) (h : L.ok) : (0 : ℝ) < L.D2 := by
  have : (0 : ℚ) < L.D2 := by unfold Lift.D2; nlinarith [h.1, sq_nonneg L.v]
  exact_mod_cast this

theorem Lift.S_sq (L : Lift) (h : L.ok) : L.S ^ 2 = (L.D2 : ℝ) - L.ρ ^ 2 := by
  unfold Lift.S
  rw [Real.sq_sqrt (by exact_mod_cast h.2.le)]
  simp [Lift.A]

/-- The tilt is a rotation. -/
theorem Lift.cos_sq_add_sin_sq (L : Lift) (h : L.ok) : L.cosR ^ 2 + L.sinR ^ 2 = 1 := by
  have hD := L.D2_pos h
  have hS := L.S_sq h
  have hD2 : (L.D2 : ℝ) = (L.u : ℝ) ^ 2 + (L.v : ℝ) ^ 2 := by simp [Lift.D2]
  unfold Lift.cosR Lift.sinR
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
  have : ((L.v : ℝ) * L.ρ - L.u * L.S) ^ 2 + (-(L.u : ℝ) * L.ρ - L.v * L.S) ^ 2 =
      ((L.u : ℝ) ^ 2 + L.v ^ 2) * (L.ρ ^ 2 + L.S ^ 2) := by ring
  rw [this, hS, ← hD2]; ring

/-- After the tilt the tube centre is at height ρ = 200 + r, so the tube's bottom is at 200. -/
theorem Lift.height_tube (L : Lift) (h : L.ok) : L.height L.u L.v = L.ρ := by
  have hD := L.D2_pos h
  have hD2 : (L.D2 : ℝ) = (L.u : ℝ) ^ 2 + (L.v : ℝ) ^ 2 := by simp [Lift.D2]
  unfold Lift.height Lift.cosR Lift.sinR
  field_simp
  rw [hD2]; ring

theorem Lift.clears_iff (L : Lift) (h : L.ok) (uq vq R : ℚ) :
    L.clears uq vq R = true ↔ (R : ℝ) < L.height uq vq := by
  have hD := L.D2_pos h
  unfold Lift.clears
  rw [sqrtMulGt_iff _ _ _ h.2.le]
  have e : L.height uq vq = (L.ρ * (L.u * uq + L.v * vq) + L.S * (uq * L.v - L.u * vq)) / L.D2 := by
    unfold Lift.height Lift.cosR Lift.sinR
    field_simp
    ring
  rw [e, lt_div_iff₀ hD]
  unfold Lift.S
  push_cast
  constructor <;> intro hh <;> linarith

def VE_2_1_2_i.Spec (d : Design) : Prop :=
  match jack? d, pivotX? d, rearDroop? d with
  | some t, some px, some ws => (liftOf t px).ok →
      ∀ wd ∈ ws, (wd.1.radius : ℝ) < (liftOf t px).height (wd.1.center.x - px : ℚ) wd.2
  | _, _, _ => True

theorem VE_2_1_2_i.decides (d : Design) : Decides (VE_2_1_2_i.decide d) (VE_2_1_2_i.Spec d) := by
  show Decides (match jack? d, pivotX? d, rearDroop? d with
    | some t, some px, some ws =>
      let L := liftOf t px
      if L.ok then Tri.ofBool (ws.all (wheelClears L px)) else .unknown
    | _, _, _ => .unknown) _
  unfold VE_2_1_2_i.Spec
  rcases jack? d with _ | t <;> rcases pivotX? d with _ | px <;> rcases rearDroop? d with _ | ws
  all_goals try exact Decides.unknown _
  dsimp only
  split
  · rename_i hok
    apply Decides.ofBool
    simp only [List.all_eq_true, wheelClears, Lift.clears_iff _ hok]
    exact ⟨fun h _ => h, fun h => h hok⟩
  · exact Decides.unknown _

/-! ## IC.7.2.2 -/

def IC_7_2_2_a.Spec (d : Design) : Prop := ∀ o ∈ outlets d, ∀ x ∈ rearXs d, x - 450 ≤ o.at_.x

theorem IC_7_2_2_a.decides (d : Design) : Decides (IC_7_2_2_a.decide d) (IC_7_2_2_a.Spec d) := by
  show Decides (if (outlets d).isEmpty || (rearXs d).isEmpty then .unknown
    else Tri.ofBool ((outlets d).all (outletAftOK d))) _
  split
  · exact Decides.unknown _
  · apply Decides.ofBool
    simp [List.all_eq_true, outletAftOK, IC_7_2_2_a.Spec]

def IC_7_2_2_b.Spec (d : Design) : Prop := ∀ o ∈ outlets d, o.at_.z ≤ 600

theorem IC_7_2_2_b.decides (d : Design) : Decides (IC_7_2_2_b.decide d) (IC_7_2_2_b.Spec d) := by
  show Decides (if (outlets d).isEmpty then .unknown
    else Tri.ofBool ((outlets d).all fun o => decide (o.at_.z ≤ (600 : Rat)))) _
  split
  · exact Decides.unknown _
  · apply Decides.ofBool
    simp [List.all_eq_true, IC_7_2_2_b.Spec]

end Chassis
