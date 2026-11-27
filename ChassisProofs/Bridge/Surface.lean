import ChassisProofs.Bridge.Geometry

/-!
# Surface extremes: the checker's intervals contain the real values
-/

namespace Chassis

open Interval

theorem Dir.dotR_add_smul (e : Dir) (a u : RV) (t : ℝ) :
    e.dotR (a + RV.smul t u) = e.dotR a + t * e.dotR u := by
  cases e with
  | mk ax ng => cases ax <;> cases ng <;> simp [Dir.dotR, RV.smul] <;> ring

theorem Dir.dotR_sub (e : Dir) (a b : RV) : e.dotR (a - b) = e.dotR a - e.dotR b := by
  cases e with
  | mk ax ng => cases ax <;> cases ng <;> simp [Dir.dotR] <;> ring

/-- A coordinate is at most the length. -/
theorem Dir.dotR_le_sqrt (e : Dir) (v : RV) : e.dotR v ≤ Real.sqrt (RV.normSq v) := by
  rw [RV.normSq_eq]
  have key : ∀ c : ℝ, c ^ 2 ≤ v.x ^ 2 + v.y ^ 2 + v.z ^ 2 → c ≤ Real.sqrt (v.x ^ 2 + v.y ^ 2 + v.z ^ 2) :=
    fun c h => Real.le_sqrt_of_sq_le h
  rcases e with ⟨ax, ng⟩
  cases ax <;> cases ng <;> simp [Dir.dotR] <;> apply key <;>
    nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

theorem kR_nonneg (e : Dir) (t : RV) : 0 ≤ kR e t := Real.sqrt_nonneg _

/-- A vector normal to `n` reaches at most `|w|·k(e, n)` in direction `e`
(Cauchy–Schwarz in the plane normal to `n`). -/
theorem Dir.dotR_le_inPlane (e : Dir) (w n : RV) (h : RV.dot w n = 0) :
    e.dotR w ≤ Real.sqrt (RV.normSq w) * kR e n := by
  by_cases hn : RV.normSq n = 0
  · have : kR e n = 1 := by unfold kR; rw [hn, div_zero, sub_zero, Real.sqrt_one]
    rw [this, mul_one]; exact Dir.dotR_le_sqrt e w
  · have hpos : 0 < RV.normSq n := lt_of_le_of_ne (RV.normSq_nonneg n) (Ne.symm hn)
    have key : (e.dotR w) ^ 2 ≤ RV.normSq w * (1 - (e.dotR n) ^ 2 / RV.normSq n) := by
      rw [show RV.normSq w * (1 - (e.dotR n) ^ 2 / RV.normSq n) =
          (RV.normSq w * RV.normSq n - (e.dotR n) ^ 2 * RV.normSq w) / RV.normSq n by field_simp]
      rw [le_div_iff₀ hpos]
      unfold RV.dot at h
      have hx : (w.x * n.x) ^ 2 = (w.y * n.y + w.z * n.z) ^ 2 := by
        rw [show w.x * n.x = -(w.y * n.y + w.z * n.z) by linarith]; ring
      have hy : (w.y * n.y) ^ 2 = (w.x * n.x + w.z * n.z) ^ 2 := by
        rw [show w.y * n.y = -(w.x * n.x + w.z * n.z) by linarith]; ring
      have hz : (w.z * n.z) ^ 2 = (w.x * n.x + w.y * n.y) ^ 2 := by
        rw [show w.z * n.z = -(w.x * n.x + w.y * n.y) by linarith]; ring
      rw [RV.normSq_eq, RV.normSq_eq]
      rcases e with ⟨ax, ng⟩
      cases ax <;> cases ng <;> simp only [Dir.dotR, ite_true, ite_false, Bool.false_eq_true] <;>
        nlinarith [sq_nonneg (w.y * n.z - w.z * n.y), sq_nonneg (w.x * n.z - w.z * n.x),
          sq_nonneg (w.x * n.y - w.y * n.x)]
    calc e.dotR w ≤ |e.dotR w| := le_abs_self _
      _ = Real.sqrt ((e.dotR w) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (RV.normSq w * (1 - (e.dotR n) ^ 2 / RV.normSq n)) := Real.sqrt_le_sqrt key
      _ = Real.sqrt (RV.normSq w) * kR e n := by unfold kR; rw [Real.sqrt_mul (RV.normSq_nonneg w)]

theorem kR_le_one (e : Dir) (t : RV) : kR e t ≤ 1 := by
  unfold kR
  rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
  apply Real.sqrt_le_sqrt
  have : 0 ≤ (e.dotR t) ^ 2 / RV.normSq t := div_nonneg (sq_nonneg _) (RV.normSq_nonneg t)
  linarith

theorem rho_k_le (ρ : ℝ) (e : Dir) (t : RV) : ρ * kR e t ≤ |ρ| := by
  have h0 := kR_nonneg e t
  have h1 := kR_le_one e t
  calc ρ * kR e t ≤ |ρ| * kR e t := mul_le_mul_of_nonneg_right (le_abs_self ρ) h0
    _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ρ)
    _ = |ρ| := mul_one _

theorem holds_crossK (e : Dir) (t : Vec3) : Holds (crossK e t) (kR e t.toR) := by
  unfold crossK kR
  dsimp only
  by_cases h : t.normSq = 0
  · have hR : RV.normSq t.toR = 0 := by rw [← Vec3.cast_normSq]; exact_mod_cast h
    simp only [h, ite_true, hR, div_zero, sub_zero, Real.sqrt_one]
    simpa using holds_exact 1
  · simp only [h, ite_false]
    have hR : RV.normSq t.toR ≠ 0 := by rw [← Vec3.cast_normSq]; exact_mod_cast h
    convert holds_sqrt ((t.normSq - (e.dot t) ^ 2) / t.normSq) using 2
    push_cast [Vec3.cast_normSq, Dir.cast_dot]
    field_simp

theorem rabs_cast (q : ℚ) : ((rabs q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold rabs
  split
  · rename_i h; have : (q : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg this]; push_cast; ring
  · rename_i h; have : 0 ≤ (q : ℝ) := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg this]

theorem holds_edgeI (e : Dir) (ρ : ℚ) (p t : Vec3) : Holds (edgeI e ρ p t) (edgeR e ρ p.toR t.toR) := by
  unfold edgeI edgeR
  have := holds_add (holds_exact (e.dot p)) (holds_scale ρ (holds_crossK e t))
  rwa [Dir.cast_dot] at this

/-! ## One piece -/

/-- Every value is at most `I.hi`, and some value is at least `I.lo`. -/
def SetBound (S : Set ℝ) (I : Interval) : Prop := (∀ v ∈ S, v ≤ (I.hi : ℝ)) ∧ ∃ v ∈ S, (I.lo : ℝ) ≤ v

def pieceVals (d : Design) (e : Dir) (ρ : ℚ) (s : Segment) : Set ℝ :=
  {v | ∃ p ∈ pieceSet d s, v = edgeR e ρ p (tangentR d s p)}

theorem pieceBound (d : Design) (e : Dir) (ρ : ℚ) (s : Segment) :
    SetBound (pieceVals d e ρ s) (pieceSupI d e ρ s) := by
  cases s with
  | line i j =>
    set a := Segment.a d (.line i j)
    set b := Segment.b d (.line i j)
    have hk := holds_add (holds_exact (max (e.dot a) (e.dot b))) (holds_scale ρ (holds_crossK e (b - a)))
    have htan : ∀ p, tangentR d (.line i j) p = (b - a).toR := fun _ => rfl
    have hmax : ((max (e.dot a) (e.dot b) : ℚ) : ℝ) = max (e.dotR a.toR) (e.dotR b.toR) := by
      push_cast [Dir.cast_dot]; rfl
    unfold pieceSupI pieceVals pieceSet
    simp only
    rw [hmax] at hk
    constructor
    · rintro v ⟨p, ⟨t, ht0, ht1, rfl⟩, rfl⟩
      unfold edgeR
      rw [htan, Dir.dotR_add_smul, Dir.dotR_sub]
      have : e.dotR a.toR + t * (e.dotR b.toR - e.dotR a.toR) ≤ max (e.dotR a.toR) (e.dotR b.toR) := by
        rcases le_total (e.dotR a.toR) (e.dotR b.toR) with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      linarith [hk.2]
    · rcases le_total (e.dotR a.toR) (e.dotR b.toR) with h | h
      · refine ⟨_, ⟨b.toR, ⟨1, zero_le_one, le_refl 1, by ext <;> simp [RV.smul] <;> rfl⟩, rfl⟩, ?_⟩
        unfold edgeR; rw [htan]
        rw [max_eq_right h] at hk; linarith [hk.1]
      · refine ⟨_, ⟨a.toR, ⟨0, le_refl 0, zero_le_one, by ext <;> simp [RV.smul] <;> rfl⟩, rfl⟩, ?_⟩
        unfold edgeR; rw [htan]
        rw [max_eq_left h] at hk; linarith [hk.1]
  | arc i v j =>
    set a := Segment.a d (.arc i v j)
    set b := Segment.b d (.arc i v j)
    have ha := holds_edgeI e ρ a ((Segment.arc i v j).tangentAt d a)
    have hb := holds_edgeI e ρ b ((Segment.arc i v j).tangentAt d b)
    rw [← tangentR_toR] at ha hb
    have hR := holds_sqrt (Segment.radius2 d (.arc i v j))
    unfold pieceSupI pieceVals
    simp only
    constructor
    · rintro w ⟨p, hp, rfl⟩
      push_cast [rabs_cast, Dir.cast_dot]
      rcases hp with rfl | rfl | ⟨hcirc, hplane, _⟩
      · have := ha.2; exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
      · have := hb.2; exact le_trans this (le_max_right _ _)
      · -- e·p ≤ e·c + |p − c|·min(1, k(e, n)) ≤ e·c + min(R, R·k), and ρ·k ≤ |ρ|
        set c := (Segment.center d (.arc i v j)).toR
        have h1 : e.dotR p ≤ e.dotR c + Real.sqrt (RV.normSq (p - c)) := by
          have := Dir.dotR_le_sqrt e (p - c); rw [Dir.dotR_sub] at this; linarith
        have h1' : e.dotR p ≤ e.dotR c +
            Real.sqrt (RV.normSq (p - c)) * kR e (Segment.axisN d (.arc i v j)).toR := by
          have := Dir.dotR_le_inPlane e (p - c) (Segment.axisN d (.arc i v j)).toR hplane
          rw [Dir.dotR_sub] at this; linarith
        have hRr : Real.sqrt (RV.normSq (p - c)) ≤ ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) := by
          have : RV.normSq (p - c) = ((Segment.radius2 d (.arc i v j) : ℚ) : ℝ) := by
            have hc : c = (circumcentre a v b).toR := rfl
            rw [hc, hcirc]; unfold Segment.radius2; rw [Vec3.cast_normSq, Vec3.toR_sub]; rfl
          rw [this]; exact hR.2
        have hK := (holds_crossK e (Segment.axisN d (.arc i v j))).2
        have hmul : Real.sqrt (RV.normSq (p - c)) * kR e (Segment.axisN d (.arc i v j)).toR ≤
            ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) *
              ((crossK e (Segment.axisN d (.arc i v j))).hi : ℝ) :=
          mul_le_mul hRr hK (kR_nonneg _ _) (le_trans (Real.sqrt_nonneg _) hRr)
        have h3 := rho_k_le (ρ : ℝ) e (tangentR d (.arc i v j) p)
        have hmin : e.dotR p ≤ e.dotR c + min ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ)
            (((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) *
              ((crossK e (Segment.axisN d (.arc i v j))).hi : ℝ)) := by
          rcases min_cases ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ)
              (((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) *
                ((crossK e (Segment.axisN d (.arc i v j))).hi : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rw [hm] <;> linarith
        unfold edgeR
        refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
        linarith
    · have hlo : (((max (edgeI e ρ a ((Segment.arc i v j).tangentAt d a)).lo
          (edgeI e ρ b ((Segment.arc i v j).tangentAt d b)).lo) : ℚ) : ℝ) =
          max ((edgeI e ρ a ((Segment.arc i v j).tangentAt d a)).lo : ℝ)
            ((edgeI e ρ b ((Segment.arc i v j).tangentAt d b)).lo : ℝ) := by push_cast; rfl
      show ∃ v_1 ∈ _, (((max (edgeI e ρ a ((Segment.arc i v j).tangentAt d a)).lo
          (edgeI e ρ b ((Segment.arc i v j).tangentAt d b)).lo) : ℚ) : ℝ) ≤ v_1
      rw [hlo]
      rcases le_total ((edgeI e ρ a ((Segment.arc i v j).tangentAt d a)).lo : ℝ)
        ((edgeI e ρ b ((Segment.arc i v j).tangentAt d b)).lo : ℝ) with h | h
      · refine ⟨_, ⟨b.toR, b_mem_pieceSet d (.arc i v j), rfl⟩, ?_⟩
        rw [max_eq_right h]; exact hb.1
      · refine ⟨_, ⟨a.toR, a_mem_pieceSet d (.arc i v j), rfl⟩, ?_⟩
        rw [max_eq_left h]; exact ha.1

/-! ## Several pieces -/

theorem setBound_maxIs : ∀ (l : List (Set ℝ × Interval)), l ≠ [] → (∀ x ∈ l, SetBound x.1 x.2) →
    SetBound {v | ∃ x ∈ l, v ∈ x.1} (maxIs (l.map (·.2)))
  | [], h, _ => absurd rfl h
  | [x], _, hb => by
    simp only [List.map_cons, List.map_nil, maxIs]
    obtain ⟨h1, w, hw, hlo⟩ := hb x (by simp)
    exact ⟨fun v ⟨y, hy, hv⟩ => by simp at hy; subst hy; exact h1 v hv, w, ⟨x, by simp, hw⟩, hlo⟩
  | x :: y :: rest, _, hb => by
    have ih := setBound_maxIs (y :: rest) (by simp) (fun z hz => hb z (by simp [hz]))
    obtain ⟨h1, w, hw, hlo⟩ := hb x (by simp)
    obtain ⟨g1, w', hw', hlo'⟩ := ih
    set M := maxIs ((y :: rest).map (·.2))
    have hM : maxIs ((x :: y :: rest).map (·.2)) = Interval.max x.2 M := rfl
    rw [hM]
    have hhi : ((Interval.max x.2 M).hi : ℝ) = max (x.2.hi : ℝ) (M.hi : ℝ) := by
      simp [Interval.max]
    have hlo2 : ((Interval.max x.2 M).lo : ℝ) = max (x.2.lo : ℝ) (M.lo : ℝ) := by
      simp [Interval.max]
    constructor
    · rintro v ⟨z, hz, hv⟩
      rw [hhi]
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact le_trans (h1 v hv) (le_max_left _ _)
      · exact le_trans (g1 v ⟨z, by simp only [List.mem_cons]; exact hz, hv⟩) (le_max_right _ _)
    · rw [hlo2]
      rcases le_total (x.2.lo : ℝ) (M.lo : ℝ) with h | h
      · obtain ⟨z, hz, hv⟩ := hw'
        exact ⟨w', ⟨z, by simp only [List.mem_cons] at hz ⊢; exact Or.inr hz, hv⟩, by rw [max_eq_right h]; exact hlo'⟩
      · exact ⟨w, ⟨x, by simp, hw⟩, by rw [max_eq_left h]; exact hlo⟩

theorem holds_pairsSupI (d : Design) (e : Dir) (l : List (ℚ × Segment)) :
    Holds (pairsSupI d e l) (supOver d e l) := by
  unfold pairsSupI supOver
  by_cases hl : l = []
  · subst hl
    have : pairsVals d e [] = ∅ := by ext v; simp [pairsVals]
    rw [this, Real.sSup_empty]
    simpa [maxIs] using holds_exact 0
  · have hb := setBound_maxIs (l.map fun x => (pieceVals d e x.1 x.2, pieceSupI d e x.1 x.2))
      (by simpa using hl) (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact pieceBound d e x.1 x.2)
    have hmap : (l.map fun x => (pieceVals d e x.1 x.2, pieceSupI d e x.1 x.2)).map (·.2) =
        l.map fun x => pieceSupI d e x.1 x.2 := by simp [List.map_map]
    rw [hmap] at hb
    have hset : {v | ∃ x ∈ l.map (fun x => (pieceVals d e x.1 x.2, pieceSupI d e x.1 x.2)), v ∈ x.1} =
        pairsVals d e l := by
      ext v; simp [pairsVals, pieceVals]
    rw [hset] at hb
    obtain ⟨hhi, w, hw, hlo⟩ := hb
    have hbdd : BddAbove (pairsVals d e l) := ⟨_, hhi⟩
    exact ⟨le_trans hlo (le_csSup hbdd hw), csSup_le ⟨w, hw⟩ hhi⟩

theorem holds_topI (d : Design) (ms : List Member) : Holds (topI d ms) (topR d ms) :=
  holds_pairsSupI d .up _

theorem holds_bottomI (d : Design) (ms : List Member) : Holds (bottomI d ms) (bottomR d ms) := by
  have := holds_scale (-1) (holds_pairsSupI d .down (membersPairs 1 ms))
  unfold bottomI bottomR; push_cast at this; simpa using this

theorem holds_topEdgeMinI (d : Design) (ms : List Member) : Holds (topEdgeMinI d ms) (topEdgeMinR d ms) := by
  have := holds_scale (-1) (holds_pairsSupI d .down (membersPairs (-1) ms))
  unfold topEdgeMinI topEdgeMinR; push_cast at this; simpa using this

theorem holds_swTop (sw : SteeringWheel) : Holds sw.topI sw.topR := holds_edgeI _ _ _ _
theorem holds_swFront (sw : SteeringWheel) : Holds sw.frontI sw.frontR := holds_edgeI _ _ _ _

end Chassis
