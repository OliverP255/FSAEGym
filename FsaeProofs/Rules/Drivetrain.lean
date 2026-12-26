import FsaeProofs.Rules.Exhaust

/-!
# Drivetrain shields and guards (T.5.2): statements and proofs

Each clause is stated on the chain and the `chainGuard` boxes. T.5.2.2.b is stated over ℝ: every
fore-aft position along the chain is spanned by some box, and some box reaches the chain's top.
-/

namespace Fsae

/-- There is a chain, a shield, and `P` holds of them. -/
def OnShield (d : Design) (P : ChainData → List Part → Prop) : Prop :=
  ∃ c, d.chain = some c ∧ guards d ≠ [] ∧ P c (guards d)

theorem onShield_decides {d : Design} {f : ChainData → List Part → Tri} {P : ChainData → List Part → Prop}
    (h : ∀ c, Decides (f c (guards d)) (P c (guards d))) : Decides (onShield d f) (OnShield d P) := by
  unfold onShield OnShield
  rcases hc : d.chain with _ | c
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · rename_i hg
      have hne : guards d ≠ [] := by simpa using hg
      exact (h c).congr ⟨fun p => ⟨c, rfl, hne, p⟩, fun ⟨c', e, _, p⟩ => by cases e; exact p⟩

/-! ## T.5.2.2.a, T.5.2.7.a declarations -/

def T_5_2_2_a.Spec (d : Design) : Prop := OnShield d fun _ gs => ∀ g ∈ gs, g.construction = some .solid

theorem T_5_2_2_a.decides (d : Design) : Decides (T_5_2_2_a.decide d) (T_5_2_2_a.Spec d) :=
  onShield_decides fun _ => Decides.all fun g _ => by
    unfold solidTri
    rcases g.construction with _ | (_ | _)
    · exact Decides.unknown _
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · exact ⟨(fun h => nomatch h), fun _ h => nomatch h⟩

def T_5_2_7_a.Spec (d : Design) : Prop := OnShield d fun _ gs => ∀ g ∈ gs, g.material = some .steel

theorem T_5_2_7_a.decides (d : Design) : Decides (T_5_2_7_a.decide d) (T_5_2_7_a.Spec d) :=
  onShield_decides fun _ => Decides.all fun g _ => by
    unfold steelTri
    rcases g.material with _ | (_ | _ | _ | _)
    · exact Decides.unknown _
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    all_goals exact ⟨(fun h => nomatch h), fun _ h => nomatch h⟩

/-! ## T.5.2.2.b -/

def CoverP (c : ChainData) (gs : List Part) : Prop :=
  (∀ x : ℝ, (c.xLo : ℝ) ≤ x → x ≤ c.xHi → ∃ g ∈ gs, (g.min.x : ℝ) ≤ x ∧ x ≤ g.max.x) ∧ ∃ g ∈ gs, c.top ≤ g.max.z

theorem spansX_iff (g : Part) (x : ℚ) : spansX g x = true ↔ g.min.x ≤ x ∧ x ≤ g.max.x := by simp [spansX]

theorem cover_decides (c : ChainData) (gs : List Part) : Decides (coverTri c gs) (CoverP c gs) := by
  have miss : ∀ x : ℚ, c.xLo ≤ x → x ≤ c.xHi → gs.all (fun g => !spansX g x) = true → ¬CoverP c gs := by
    intro x h1 h2 h ⟨hp, _⟩
    obtain ⟨g, hg, a, b⟩ := hp x (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hn := List.all_eq_true.mp h g hg
    rw [(spansX_iff g x).mpr ⟨by exact_mod_cast a, by exact_mod_cast b⟩] at hn
    exact Bool.noConfusion hn
  unfold coverTri
  split
  · rename_i h
    obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, spansX_iff, decide_eq_true_eq] at h
    refine ⟨fun _ => ⟨fun x h1 h2 => ⟨g, hg, le_trans ?_ h1, le_trans h2 ?_⟩, g, hg, h.2⟩, fun e => nomatch e⟩
    · exact_mod_cast h.1.1.1
    · exact_mod_cast h.1.2.2
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      refine ⟨(fun e => nomatch e), fun _ => ?_⟩
      rcases h.2 with h' | h'
      · exact miss _ le_rfl h.1 h'
      · exact miss _ h.1 le_rfl h'
    · split
      · rename_i h
        refine ⟨(fun e => nomatch e), fun _ ⟨_, g, hg, ht⟩ => ?_⟩
        have := List.all_eq_true.mp h g hg
        simp only [decide_eq_true_eq] at this
        exact absurd ht (not_le.mpr this)
      · exact Decides.unknown _

def T_5_2_2_b.Spec (d : Design) : Prop := OnShield d CoverP

theorem T_5_2_2_b.decides (d : Design) : Decides (T_5_2_2_b.decide d) (T_5_2_2_b.Spec d) :=
  onShield_decides fun c => cover_decides c _

/-! ## T.5.2.2.c -/

/-- Some box over the fore-aft position `x` goes down to the lowest sprocket point. -/
def LowAt (c : ChainData) (gs : List Part) (x : ℚ) : Prop :=
  ∃ g ∈ gs, (g.min.x ≤ x ∧ x ≤ g.max.x) ∧ g.min.z ≤ c.low

theorem reachesLow_iff (c : ChainData) (gs : List Part) (x : ℚ) : reachesLow c gs x = true ↔ LowAt c gs x := by
  simp only [reachesLow, LowAt, List.any_eq_true, Bool.and_eq_true, spansX_iff, decide_eq_true_eq]

def T_5_2_2_c.Spec (d : Design) : Prop := OnShield d fun c gs => LowAt c gs c.xLo ∧ LowAt c gs c.xHi

theorem T_5_2_2_c.decides (d : Design) : Decides (T_5_2_2_c.decide d) (T_5_2_2_c.Spec d) :=
  onShield_decides (f := fun c gs => Tri.ofBool (reachesLow c gs c.xLo && reachesLow c gs c.xHi))
    (P := fun c gs => LowAt c gs c.xLo ∧ LowAt c gs c.xHi) fun _ =>
    Decides.ofBool (by rw [Bool.and_eq_true, reachesLow_iff, reachesLow_iff])

/-! ## T.5.2.2.d -/

/-- The part meets the box's plan rectangle and has some of it below the box's top. -/
def UnderShieldP (g p : Part) : Prop :=
  (p.min.x ≤ g.max.x ∧ g.min.x ≤ p.max.x) ∧ (p.min.y ≤ g.max.y ∧ g.min.y ≤ p.max.y) ∧ p.min.z < g.max.z

def PointUnderP (g : Part) (p : NamedPoint) : Prop :=
  (g.min.x ≤ p.at_.x ∧ p.at_.x ≤ g.max.x) ∧ (g.min.y ≤ p.at_.y ∧ p.at_.y ≤ g.max.y) ∧ p.at_.z < g.max.z

def T_5_2_2_d.Spec (d : Design) : Prop := OnShield d fun _ gs => ∀ g ∈ gs,
  (∀ p ∈ d.parts, harmlessBelow p.role = false → ¬UnderShieldP g p) ∧
    ∀ p ∈ d.points, electricalPoint p.role = true → ¬PointUnderP g p

theorem T_5_2_2_d.decides (d : Design) : Decides (T_5_2_2_d.decide d) (T_5_2_2_d.Spec d) := by
  show Decides (onShield d fun _ gs => if gs.all (clearBelow d) then .yes else .unknown) _
  refine onShield_decides (P := fun _ gs => ∀ g ∈ gs,
    (∀ p ∈ d.parts, harmlessBelow p.role = false → ¬UnderShieldP g p) ∧
      ∀ p ∈ d.points, electricalPoint p.role = true → ¬PointUnderP g p) fun _ => ?_
  · split
    · rename_i h
      refine ⟨fun _ g hg => ?_, fun e => nomatch e⟩
      have hc := List.all_eq_true.mp h g hg
      simp only [clearBelow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
      refine ⟨fun p hp hr hb => ?_, fun p hp hr hb => ?_⟩
      · rcases hc.1 p hp with h' | h'
        · rw [hr] at h'; exact Bool.noConfusion h'
        · have : belowShield g p = true := by
            simp only [belowShield, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨hb.1.1, hb.1.2⟩, hb.2.1.1⟩, hb.2.1.2⟩, hb.2.2⟩
          rw [this] at h'; exact Bool.noConfusion h'
      · rcases hc.2 p hp with h' | h'
        · rw [hr] at h'; exact Bool.noConfusion h'
        · have : pointBelow g p = true := by
            simp only [pointBelow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨hb.1.1, hb.1.2⟩, hb.2.1.1⟩, hb.2.1.2⟩, hb.2.2⟩
          rw [this] at h'; exact Bool.noConfusion h'
    · exact Decides.unknown _

/-! ## T.5.2.7.b, T.5.2.7.c -/

def T_5_2_7_b.Spec (d : Design) : Prop := OnShield d fun c gs => ∀ g ∈ gs, 3 * c.widthMm ≤ g.max.y - g.min.y

theorem T_5_2_7_b.decides (d : Design) : Decides (T_5_2_7_b.decide d) (T_5_2_7_b.Spec d) :=
  onShield_decides fun _ => Decides.all fun _ _ => Decides.ofDecide _

def T_5_2_7_c.Spec (d : Design) : Prop :=
  OnShield d fun c gs => ∀ g ∈ gs, |(g.min.y + g.max.y) / 2 - c.planeY| ≤ onTol

theorem T_5_2_7_c.decides (d : Design) : Decides (T_5_2_7_c.decide d) (T_5_2_7_c.Spec d) :=
  onShield_decides fun c => Decides.all fun g _ => Decides.ofBool (by
    simp only [centredOn, Bool.and_eq_true, decide_eq_true_eq, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)

/-! ## Evidence -/

def T_5_2_1.Spec (_ : Design) : Prop := True
theorem T_5_2_1.decides (d : Design) : Decides (T_5_2_1.decide d) (T_5_2_1.Spec d) := Decides.unknown _
def T_5_2_5.Spec (_ : Design) : Prop := True
theorem T_5_2_5.decides (d : Design) : Decides (T_5_2_5.decide d) (T_5_2_5.Spec d) := Decides.unknown _
def T_5_2_7_d.Spec (_ : Design) : Prop := True
theorem T_5_2_7_d.decides (d : Design) : Decides (T_5_2_7_d.decide d) (T_5_2_7_d.Spec d) := Decides.unknown _
def T_5_2_9.Spec (_ : Design) : Prop := True
theorem T_5_2_9.decides (d : Design) : Decides (T_5_2_9.decide d) (T_5_2_9.Spec d) := Decides.unknown _
def T_5_2_10_a.Spec (_ : Design) : Prop := True
theorem T_5_2_10_a.decides (d : Design) : Decides (T_5_2_10_a.decide d) (T_5_2_10_a.Spec d) := Decides.unknown _
def T_5_2_10_b.Spec (_ : Design) : Prop := True
theorem T_5_2_10_b.decides (d : Design) : Decides (T_5_2_10_b.decide d) (T_5_2_10_b.Spec d) := Decides.unknown _
def T_5_2_10_c.Spec (_ : Design) : Prop := True
theorem T_5_2_10_c.decides (d : Design) : Decides (T_5_2_10_c.decide d) (T_5_2_10_c.Spec d) := Decides.unknown _
def T_3_1_8.Spec (_ : Design) : Prop := True
theorem T_3_1_8.decides (d : Design) : Decides (T_3_1_8.decide d) (T_3_1_8.Spec d) := Decides.unknown _
def IC_2_3_3_a.Spec (_ : Design) : Prop := True
theorem IC_2_3_3_a.decides (d : Design) : Decides (IC_2_3_3_a.decide d) (IC_2_3_3_a.Spec d) := Decides.unknown _
def IC_2_3_3_b.Spec (_ : Design) : Prop := True
theorem IC_2_3_3_b.decides (d : Design) : Decides (IC_2_3_3_b.decide d) (IC_2_3_3_b.Spec d) := Decides.unknown _
def IC_5_3_1_a.Spec (_ : Design) : Prop := True
theorem IC_5_3_1_a.decides (d : Design) : Decides (IC_5_3_1_a.decide d) (IC_5_3_1_a.Spec d) := Decides.unknown _
def IC_5_3_1_b.Spec (_ : Design) : Prop := True
theorem IC_5_3_1_b.decides (d : Design) : Decides (IC_5_3_1_b.decide d) (IC_5_3_1_b.Spec d) := Decides.unknown _

end Fsae
