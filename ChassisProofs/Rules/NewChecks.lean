import ChassisProofs.Rules.Cockpit

/-!
# T.1.8, T.2.8, T.5.2, IC.2.2, IC.9.4.2, V.3.1.1: statements and proofs

T.1.8 is stated over ℝ: every fore-aft line of sight from the driver region to a
hazardous part, through their yz overlap, meets a firewall panel's box. Only
passes are claimed (T.1.8, IC.2.2). IC.9.4.2 never decides (needs evidence).
The others compare dimensions of tagged boxes with the rule's numbers.
-/

namespace Chassis

/-- `if P then yes else if Q then no else unknown` decides `P` when `Q` rules `P` out. -/
theorem Decides.tri3 {P Q : Prop} [Decidable P] [Decidable Q] (hq : Q → ¬P) :
    Decides (if decide P then Tri.yes else if decide Q then Tri.no else Tri.unknown) P := by
  by_cases hp : P
  · simp only [decide_eq_true hp, ↓reduceIte]; exact ⟨fun _ => hp, (fun e => nomatch e)⟩
  · by_cases hqq : Q
    · simp only [decide_eq_false hp, decide_eq_true hqq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(fun e => nomatch e), fun _ => hp⟩
    · simp only [decide_eq_false hp, decide_eq_false hqq, Bool.false_eq_true, ↓reduceIte]
      exact Decides.unknown _

theorem Decides.yesOr {P : Prop} [Decidable P] :
    Decides (if decide P then Tri.yes else Tri.unknown) P := by
  by_cases hp : P
  · simp only [decide_eq_true hp, ↓reduceIte]; exact ⟨fun _ => hp, (fun e => nomatch e)⟩
  · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]; exact Decides.unknown _

theorem onlyYes_eq_yes {t : Tri} (h : t.onlyYes = .yes) : t = .yes := by cases t <;> simp_all [Tri.onlyYes]

/-! ## V.3.1.1 -/

def V_3_1_1.Spec (d : Design) : Prop := ∀ wt ∈ d.wheelTravel, wt.bump - wt.droop ≥ 50

theorem V_3_1_1.decides (d : Design) : Decides (V_3_1_1.decide d) (V_3_1_1.Spec d) := by
  show Decides (wheelTravelTri d) _
  unfold wheelTravelTri
  split
  · exact Decides.unknown _
  · exact Decides.all fun wt _ => Decides.tri3 (fun h hp => by linarith)

/-! ## IC.2.2 -/

/-- Every intake part is entirely at or above 350 mm, so IC.2.2.2's shielding does not apply. -/
def IC_2_2_2.Spec (d : Design) : Prop := ∀ p ∈ partsWith d .airIntake, p.min.z ≥ (350 : ℚ)

theorem IC_2_2_2.decides (d : Design) : Decides (IC_2_2_2.decide d) (IC_2_2_2.Spec d) := by
  show Decides (if (partsWith d .airIntake).isEmpty then .unknown else
    (Tri.all (partsWith d .airIntake) fun p => if decide (p.min.z ≥ (350 : Rat)) then .yes else .unknown).onlyYes) _
  split
  · exact Decides.unknown _
  · exact (Decides.all fun p _ => Decides.yesOr).onlyYes

/-! ## IC.9.4.2: reported, never decided -/

def IC_9_4_2.Spec (_ : Design) : Prop := True

theorem IC_9_4_2.decides (d : Design) : Decides (IC_9_4_2.decide d) (IC_9_4_2.Spec d) := Decides.unknown _

/-! ## T.2.8 -/

/-- The head restraint's distance to the helmet back, edge margins around the contact point,
and size, against T.2.8.6.a–b and T.2.8.7.b–d. -/
def HeadRestraintP (tmpl : DriverTemplate) (hr : Part) : Prop :=
  let gap := (tmpl.head.x - 150) - hr.max.x
  let edgeYmin := min (-(hr.min.y)) (hr.max.y)
  let edgeZmin := min (tmpl.head.z - hr.min.z) (hr.max.z - tmpl.head.z)
  (0 ≤ gap ∧ gap ≤ 25) ∧ ((edgeYmin ≥ 50 ∧ edgeZmin ≥ 50) ∧
    ((hr.max.x - hr.min.x) ≥ 38 ∧ ((hr.max.y - hr.min.y) ≥ 150 ∧ (hr.max.z - hr.min.z) ≥ 280)))

def T_2_8.Spec (d : Design) : Prop :=
  match d.driverTemplate with
  | none => True
  | some tmpl => ∀ hr ∈ partsWith d .headRestraint, HeadRestraintP tmpl hr

theorem T_2_8.decides (d : Design) : Decides (T_2_8.decide d) (T_2_8.Spec d) := by
  show Decides (headRestraintTri d) _
  unfold headRestraintTri T_2_8.Spec
  rcases d.driverTemplate with _ | tmpl
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · refine Decides.all fun hr _ => ?_
      exact Decides.and (Decides.tri3 (fun h hp => by rcases h with h | h <;> linarith [hp.1, hp.2]))
        (Decides.and (Decides.tri3 (fun h hp => by rcases h with h | h <;> linarith [hp.1, hp.2]))
          (Decides.and (Decides.tri3 (fun h hp => by linarith))
            (Decides.and (Decides.tri3 (fun h hp => by linarith)) (Decides.tri3 (fun h hp => by linarith)))))

/-! ## T.5.2 -/

def ChainGuardP (ch : ChainData) (g : Part) : Prop :=
  let xLo := min (ch.drive.center.x - ch.drive.radius) (ch.driven.center.x - ch.driven.radius)
  let xHi := max (ch.drive.center.x + ch.drive.radius) (ch.driven.center.x + ch.driven.radius)
  (g.min.x ≤ xLo ∧ xHi ≤ g.max.x) ∧
  ((g.min.z ≤ min (ch.drive.center.z - ch.drive.radius) (ch.driven.center.z - ch.driven.radius)) ∧
   ((g.max.y - g.min.y ≥ 3 * ch.widthMm) ∧ ((g.min.y + g.max.y) / 2 == ch.planeY) = true))

/-- The guard covers the chain from sprocket to sprocket (T.5.2.2.b), reaches no higher
than the lowest sprocket point at its bottom (T.5.2.2.c), is at least three chain widths
wide (T.5.2.7.b) and is centred on the chain plane (T.5.2.7.c). -/
def T_5_2.Spec (d : Design) : Prop :=
  match d.chain with
  | none => True
  | some ch => ∀ g ∈ partsWith d .chainGuard, ChainGuardP ch g

theorem T_5_2.decides (d : Design) : Decides (T_5_2.decide d) (T_5_2.Spec d) := by
  show Decides (chainGuardTri d) _
  unfold chainGuardTri T_5_2.Spec
  rcases d.chain with _ | ch
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · refine Decides.all fun g _ => ?_
      exact Decides.and
        (Decides.tri3 (fun h hp => by
          obtain ⟨hle, h⟩ := h
          rcases h with h | h <;> linarith [hp.1, hp.2]))
        (Decides.and (Decides.tri3 (fun h hp => by linarith))
          (Decides.and (Decides.tri3 (fun h hp => by linarith)) Decides.yesOr))

/-! ## T.1.8 -/

/-- Every fore-aft line of sight from the driver region to `haz`, through their open yz
overlap, meets the box of some firewall panel. -/
def BlockedP (d : Design) (driver haz : Part) : Prop :=
  ∀ y z : ℝ, ((max driver.min.y haz.min.y : ℚ) : ℝ) < y → y < ((min driver.max.y haz.max.y : ℚ) : ℝ) →
    ((max driver.min.z haz.min.z : ℚ) : ℝ) < z → z < ((min driver.max.z haz.max.z : ℚ) : ℝ) →
    ∀ x1 x2 : ℝ, (driver.min.x : ℝ) ≤ x1 → x1 ≤ driver.max.x → (haz.min.x : ℝ) ≤ x2 → x2 ≤ haz.max.x →
      ∃ w ∈ partsWith d .firewall, ∃ x : ℝ, min x1 x2 ≤ x ∧ x ≤ max x1 x2 ∧ InBoxR (pedalBoxOf w) x y z

def T_1_8.Spec (d : Design) : Prop :=
  match driverRegion d with
  | none => True
  | some dr => ∀ h ∈ d.parts.filter (fun p => hazardousRoles.contains p.role), BlockedP d dr h

theorem firewallBlocks_yes (d : Design) (dr h : Part) (hy : firewallBlocks d dr h = .yes) : BlockedP d dr h := by
  intro y z y1 y2 z1 z2 x1 x2 hx1 hx2 hx3 hx4
  unfold firewallBlocks at hy
  dsimp only at hy
  split at hy
  · rename_i hn
    exfalso
    have hy' : max dr.min.y h.min.y < min dr.max.y h.max.y := by
      have : ((max dr.min.y h.min.y : ℚ) : ℝ) < ((min dr.max.y h.max.y : ℚ) : ℝ) := lt_trans y1 y2
      exact_mod_cast this
    have hz' : max dr.min.z h.min.z < min dr.max.z h.max.z := by
      have : ((max dr.min.z h.min.z : ℚ) : ℝ) < ((min dr.max.z h.max.z : ℚ) : ℝ) := lt_trans z1 z2
      exact_mod_cast this
    simp [hy', hz'] at hn
  · split at hy
    · rename_i hw
      obtain ⟨w, hwm, hw⟩ := List.any_eq_true.mp hw
      simp only [Bool.and_eq_true, yzCovers, xBlocks, decide_eq_true_eq] at hw
      obtain ⟨⟨c1, c2, c3, c4⟩, hww, hx⟩ := hw
      have c1' : (w.min.y : ℝ) ≤ ((max dr.min.y h.min.y : ℚ) : ℝ) := by exact_mod_cast c1
      have c2' : ((min dr.max.y h.max.y : ℚ) : ℝ) ≤ w.max.y := by exact_mod_cast c2
      have c3' : (w.min.z : ℝ) ≤ ((max dr.min.z h.min.z : ℚ) : ℝ) := by exact_mod_cast c3
      have c4' : ((min dr.max.z h.max.z : ℚ) : ℝ) ≤ w.max.z := by exact_mod_cast c4
      have hww' : (w.min.x : ℝ) ≤ w.max.x := by exact_mod_cast hww
      refine ⟨w, hwm, ?_⟩
      rcases hx with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
      · have s1' : (dr.max.x : ℝ) ≤ h.min.x := by exact_mod_cast s1
        have s2' : (w.min.x : ℝ) ≤ h.min.x := by exact_mod_cast s2
        have s3' : (dr.max.x : ℝ) ≤ w.max.x := by exact_mod_cast s3
        refine ⟨max (w.min.x : ℝ) dr.max.x, ?_, ?_, ?_⟩
        · exact le_trans (min_le_left _ _) (le_trans hx2 (le_max_right _ _))
        · exact le_trans (max_le (le_trans s2' hx3) (le_trans s1' hx3)) (le_max_right _ _)
        · simp only [InBoxR, pedalBoxOf]
          exact ⟨le_max_left _ _, max_le hww' s3', by linarith, by linarith, by linarith, by linarith⟩
      · have s1' : (h.max.x : ℝ) ≤ dr.min.x := by exact_mod_cast s1
        have s2' : (w.min.x : ℝ) ≤ dr.min.x := by exact_mod_cast s2
        have s3' : (h.max.x : ℝ) ≤ w.max.x := by exact_mod_cast s3
        refine ⟨max (w.min.x : ℝ) h.max.x, ?_, ?_, ?_⟩
        · exact le_trans (min_le_right _ _) (le_trans hx4 (le_max_right _ _))
        · exact le_trans (max_le (le_trans s2' hx1) (le_trans s1' hx1)) (le_max_left _ _)
        · simp only [InBoxR, pedalBoxOf]
          exact ⟨le_max_left _ _, max_le hww' s3', by linarith, by linarith, by linarith, by linarith⟩
    · simp at hy

theorem T_1_8.decides (d : Design) : Decides (T_1_8.decide d) (T_1_8.Spec d) := by
  show Decides (if (partsWith d .firewall).isEmpty then .unknown else (firewallTri d).onlyYes) _
  split
  · exact Decides.unknown _
  · refine ⟨fun hy => ?_, fun hn => by cases ht : firewallTri d <;> simp_all [Tri.onlyYes]⟩
    have hy := onlyYes_eq_yes hy
    unfold T_1_8.Spec
    unfold firewallTri at hy
    split at hy
    · simp at hy
    · rename_i dr hdr
      rw [hdr]
      dsimp only at hy
      split at hy
      · rename_i he
        intro h hh
        exact absurd (List.isEmpty_iff.mp he ▸ hh) (List.not_mem_nil)
      · intro h hh
        exact firewallBlocks_yes d dr h (Tri.all_yes hy h hh)

end Chassis
