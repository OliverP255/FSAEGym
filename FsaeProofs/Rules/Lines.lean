import Fsae.Rules.Lines
import FsaeProofs.Rules.Floor
import FsaeProofs.Rules.Fuel

/-!
# Lines and hoses: statements and proofs

Clearances are stated over ℝ: every point of the box is at least the clearance plus half the outer
diameter from every point of the centreline. The bay and shield statements quantify over the points
`c + (dx, dy, dz)`, `c` on the centreline and each offset at most the radius: the cube around the ball.
-/

namespace Fsae

theorem onLines_decides {ls : List SystemLine} {f : SystemLine → Tri} {P : SystemLine → Prop}
    (h : ∀ l ∈ ls, Decides (f l) (P l)) : Decides (onLines ls f) (ls ≠ [] ∧ ∀ l ∈ ls, P l) := by
  unfold onLines
  split
  · exact Decides.unknown _
  · rename_i he
    have hne : ls ≠ [] := by simpa using he
    exact (Decides.all h).congr ⟨fun p => ⟨hne, p⟩, fun p => p.2⟩

/-! ## Clearance -/

theorem lineClear_halves (c : ℚ) (bx : Box) (a b : Vec3) (r : ℚ) :
    (LineClearP c bx a (lerp a b (1 / 2)) r ∧ LineClearP c bx (lerp a b (1 / 2)) b r) ↔ LineClearP c bx a b r := by
  constructor
  · rintro ⟨h1, h2⟩ x y z t hb t0 t1
    rcases le_total t (1 / 2) with ht | ht
    · have := h1 x y z (2 * t) hb (by linarith) (by linarith)
      refine le_trans this (le_of_eq ?_)
      simp only [lerp]
      push_cast
      ring
    · have := h2 x y z (2 * t - 1) hb (by linarith) (by linarith)
      refine le_trans this (le_of_eq ?_)
      simp only [lerp]
      push_cast
      ring
  · intro h
    refine ⟨fun x y z t hb t0 t1 => ?_, fun x y z t hb t0 t1 => ?_⟩
    · have := h x y z (t / 2) hb (by linarith) (by linarith)
      refine le_trans this (le_of_eq ?_)
      simp only [lerp]
      push_cast
      ring
    · have := h x y z ((1 + t) / 2) hb (by linarith) (by linarith)
      refine le_trans this (le_of_eq ?_)
      simp only [lerp]
      push_cast
      ring

theorem runClear_decides (c : ℚ) (bx : Box) (r : ℚ) :
    ∀ (k : ℕ) (a b : Vec3), Decides (runClearTri c bx r k a b) (LineClearP c bx a b r)
  | 0, a, b => decides_tubeClear c bx a b r
  | k + 1, a, b => by
    unfold runClearTri
    have h := decides_tubeClear c bx a b r
    split
    · exact (Decides.and (runClear_decides c bx r k _ _) (runClear_decides c bx r k _ _)).congr (lineClear_halves c bx a b r)
    · exact h

/-- Every run of the line is at least `c` from the box, outside to outside. -/
def LineClearOf (c : ℚ) (p : Part) (l : SystemLine) : Prop :=
  ∀ s ∈ l.runs, LineClearP c (pedalBoxOf p) s.1 s.2 l.r

def AllClearP (c : ℚ) (ls : List SystemLine) (ps : List Part) : Prop :=
  ps ≠ [] ∧ ls ≠ [] ∧ ∀ l ∈ ls, ∀ p ∈ ps, LineClearOf c p l

theorem clearOf_decides (c : ℚ) (ls : List SystemLine) (ps : List Part) :
    Decides (clearTriOf c ls ps) (AllClearP c ls ps) := by
  unfold clearTriOf AllClearP
  split
  · exact Decides.unknown _
  · rename_i he
    have hne : ps ≠ [] := by simpa using he
    exact (onLines_decides fun l _ => Decides.all fun p _ => Decides.all fun s _ => runClear_decides c _ _ 6 _ _).congr
      ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

def L_T_1_6_3.Spec (d : Design) : Prop := AllClearP 25 (linesOf d coolantSystems) (d.parts.filter contactPlace)
theorem L_T_1_6_3.decides (d : Design) : Decides (L_T_1_6_3.decide d) (L_T_1_6_3.Spec d) := clearOf_decides _ _ _
def L_IC_7_1_1.Spec (d : Design) : Prop := AllClearP 25 (linesOf d heatSensitive) (exhausts d)
theorem L_IC_7_1_1.decides (d : Design) : Decides (L_IC_7_1_1.decide d) (L_IC_7_1_1.Spec d) := clearOf_decides _ _ _
def L_IC_3_3_1_c.Spec (d : Design) : Prop := AllClearP 50 (linesOf d [.throttleCable]) (exhausts d)
theorem L_IC_3_3_1_c.decides (d : Design) : Decides (L_IC_3_3_1_c.decide d) (L_IC_3_3_1_c.Spec d) := clearOf_decides _ _ _

/-! ## Lower surface -/

/-- Every path point, less the radius, is no lower than the structural tubes' lowest point. -/
def AboveChassisP (d : Design) (ls : List SystemLine) : Prop :=
  structural d ≠ [] ∧ ls ≠ [] ∧ ∀ l ∈ ls, ∀ p ∈ l.path, bottomR d (structural d) ≤ ((p.z - l.r : ℚ) : ℝ)

theorem low_decides (d : Design) (ls : List SystemLine) : Decides (lowTri d ls) (AboveChassisP d ls) := by
  unfold lowTri AboveChassisP
  split
  · exact Decides.unknown _
  · rename_i he
    have hne : structural d ≠ [] := by simpa using he
    exact (onLines_decides fun l _ => Decides.all fun p _ => Interval.decides_le (holds_bottomI d _) (p.z - l.r)).congr
      ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

def L_T_3_1_9.Spec (d : Design) : Prop := AboveChassisP d (linesOf d brakeSystems)
theorem L_T_3_1_9.decides (d : Design) : Decides (L_T_3_1_9.decide d) (L_T_3_1_9.Spec d) := low_decides _ _
def L_F_9_1_2.Spec (d : Design) : Prop := AboveChassisP d (linesOf d fuelSystems)
theorem L_F_9_1_2.decides (d : Design) : Decides (L_F_9_1_2.decide d) (L_F_9_1_2.Spec d) := low_decides _ _

/-! ## Points of a run -/

/-- `Q` holds of every point within `r`, along each axis, of the run's centreline. -/
def OnRun (Q : ℚ → ℚ → ℚ → Prop) (r : ℚ) (a b : Vec3) : Prop :=
  ∀ t dx dy dz : ℚ, 0 ≤ t → t ≤ 1 → |dx| ≤ r → |dy| ≤ r → |dz| ≤ r →
    Q ((lerp a b t).x + dx) ((lerp a b t).y + dy) ((lerp a b t).z + dz)

theorem onRun_halves {Q : ℚ → ℚ → ℚ → Prop} {r : ℚ} {a b : Vec3}
    (h1 : OnRun Q r a (lerp a b (1 / 2))) (h2 : OnRun Q r (lerp a b (1 / 2)) b) : OnRun Q r a b := by
  intro t dx dy dz t0 t1 hx hy hz
  rcases le_total t (1 / 2) with ht | ht
  · have := h1 (2 * t) dx dy dz (by linarith) (by linarith) hx hy hz
    have e : lerp a (lerp a b (1 / 2)) (2 * t) = lerp a b t := by simp only [lerp, Vec3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    rwa [e] at this
  · have := h2 (2 * t - 1) dx dy dz (by linarith) (by linarith) hx hy hz
    have e : lerp (lerp a b (1 / 2)) b (2 * t - 1) = lerp a b t := by simp only [lerp, Vec3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    rwa [e] at this

theorem runAll_sound {f : Vec3 → Vec3 → Bool} {Q : ℚ → ℚ → ℚ → Prop} {r : ℚ}
    (hf : ∀ a b, f a b = true → OnRun Q r a b) : ∀ (k : ℕ) (a b : Vec3), runAll f k a b = true → OnRun Q r a b
  | 0, a, b, h => hf a b h
  | k + 1, a, b, h => by
    rw [runAll, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact hf a b h
    · exact onRun_halves (runAll_sound hf k _ _ h.1) (runAll_sound hf k _ _ h.2)

theorem lerp_mem (a b t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

/-- The points of `OnRun` are in the run's box. -/
theorem in_runPart {a b : Vec3} {r t dx dy dz : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : |dx| ≤ r) (hy : |dy| ≤ r) (hz : |dz| ≤ r) :
    (((runPart a b r).min.x ≤ (lerp a b t).x + dx ∧ (lerp a b t).x + dx ≤ (runPart a b r).max.x) ∧
      ((runPart a b r).min.y ≤ (lerp a b t).y + dy ∧ (lerp a b t).y + dy ≤ (runPart a b r).max.y)) ∧
      (runPart a b r).min.z ≤ (lerp a b t).z + dz ∧ (lerp a b t).z + dz ≤ (runPart a b r).max.z := by
  obtain ⟨x1, x2⟩ := lerp_mem a.x b.x t h0 h1
  obtain ⟨y1, y2⟩ := lerp_mem a.y b.y t h0 h1
  obtain ⟨z1, z2⟩ := lerp_mem a.z b.z t h0 h1
  rw [abs_le] at hx hy hz
  simp only [runPart, lerp]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-! ## F.9.1.1.a -/

/-- The point is above the upper side impact tubes, or in the side impact bay. -/
def PointBayP (s : SIS) (x y z : ℚ) : Prop :=
  s.topMax ≤ z ∨ ((s.xlo ≤ x ∧ x ≤ s.xhi) ∧ (s.ylo x ≤ y ∧ y ≤ s.yhi x) ∧ s.zlo x ≤ z ∧ z ≤ s.zhi x)

theorem bay_run (s : SIS) (r : ℚ) (a b : Vec3) (h : inBay s (runPart a b r) = true) : OnRun (PointBayP s) r a b := by
  intro t dx dy dz h0 h1 hx hy hz
  obtain ⟨⟨⟨x1, x2⟩, y1, y2⟩, z1, z2⟩ := in_runPart (a := a) (b := b) h0 h1 hx hy hz
  rcases (inBay_iff s _).mp h with h | ⟨_, h2, h3, hall⟩
  · exact Or.inl (le_trans h z1)
  · rcases le_or_gt s.topMax ((lerp a b t).z + dz) with hz' | hz'
    · exact Or.inl hz'
    · obtain ⟨s1, s2, s3, s4⟩ := hall _ x1 x2
      exact Or.inr ⟨⟨le_trans h2 x1, le_trans x2 h3⟩, ⟨le_trans s1 y1, le_trans y2 s2⟩, le_trans s3 z1,
        le_trans (le_min z2 hz'.le) s4⟩

def LineBayP (s : SIS) (l : SystemLine) : Prop := ∀ ab ∈ l.runs, OnRun (PointBayP s) l.r ab.1 ab.2

theorem outside_not_bay (d : Design) (s : SIS) (p : Vec3) (h : outsideAt d s p = true) : ¬PointBayP s p.x p.y p.z := by
  simp only [outsideAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, _, _, ht⟩, hy⟩ := h
  rintro (hb | ⟨_, ⟨y1, y2⟩, _⟩)
  · exact absurd ht (not_lt.mpr hb)
  · rcases hy with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd y2 (not_le.mpr h)
    · exact absurd y1 (not_le.mpr h)

theorem lineBay_decides (d : Design) (s : SIS) (l : SystemLine) : Decides (lineBayTri d s l) (LineBayP s l) := by
  unfold lineBayTri
  split
  · rename_i h
    exact ⟨fun _ ab hab => runAll_sound (bay_run s l.r) 6 _ _ (List.all_eq_true.mp h ab hab), fun e => nomatch e⟩
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h.2
      refine ⟨(fun e => nomatch e), fun _ hall => ?_⟩
      have ho := outside_not_bay d s p (List.find?_some hp)
      obtain ⟨ab, hab, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hp)
      have hr : |(0 : ℚ)| ≤ l.r := by simpa using h.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e
      · have := hall ab hab 0 0 0 0 le_rfl zero_le_one hr hr hr
        simp only [lerp, zero_mul, add_zero] at this
        rw [e] at ho; exact ho this
      · have := hall ab hab 1 0 0 0 zero_le_one le_rfl hr hr hr
        simp only [lerp, one_mul, add_zero, add_sub_cancel] at this
        rw [e] at ho; exact ho this
    · exact Decides.unknown _

def L_F_9_1_1_a.Spec (d : Design) : Prop :=
  ∃ s, sis? d = some s ∧ linesOf d fuelSystems ≠ [] ∧ ∀ l ∈ linesOf d fuelSystems, LineBayP s l

theorem L_F_9_1_1_a.decides (d : Design) : Decides (L_F_9_1_1_a.decide d) (L_F_9_1_1_a.Spec d) := by
  show Decides (match sis? d with
    | some s => onLines (linesOf d fuelSystems) (lineBayTri d s)
    | none => .unknown) _
  unfold L_F_9_1_1_a.Spec
  rcases sis? d with _ | s
  · exact Decides.unknown _
  · exact (onLines_decides fun l _ => lineBay_decides d s l).congr
      ⟨fun h => ⟨s, rfl, h⟩, fun ⟨s', e, h⟩ => by cases e; exact h⟩

/-! ## T.5.2.2.d -/

/-- The point is not below the guard's top within its plan rectangle. -/
def ClearOfShieldP (g : Part) (x y z : ℚ) : Prop :=
  ¬((g.min.x ≤ x ∧ x ≤ g.max.x) ∧ (g.min.y ≤ y ∧ y ≤ g.max.y) ∧ z < g.max.z)

theorem shield_run (g : Part) (r : ℚ) (a b : Vec3) (h : (!belowShield g (runPart a b r)) = true) :
    OnRun (ClearOfShieldP g) r a b := by
  rintro t dx dy dz h0 h1 hx hy hz ⟨⟨gx1, gx2⟩, ⟨gy1, gy2⟩, gz⟩
  obtain ⟨⟨⟨x1, x2⟩, y1, y2⟩, z1, _⟩ := in_runPart (a := a) (b := b) h0 h1 hx hy hz
  have : belowShield g (runPart a b r) = true := by
    simp only [belowShield, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨le_trans x1 gx2, le_trans gx1 x2⟩, le_trans y1 gy2⟩, le_trans gy1 y2⟩, lt_of_le_of_lt z1 gz⟩
  rw [this] at h
  exact Bool.noConfusion h

def L_T_5_2_2_d.Spec (d : Design) : Prop := guards d ≠ [] ∧ carLines d ≠ [] ∧
  ∀ g ∈ guards d, ∀ l ∈ carLines d, ∀ ab ∈ l.runs, OnRun (ClearOfShieldP g) l.r ab.1 ab.2

theorem L_T_5_2_2_d.decides (d : Design) : Decides (L_T_5_2_2_d.decide d) (L_T_5_2_2_d.Spec d) := by
  show Decides (if (guards d).isEmpty || (carLines d).isEmpty then .unknown
    else if (guards d).all fun g => (carLines d).all (lineClearOfShield g) then .yes else .unknown) _
  split
  · exact Decides.unknown _
  · rename_i he
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at he
    split
    · rename_i h
      exact ⟨fun _ => ⟨he.1, he.2, fun g hg l hl ab hab => runAll_sound (shield_run g l.r) 6 _ _
        (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h g hg) l hl) ab hab)⟩, fun e => nomatch e⟩
    · exact Decides.unknown _

/-! ## T.5.6.5 -/

/-- The hose starts at the can, is wide enough inside, and ends at the chassis's bottom level or below. -/
def VentsCanP (d : Design) (can : Part) (l : SystemLine) : Prop :=
  (3 ≤ l.idMm ∧ ∃ p, l.path.head? = some p ∧ dist2 p (clampBox (pedalBoxOf can) p) ≤ l.r ^ 2) ∧
    ∃ q, l.path.getLast? = some q ∧ ∀ n ∈ chassisNodes d, q.z ≤ n.z

theorem ventsCan_iff (d : Design) (can : Part) (l : SystemLine) : ventsCan d can l = true ↔ VentsCanP d can l := by
  unfold ventsCan VentsCanP
  rcases l.path.head? with _ | p <;> rcases l.path.getLast? with _ | q <;> simp

def L_T_5_6_5.Spec (d : Design) : Prop :=
  (chassisNodes d ≠ [] ∧ cansFor d [.coolant] ≠ [] ∧ linesOf d [.coolantVent] ≠ []) ∧
    ∀ c ∈ cansFor d [.coolant], ∃ l ∈ linesOf d [.coolantVent], VentsCanP d c l

theorem L_T_5_6_5.decides (d : Design) : Decides (L_T_5_6_5.decide d) (L_T_5_6_5.Spec d) := by
  show Decides (if (chassisNodes d).isEmpty || (cansFor d [.coolant]).isEmpty || (linesOf d [.coolantVent]).isEmpty then .unknown
    else Tri.ofBool ((cansFor d [.coolant]).all fun c => (linesOf d [.coolantVent]).any (ventsCan d c))) _
  split
  · exact Decides.unknown _
  · rename_i he
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at he
    refine Decides.ofBool ?_
    simp only [List.all_eq_true, List.any_eq_true, ventsCan_iff]
    exact ⟨fun h => ⟨⟨he.1.1, he.1.2, he.2⟩, h⟩, fun h => h.2⟩

/-! ## T.1.8 -/

/-- The point is within `m` of a point of the run's centreline. -/
def NearRunP (p : Vec3) (m : ℚ) (ab : Vec3 × Vec3) : Prop := dist2 p (lerp ab.1 ab.2 (projT ab.1 ab.2 p)) ≤ m ^ 2

/-- A grommet names the firewall, is within 1 mm of its box and of the line, and is at this run. -/
def GrommetP (w : Part) (l : SystemLine) (ab : Vec3 × Vec3) : Prop :=
  ∃ g ∈ l.grommets, ((g.firewall = w.name ∧ dist2 g.at_ (clampBox (pedalBoxOf w) g.at_) ≤ 1) ∧
    ∃ s ∈ l.runs, NearRunP g.at_ 1 s) ∧ NearRunP g.at_ (l.r + 1) ab

/-- Each run stays out of each firewall and Floor Closeout box or has a grommet there. -/
def L_T_1_8_6_d.Spec (d : Design) : Prop := partsWith d .firewall ≠ [] ∧ carLines d ≠ [] ∧
  ∀ l ∈ carLines d, (∀ w ∈ partsWith d .firewall, ∀ ab ∈ l.runs, LineClearP 0 (pedalBoxOf w) ab.1 ab.2 l.r ∨ GrommetP w l ab) ∧
    ∀ w ∈ partsWith d .floorCloseout, ∀ ab ∈ l.runs, LineClearP 0 (pedalBoxOf w) ab.1 ab.2 l.r ∨ GrommetP w l ab

theorem pass_decides (w : Part) (l : SystemLine) (ab : Vec3 × Vec3) :
    Decides (passTri w l ab) (LineClearP 0 (pedalBoxOf w) ab.1 ab.2 l.r ∨ GrommetP w l ab) := by
  refine Decides.or (runClear_decides 0 (pedalBoxOf w) l.r 6 ab.1 ab.2) (Decides.ofBool ?_)
  simp only [grommetOn, GrommetP, nearRun, NearRunP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem L_T_1_8_6_d.decides (d : Design) : Decides (L_T_1_8_6_d.decide d) (L_T_1_8_6_d.Spec d) := by
  show Decides (if (partsWith d .firewall).isEmpty then .unknown else onLines (carLines d) (grommetTri d)) _
  split
  · exact Decides.unknown _
  · rename_i he
    have hne : partsWith d .firewall ≠ [] := by simpa using he
    exact (onLines_decides fun l _ => Decides.and (Decides.all fun w _ => Decides.all fun ab _ => pass_decides w l ab)
      (Decides.all fun w _ => Decides.all fun ab _ => (pass_decides w l ab).softenNo true)).congr
        ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

/-- Everything T.1.8.1.a names that is drawn is behind the rear face of `w`. -/
def AllBehindP (d : Design) (w : Part) : Prop :=
  (∀ p ∈ d.parts, p.role ∈ hazardousRoles → p.max.x ≤ w.min.x) ∧
    ∀ l ∈ linesOf d firewallSystems, ∀ p ∈ l.path, p.x + l.r ≤ w.min.x

theorem allBehind_sound (d : Design) (w : Part) (h : allBehind d w = true) : AllBehindP d w := by
  simp only [allBehind, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun p hp hr => ?_, h.2⟩
  rcases h.1 p hp with h' | h'
  · have : hazardousRoles.contains p.role = true := by simpa using hr
    rw [this] at h'; exact Bool.noConfusion h'
  · exact h'

def L_T_1_8_1_a.Spec (d : Design) : Prop :=
  ∃ seat, d.part? .seat = some seat ∧ linesOf d firewallSystems ≠ [] ∧ ∃ w ∈ closers d seat, AllBehindP d w

theorem L_T_1_8_1_a.decides (d : Design) : Decides (L_T_1_8_1_a.decide d) (L_T_1_8_1_a.Spec d) := by
  show Decides (match d.part? .seat with
    | some seat => if (linesOf d firewallSystems).isEmpty then .unknown
      else if (closers d seat).any (allBehind d) then .yes else .unknown
    | none => .unknown) _
  unfold L_T_1_8_1_a.Spec
  rcases d.part? .seat with _ | seat
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · rename_i he
      split
      · rename_i h
        obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp h
        exact ⟨fun _ => ⟨seat, rfl, by simpa using he, w, hw, allBehind_sound d w hb⟩, fun e => nomatch e⟩
      · exact Decides.unknown _

/-! ## Materials, fittings and clamps -/

/-- Some line of these systems exists, and `P` holds of each. -/
def OnSystems (d : Design) (ss : List LineSystem) (P : SystemLine → Prop) : Prop :=
  linesOf d ss ≠ [] ∧ ∀ l ∈ linesOf d ss, P l

theorem spec_decides {d : Design} {id stmt what : String} {ss : List LineSystem} {f : SystemLine → Tri}
    {P : SystemLine → Prop} (h : ∀ l, Decides (f l) (P l)) :
    Decides ((specEntry id stmt what ss f).decide d) (OnSystems d ss P) := onLines_decides fun l _ => h l

/-- The declared construction is one of these. -/
def MadeOf (cs : List LineConstruction) (l : SystemLine) : Prop := l.construction ∈ cs

def L_T_3_1_7.Spec (d : Design) : Prop :=
  OnSystems d brakeSystems (MadeOf [.steelTube, .stainlessBraidedPtfe, .metalBraidedHose])

theorem L_T_3_1_7.decides (d : Design) : Decides (L_T_3_1_7.decide d) (L_T_3_1_7.Spec d) := spec_decides fun l => by
  unfold notPlasticBrake MadeOf
  rcases l.construction <;> first | exact Decides.unknown _ | (constructor <;> simp)

def L_IC_5_7_3.Spec (d : Design) : Prop := OnSystems d [.fuelSupply, .fuelReturn]
  (MadeOf [.steelTube, .stainlessBraidedPtfe, .metalBraidedHose, .reinforcedRubberHose, .rubberHose])

theorem L_IC_5_7_3.decides (d : Design) : Decides (L_IC_5_7_3.decide d) (L_IC_5_7_3.Spec d) := spec_decides fun l => by
  unfold notPlasticFuel MadeOf
  rcases l.construction <;> first | exact Decides.unknown _ | (constructor <;> simp)

/-- A rubber line has bulb or barbed fittings and fuel line clamps. -/
def RubberFuelP (l : SystemLine) : Prop :=
  l.construction = .reinforcedRubberHose ∨ l.construction = .rubberHose →
    (l.fittings = some .barbed ∨ l.fittings = some .beadedTube) ∧ l.clamps = some .fuelLine

def L_IC_5_7_4.Spec (d : Design) : Prop := OnSystems d fuelSystems RubberFuelP

theorem L_IC_5_7_4.decides (d : Design) : Decides (L_IC_5_7_4.decide d) (L_IC_5_7_4.Spec d) := spec_decides fun l => by
  unfold rubberFuelTri RubberFuelP isRubber
  rcases l.construction <;> rcases l.fittings with _ | (_ | _ | _ | _ | _) <;> rcases l.clamps with _ | (_ | _ | _ | _) <;>
    (constructor <;> simp [Tri.and])

/-- Declared clamps are not worm gear; without declared clamps the fittings are threaded. -/
def NoWormP (l : SystemLine) : Prop :=
  l.clamps = some .fuelLine ∨ l.clamps = some .constantTension ∨ (l.clamps = none ∧ l.fittings = some .threaded)

def L_IC_5_7_5.Spec (d : Design) : Prop := OnSystems d fuelSystems NoWormP

theorem L_IC_5_7_5.decides (d : Design) : Decides (L_IC_5_7_5.decide d) (L_IC_5_7_5.Spec d) := spec_decides fun l => by
  unfold noWormTri NoWormP
  rcases l.fittings with _ | (_ | _ | _ | _ | _) <;> rcases l.clamps with _ | (_ | _ | _ | _) <;> (constructor <;> simp)

/-- Rigid steel, metal braid with threaded fittings, or reinforced rubber protected from abrasion. -/
def FlexibleFuelP (l : SystemLine) : Prop :=
  l.construction = .steelTube ∨
    ((l.construction = .stainlessBraidedPtfe ∨ l.construction = .metalBraidedHose) ∧ l.fittings = some .threaded) ∨
    (l.construction = .reinforcedRubberHose ∧ l.abrasionProtected = some true)

def L_IC_6_1_1.Spec (d : Design) : Prop := OnSystems d fuelSystems FlexibleFuelP

theorem L_IC_6_1_1.decides (d : Design) : Decides (L_IC_6_1_1.decide d) (L_IC_6_1_1.Spec d) := spec_decides fun l => by
  unfold flexibleFuelTri FlexibleFuelP
  rcases l.construction <;> rcases l.fittings with _ | (_ | _ | _ | _ | _) <;> rcases l.abrasionProtected with _ | (_ | _) <;>
    (constructor <;> simp)

/-! ## Vent lines -/

def L_IC_5_6_2.Spec (d : Design) : Prop := OnSystems d [.fuelVent] fun l => l.checkValve = some true

theorem L_IC_5_6_2.decides (d : Design) : Decides (L_IC_5_6_2.decide d) (L_IC_5_6_2.Spec d) :=
  onLines_decides fun l _ => by
    rcases l.checkValve with _ | (_ | _)
    · exact Decides.unknown _
    all_goals constructor <;> simp [Tri.ofBool]

/-- Seen along y at the point's x and z, some bodywork is between it and the centre plane and none is outboard. -/
def ExitsP (bs : List Part) (p : Vec3) (r : ℚ) : Prop :=
  ((∃ b ∈ bs, besideAt b p = true ∧ 0 ≤ b.min.y ∧ b.max.y ≤ p.y - r) ∧
      ∀ b ∈ bs, besideAt b p = true → b.max.y ≤ p.y - r) ∨
    (∃ b ∈ bs, besideAt b p = true ∧ b.max.y ≤ 0 ∧ p.y + r ≤ b.min.y) ∧
      ∀ b ∈ bs, besideAt b p = true → p.y + r ≤ b.min.y

def L_IC_5_6_3.Spec (d : Design) : Prop := OnSystems d [.fuelVent] fun l =>
  ∃ p, l.path.getLast? = some p ∧ ExitsP (partsWith d .bodywork) p l.r

theorem exits_sound (d : Design) (l : SystemLine) (h : exitsOutside d l = true) :
    ∃ p, l.path.getLast? = some p ∧ ExitsP (partsWith d .bodywork) p l.r := by
  unfold exitsOutside at h
  rcases hp : l.path.getLast? with _ | p
  · rw [hp] at h; exact Bool.noConfusion h
  · rw [hp] at h
    refine ⟨p, rfl, ?_⟩
    simp only [exitsLeft, exitsRight, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, and_assoc] at h
    have use : ∀ {b : Part} {q : Prop}, (besideAt b p = false ∨ q) → besideAt b p = true → q := by
      intro b q h1 h2
      rcases h1 with h1 | h1
      · rw [h2] at h1; exact Bool.noConfusion h1
      · exact h1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, fun b hb => use (h2 b hb)⟩
    · exact Or.inr ⟨h1, fun b hb => use (h2 b hb)⟩

theorem L_IC_5_6_3.decides (d : Design) : Decides (L_IC_5_6_3.decide d) (L_IC_5_6_3.Spec d) :=
  onLines_decides fun l _ => by
    split
    · rename_i h
      exact ⟨fun _ => exits_sound d l h, fun e => nomatch e⟩
    · exact Decides.unknown _

/-! ## Evidence -/

def L_IC_3_3_1_a.Spec (_ : Design) : Prop := True
theorem L_IC_3_3_1_a.decides (d : Design) : Decides (L_IC_3_3_1_a.decide d) (L_IC_3_3_1_a.Spec d) := Decides.unknown _
def L_IC_3_3_1_b.Spec (_ : Design) : Prop := True
theorem L_IC_3_3_1_b.decides (d : Design) : Decides (L_IC_3_3_1_b.decide d) (L_IC_3_3_1_b.Spec d) := Decides.unknown _
def L_IC_3_3_1_d.Spec (_ : Design) : Prop := True
theorem L_IC_3_3_1_d.decides (d : Design) : Decides (L_IC_3_3_1_d.decide d) (L_IC_3_3_1_d.Spec d) := Decides.unknown _
def L_IC_5_6_1.Spec (_ : Design) : Prop := True
theorem L_IC_5_6_1.decides (d : Design) : Decides (L_IC_5_6_1.decide d) (L_IC_5_6_1.Spec d) := Decides.unknown _
def L_IC_5_7_1.Spec (_ : Design) : Prop := True
theorem L_IC_5_7_1.decides (d : Design) : Decides (L_IC_5_7_1.decide d) (L_IC_5_7_1.Spec d) := Decides.unknown _
def L_IC_5_7_2.Spec (_ : Design) : Prop := True
theorem L_IC_5_7_2.decides (d : Design) : Decides (L_IC_5_7_2.decide d) (L_IC_5_7_2.Spec d) := Decides.unknown _

end Fsae
