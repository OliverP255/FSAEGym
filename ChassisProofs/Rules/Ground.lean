import ChassisProofs.Rules.Intake

/-! # V.1.4.1 ground clearance over the wheel travel, V.1.4.2.a: statements and proofs -/

namespace Chassis

/-- A rigid body drop a + b·x + c·y that keeps every wheel centre within its travel. -/
def Feasible (cs : List TravelCorner) (a b c : ℝ) : Prop :=
  ∀ k ∈ cs, (k.lo : ℝ) ≤ a + b * k.x + c * k.y ∧ a + b * k.x + c * k.y ≤ k.hi

/-- The points that the drop a + b·x + c·y brings to or below the ground g. -/
def Grounded (g a b c : ℝ) : Set RV := {q | q.z - (a + b * q.x + c * q.y) ≤ g}

/-- V.1.4.1: for every rigid body drop that keeps each wheel centre between full droop and full bump,
no frame tube, drawn part or drawn point reaches the ground under the tyres. -/
def V_1_4_1.Spec (d : Design) : Prop :=
  match ground? d, travelCorners? d with
  | some g, some cs => ∀ a b c : ℝ, Feasible cs a b c → Clear d (fun _ => true) (Grounded g a b c)
  | _, _ => False

theorem lamMax_ge (l : ℚ) (k : TravelCorner) {D : ℝ} (h1 : (k.lo : ℝ) ≤ D) (h2 : D ≤ k.hi) :
    (l : ℝ) * D ≤ ((lamMax l k : ℚ) : ℝ) := by
  simp only [lamMax]
  push_cast
  rcases le_total 0 (l : ℝ) with hl | hl
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h2 hl)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_left h1 hl)

theorem bary {u1 u2 v1 v2 w1 w2 : ℝ} (hD : u1 * v2 - u2 * v1 ≠ 0) :
    (w1 * v2 - w2 * v1) / (u1 * v2 - u2 * v1) * u1 + (u1 * w2 - u2 * w1) / (u1 * v2 - u2 * v1) * v1 = w1 ∧
    (w1 * v2 - w2 * v1) / (u1 * v2 - u2 * v1) * u2 + (u1 * w2 - u2 * w1) / (u1 * v2 - u2 * v1) * v2 = w2 := by
  constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD] <;> ring

theorem dropBound_spec {p q r : TravelCorner} {sx sy U : ℚ} (h : dropBound (p, q, r) sx sy = some U)
    {a b c : ℝ} (hp : (p.lo : ℝ) ≤ a + b * p.x + c * p.y ∧ a + b * p.x + c * p.y ≤ p.hi)
    (hq : (q.lo : ℝ) ≤ a + b * q.x + c * q.y ∧ a + b * q.x + c * q.y ≤ q.hi)
    (hr : (r.lo : ℝ) ≤ a + b * r.x + c * r.y ∧ a + b * r.x + c * r.y ≤ r.hi) :
    a + b * sx + c * sy ≤ U := by
  simp only [dropBound] at h
  split_ifs at h with hD
  cases h
  set D := cr2 (q.x - p.x) (q.y - p.y) (r.x - p.x) (r.y - p.y)
  set lq := cr2 (sx - p.x) (sy - p.y) (r.x - p.x) (r.y - p.y) / D
  set lr := cr2 (q.x - p.x) (q.y - p.y) (sx - p.x) (sy - p.y) / D
  have hD' : ((q.x : ℝ) - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x) ≠ 0 := by
    have : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    simpa [D, cr2] using this
  obtain ⟨hx, hy⟩ := bary (w1 := (sx : ℝ) - p.x) (w2 := (sy : ℝ) - p.y) hD'
  have elq : (lq : ℝ) = ((sx - p.x) * (r.y - p.y) - (sy - p.y) * (r.x - p.x)) /
      ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)) := by simp [lq, D, cr2]
  have elr : (lr : ℝ) = ((q.x - p.x) * (sy - p.y) - (q.y - p.y) * (sx - p.x)) /
      ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)) := by simp [lr, D, cr2]
  rw [← elq, ← elr] at hx hy
  have e : a + b * sx + c * sy = ((1 - lq - lr : ℚ) : ℝ) * (a + b * p.x + c * p.y) +
      (lq : ℝ) * (a + b * q.x + c * q.y) + (lr : ℝ) * (a + b * r.x + c * r.y) := by
    push_cast; linear_combination (-b) * hx + (-c) * hy
  rw [e]
  push_cast
  have := lamMax_ge (1 - lq - lr) p hp.1 hp.2
  have := lamMax_ge lq q hq.1 hq.2
  have := lamMax_ge lr r hr.1 hr.2
  push_cast at *
  linarith

theorem listMin_mem (d : ℚ) (l : List ℚ) : listMin d l = d ∨ listMin d l ∈ l := by
  induction l generalizing d with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [listMin]
    rcases ih (min d x) with h | h
    · rw [h]
      rcases min_choice d x with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem pairsOf_mem {α : Type} : ∀ {l : List α} {a b : α}, (a, b) ∈ pairsOf l → a ∈ l ∧ b ∈ l
  | [], _, _, h => nomatch h
  | x :: xs, a, b, h => by
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨y, hy, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
    · obtain ⟨h1, h2⟩ := pairsOf_mem h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem triplesOf_mem {α : Type} : ∀ {l : List α} {a b c : α}, (a, b, c) ∈ triplesOf l → a ∈ l ∧ b ∈ l ∧ c ∈ l
  | [], _, _, _, h => nomatch h
  | x :: xs, a, b, c, h => by
    simp only [triplesOf, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨⟨y, z⟩, hyz, rfl, rfl, rfl⟩ | h
    · obtain ⟨h1, h2⟩ := pairsOf_mem hyz
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    · obtain ⟨h1, h2, h3⟩ := triplesOf_mem h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩

theorem bestDrop_spec {cs : List TravelCorner} {sx sy U : ℚ} (h : bestDrop cs sx sy = some U) {a b c : ℝ}
    (hf : Feasible cs a b c) : a + b * sx + c * sy ≤ U := by
  have key : ∀ u ∈ (triplesOf cs).filterMap (fun t => dropBound t sx sy), a + b * sx + c * sy ≤ u := by
    intro u hu
    obtain ⟨⟨p, q, r⟩, ht, hb⟩ := List.mem_filterMap.mp hu
    obtain ⟨h1, h2, h3⟩ := triplesOf_mem ht
    exact dropBound_spec hb (hf p h1) (hf q h2) (hf r h3)
  unfold bestDrop at h
  revert h key
  generalize (triplesOf cs).filterMap (fun t => dropBound t sx sy) = l
  intro h key
  cases l with
  | nil => exact nomatch h
  | cons u us =>
    simp only [Option.some.injEq] at h
    subst h
    rcases listMin_mem u us with e | e
    · rw [e]; exact key u List.mem_cons_self
    · exact key _ (List.mem_cons_of_mem _ e)

theorem boxDrop_spec {cs : List TravelCorner} {lo hi : Vec3} {U : ℚ} (h : boxDrop cs lo hi = some U)
    {a b c : ℝ} (hf : Feasible cs a b c) {sx sy : ℝ} (hx1 : (lo.x : ℝ) ≤ sx) (hx2 : sx ≤ hi.x)
    (hy1 : (lo.y : ℝ) ≤ sy) (hy2 : sy ≤ hi.y) : a + b * sx + c * sy ≤ U := by
  simp only [boxDrop, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨u1, h1, u2, h2, u3, h3, u4, h4, rfl⟩ := h
  have e1 := bestDrop_spec h1 hf
  have e2 := bestDrop_spec h2 hf
  have e3 := bestDrop_spec h3 hf
  have e4 := bestDrop_spec h4 hf
  push_cast
  have m1 : (u1 : ℝ) ≤ max (max (u1 : ℝ) u2) (max (u3 : ℝ) u4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m2 : (u2 : ℝ) ≤ max (max (u1 : ℝ) u2) (max (u3 : ℝ) u4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m3 : (u3 : ℝ) ≤ max (max (u1 : ℝ) u2) (max (u3 : ℝ) u4) := le_trans (le_max_left _ _) (le_max_right _ _)
  have m4 : (u4 : ℝ) ≤ max (max (u1 : ℝ) u2) (max (u3 : ℝ) u4) := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
  · nlinarith [mul_le_mul_of_nonneg_left hx2 hb, mul_le_mul_of_nonneg_left hy2 hc]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 hb, mul_le_mul_of_nonpos_left hy1 hc]
  · nlinarith [mul_le_mul_of_nonpos_left hx1 hb, mul_le_mul_of_nonneg_left hy2 hc]
  · nlinarith [mul_le_mul_of_nonpos_left hx1 hb, mul_le_mul_of_nonpos_left hy1 hc]

/-- A point of an end ball (each offset within s): its height minus its drop is at least
p.z − s − U. -/
theorem endBall_le {cs : List TravelCorner} {p : Vec3} {s U : ℚ}
    (h : boxDrop cs (ballLo p s) (ballHi p s) = some U) {a b c : ℝ} (hf : Feasible cs a b c) {e : RV}
    (hx1 : -(s : ℝ) ≤ e.x) (hx2 : e.x ≤ s) (hy1 : -(s : ℝ) ≤ e.y) (hy2 : e.y ≤ s) (hz1 : -(s : ℝ) ≤ e.z) :
    (p.z : ℝ) - s - U ≤ (p.toR + e).z - (a + b * (p.toR + e).x + c * (p.toR + e).y) := by
  have hd := boxDrop_spec h hf (sx := p.x + e.x) (sy := p.y + e.y)
    (by simp only [ballLo]; push_cast; linarith) (by simp only [ballHi]; push_cast; linarith)
    (by simp only [ballLo]; push_cast; linarith) (by simp only [ballHi]; push_cast; linarith)
  simp only [RV.add_x, RV.add_y, RV.add_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
  linarith

theorem obsAbove_spec {cs : List TravelCorner} {g : ℚ} {o : Obs} (h : obsAbove cs g o = true) {a b c : ℝ}
    (hf : Feasible cs a b c) {q : RV} (hq : ObsMem o q) : q ∉ Grounded g a b c := by
  simp only [Grounded, Set.mem_ofPred_eq, not_le]
  cases o with
  | box name lo hi =>
    simp only [obsAbove, obsClearance] at h
    split at h
    · rename_i cl hcl
      simp only [Option.map_eq_some_iff] at hcl
      obtain ⟨U, hU, rfl⟩ := hcl
      simp only [decide_eq_true_eq] at h
      obtain ⟨b1, b2, b3, b4, b5, _⟩ := obs_bounds (o := .box name lo hi) hq
      have hd := boxDrop_spec hU hf b1 b2 b3 b4
      have h' : ((0 : ℚ) : ℝ) < ((lo.z - U - g : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      simp only [Obs.bounds] at b5
      linarith
    · exact nomatch h
  | ball name p1 p2 r =>
    simp only [obsAbove, obsClearance] at h
    split at h
    · rename_i cl hcl
      split at hcl
      · rename_i ua ub ha hb
        simp only [Option.some.injEq] at hcl
        subst hcl
        simp only [decide_eq_true_eq] at h
        set s := max r (-r)
        have hs : ((s : ℚ) : ℝ) = max (r : ℝ) (-r) := by simp only [s]; push_cast; rfl
        obtain ⟨cp, ⟨t, h0, h1, rfl⟩, hn⟩ := hq
        set e := q - (p1.toR + RV.smul t (p2.toR - p1.toR))
        have hn' : e.x ^ 2 + e.y ^ 2 + e.z ^ 2 ≤ (r : ℝ) ^ 2 := by rw [← RV.normSq_eq]; exact hn
        have ex2 : e.x ≤ s := by
          rw [hs]; exact le_absQ (by nlinarith [sq_nonneg e.y, sq_nonneg e.z])
        have ex1 : -(s : ℝ) ≤ e.x := by
          rw [hs]; have := le_absQ (a := -e.x) (r := r) (by nlinarith [sq_nonneg e.y, sq_nonneg e.z]); linarith
        have ey2 : e.y ≤ s := by
          rw [hs]; exact le_absQ (by nlinarith [sq_nonneg e.x, sq_nonneg e.z])
        have ey1 : -(s : ℝ) ≤ e.y := by
          rw [hs]; have := le_absQ (a := -e.y) (r := r) (by nlinarith [sq_nonneg e.x, sq_nonneg e.z]); linarith
        have ez1 : -(s : ℝ) ≤ e.z := by
          rw [hs]; have := le_absQ (a := -e.z) (r := r) (by nlinarith [sq_nonneg e.x, sq_nonneg e.y]); linarith
        have fa := endBall_le ha hf ex1 ex2 ey1 ey2 ez1
        have fb := endBall_le hb hf ex1 ex2 ey1 ey2 ez1
        set F := fun v : RV => v.z - (a + b * v.x + c * v.y)
        have hq' : q.z - (a + b * q.x + c * q.y) =
            F (p1.toR + e) + t * (F (p2.toR + e) - F (p1.toR + e)) := by
          simp only [F, e, RV.add_x, RV.add_y, RV.add_z, RV.sub_x, RV.sub_y, RV.sub_z, RV.smul_x, RV.smul_y,
            RV.smul_z]
          ring
        have hmin := seg_min (a := F (p1.toR + e)) (b := F (p2.toR + e)) h0 h1
        have hm : min ((p1.z : ℝ) - s - ua) ((p2.z : ℝ) - s - ub) ≤ min (F (p1.toR + e)) (F (p2.toR + e)) :=
          min_le_min fa fb
        have h' : ((0 : ℚ) : ℝ) < ((min (p1.z - s - ua) (p2.z - s - ub) - g : ℚ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        rw [hq']
        linarith
      · exact nomatch hcl
    · exact nomatch h

theorem V_1_4_1.decides (d : Design) : Decides (V_1_4_1.decide d) (V_1_4_1.Spec d) := by
  show Decides (match ground? d, travelCorners? d with
    | some g, some cs => if (steerObs d).all (obsAbove cs g) then .yes else .unknown
    | _, _ => .unknown) _
  unfold V_1_4_1.Spec
  rcases ground? d with _ | g <;> rcases travelCorners? d with _ | cs
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · dsimp only
    split_ifs with hall
    · refine ⟨fun _ a b c hf => clear_of_obs fun o ho q hq => ?_, fun h => (nomatch h)⟩
      exact obsAbove_spec (List.all_eq_true.mp hall o ho) hf hq
    · exact Decides.unknown _

def V_1_4_2_a.Spec (_ : Design) : Prop := True

theorem V_1_4_2_a.decides (d : Design) : Decides (V_1_4_2_a.decide d) (V_1_4_2_a.Spec d) := Decides.unknown _

end Chassis
