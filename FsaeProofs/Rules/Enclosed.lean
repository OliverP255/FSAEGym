import Fsae.Rules.Details.Enclosed
import FsaeProofs.Decides

/-! # A flat ground reaches the frame before the ball: V.2.1.2 and T.1.3.1 -/

namespace Fsae.Detail

/-- `u · p` over the reals. -/
def rdot (u : ℝ × ℝ × ℝ) (p : Vec3) : ℝ := u.1 * p.x + u.2.1 * p.y + u.2.2 * p.z

/-- Whichever way flat ground comes (its direction `u`), and at whichever point of the ball (`centre + w`), it meets a point of `ps` no later. -/
def Behind (ps : List Vec3) (b : Ball) : Prop :=
  ∀ u w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 ≤ (b.r : ℝ) ^ 2 →
    ∃ q ∈ ps, rdot u b.centre + (u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2) ≤ rdot u q

theorem inTetra_sound {a b c d p : Vec3} (h : inTetra a b c d p = true) (u : ℝ × ℝ × ℝ) :
    rdot u p ≤ rdot u a ∨ rdot u p ≤ rdot u b ∨ rdot u p ≤ rdot u c ∨ rdot u p ≤ rdot u d := by
  unfold inTetra at h
  generalize weights a b c d p = W at h
  obtain ⟨i, j, k, l⟩ := W
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hl⟩, hs⟩, hx⟩, hy⟩, hz⟩ := h
  have hi' : (0:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (0:ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hs' : (i:ℝ) + j + k + l = 1 := by exact_mod_cast hs
  have hx' : (i:ℝ) * a.x + j * b.x + k * c.x + l * d.x = p.x := by exact_mod_cast hx
  have hy' : (i:ℝ) * a.y + j * b.y + k * c.y + l * d.y = p.y := by exact_mod_cast hy
  have hz' : (i:ℝ) * a.z + j * b.z + k * c.z + l * d.z = p.z := by exact_mod_cast hz
  have key : (i:ℝ) * rdot u a + j * rdot u b + k * rdot u c + l * rdot u d = rdot u p := by
    unfold rdot; rw [← hx', ← hy', ← hz']; ring
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  have e : (i:ℝ) * (rdot u p - rdot u a) + j * (rdot u p - rdot u b) + k * (rdot u p - rdot u c) + l * (rdot u p - rdot u d) = 0 := by
    linear_combination (rdot u p) * hs' - key
  have a1 := mul_nonneg hi' (sub_pos.mpr h1).le
  have a2 := mul_nonneg hj' (sub_pos.mpr h2).le
  have a3 := mul_nonneg hk' (sub_pos.mpr h3).le
  have a4 := mul_nonneg hl' (sub_pos.mpr h4).le
  have z1 : (i:ℝ) = 0 := by
    have : (i:ℝ) * (rdot u p - rdot u a) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr h1).ne'
  have z2 : (j:ℝ) = 0 := by
    have : (j:ℝ) * (rdot u p - rdot u b) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr h2).ne'
  have z3 : (k:ℝ) = 0 := by
    have : (k:ℝ) * (rdot u p - rdot u c) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr h3).ne'
  have z4 : (l:ℝ) = 0 := by
    have : (l:ℝ) * (rdot u p - rdot u d) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr h4).ne'
  rw [z1, z2, z3, z4] at hs'; norm_num at hs'

theorem inHull_sound {ps : List Vec3} {p : Vec3} (h : inHull ps p = true) (u : ℝ × ℝ × ℝ) : ∃ q ∈ ps, rdot u p ≤ rdot u q := by
  simp only [inHull, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨a, b⟩, -, ⟨c, d⟩, -, ⟨⟨⟨⟨-, ha⟩, hb⟩, hc⟩, hd⟩, ht⟩ := h
  rcases inTetra_sound ht u with h | h | h | h
  exacts [⟨_, ha, h⟩, ⟨_, hb, h⟩, ⟨_, hc, h⟩, ⟨_, hd, h⟩]

/-- For sorted coordinates the norm is below this weighted sum. -/
theorem norm_le_sorted {x y z : ℝ} (h1 : y ≤ x) (h2 : z ≤ y) (h3 : 0 ≤ z) :
    x ^ 2 + y ^ 2 + z ^ 2 ≤ (x + 4143/10000 * y + 3179/10000 * z) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (h3.trans h2), mul_nonneg (sub_nonneg.mpr h2) h3, mul_nonneg (sub_nonneg.mpr h1) h3, sq_nonneg (y - z), sq_nonneg z]

/-- Some point of the ring reaches as far in direction `u` as the unit ball does. -/
theorem ring_covers (u : ℝ × ℝ × ℝ) : ∃ k ∈ ring, 0 ≤ rdot u k ∧ u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ (rdot u k) ^ 2 := by
  obtain ⟨x, y, z⟩ := u
  have sgn : ∀ t : ℝ, ∃ s : Rat, (s = 1 ∨ s = -1) ∧ (s : ℝ) * t = |t| := fun t => by
    rcases le_total 0 t with h | h
    · exact ⟨1, .inl rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, .inr rfl, by simp [abs_of_nonpos h]⟩
  obtain ⟨sx, hsx, ex⟩ := sgn x
  obtain ⟨sy, hsy, ey⟩ := sgn y
  obtain ⟨sz, hsz, ez⟩ := sgn z
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hz := abs_nonneg z
  have mk : ∀ a b c : Rat, (a, b, c) ∈ [((1:Rat), (4143/10000:Rat), (3179/10000:Rat)), (1, 3179/10000, 4143/10000), (4143/10000, 1, 3179/10000),
      (4143/10000, 3179/10000, 1), (3179/10000, 1, 4143/10000), (3179/10000, 4143/10000, 1)] → (⟨sx * a, sy * b, sz * c⟩ : Vec3) ∈ ring := by
    intro a b c h
    simp only [ring, List.mem_flatMap, List.mem_map]
    refine ⟨(a, b, c), h, sx * a, ?_, sy * b, ?_, sz * c, ?_, rfl⟩
    · rcases hsx with rfl | rfl <;> simp
    · rcases hsy with rfl | rfl <;> simp
    · rcases hsz with rfl | rfl <;> simp
  have val : ∀ a b c : Rat, rdot (x, y, z) ⟨sx * a, sy * b, sz * c⟩ = a * |x| + b * |y| + c * |z| := by
    intro a b c; simp only [rdot]; push_cast; rw [← ex, ← ey, ← ez]; ring
  have sq : x ^ 2 + y ^ 2 + z ^ 2 = |x| ^ 2 + |y| ^ 2 + |z| ^ 2 := by simp
  simp only [sq]
  rcases le_total |y| |x| with h1 | h1 <;> rcases le_total |z| |y| with h2 | h2 <;> rcases le_total |z| |x| with h3 | h3
  · refine ⟨_, mk 1 (4143/10000) (3179/10000) (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h1 h2 hz; nlinarith⟩
  · refine ⟨_, mk 1 (4143/10000) (3179/10000) (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h1 h2 hz; nlinarith⟩
  · refine ⟨_, mk 1 (3179/10000) (4143/10000) (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h3 h2 hy; nlinarith⟩
  · refine ⟨_, mk (4143/10000) (3179/10000) 1 (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h3 h1 hy; nlinarith⟩
  · refine ⟨_, mk (4143/10000) 1 (3179/10000) (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h1 h3 hz; nlinarith⟩
  · refine ⟨_, mk (3179/10000) 1 (4143/10000) (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h2 h3 hx; nlinarith⟩
  · refine ⟨_, mk (3179/10000) (4143/10000) 1 (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h2 h1 hx; nlinarith⟩
  · refine ⟨_, mk (3179/10000) (4143/10000) 1 (by simp), ?_⟩
    rw [val]; push_cast; exact ⟨by positivity, by have := norm_le_sorted h2 h1 hx; nlinarith⟩

theorem ball_behind {ps : List Vec3} {b : Ball} (hr : 0 ≤ b.r) (h : ∀ k ∈ ring, inHull ps (b.at_ k) = true) : Behind ps b := by
  intro u w hw
  obtain ⟨k, hk, h0, hn⟩ := ring_covers u
  obtain ⟨q, hq, hle⟩ := inHull_sound (h k hk) u
  refine ⟨q, hq, le_trans ?_ hle⟩
  have hr' : (0:ℝ) ≤ b.r := by exact_mod_cast hr
  have e : rdot u (b.at_ k) = rdot u b.centre + b.r * rdot u k := by simp only [rdot, Ball.at_]; push_cast; ring
  rw [e]
  have cs : (u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2) ^ 2 ≤ (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) := by
    nlinarith [sq_nonneg (u.1 * w.2.1 - u.2.1 * w.1), sq_nonneg (u.1 * w.2.2 - u.2.2 * w.1), sq_nonneg (u.2.1 * w.2.2 - u.2.2 * w.2.1)]
  have : (u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2) ^ 2 ≤ (b.r * rdot u k) ^ 2 := by
    calc _ ≤ _ := cs
      _ ≤ (rdot u k) ^ 2 * (b.r : ℝ) ^ 2 := mul_le_mul hn hw (by positivity) (by positivity)
      _ = _ := by ring
  have := abs_le_of_sq_le_sq' this (mul_nonneg hr' h0)
  linarith [this.2]

theorem ballTri_decides (ps : List Vec3) (all : List (Vec3 × Rat)) (b : Ball) : Decides (ballTri ps all b) (Behind ps b) := by
  unfold ballTri
  split
  · exact Decides.unknown _
  rename_i hr
  split
  · rename_i h
    refine ⟨(fun e => nomatch e), fun _ hB => ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, sticksOut, Option.isSome_map, List.find?_isSome] at h
    obtain ⟨hcov, ⟨u, _, _, _⟩, -, ⟨-, hu⟩, hall⟩ := h
    simp only at hu hall
    have huR : (u.x:ℝ) ^ 2 + (u.y:ℝ) ^ 2 + (u.z:ℝ) ^ 2 = 1 := by
      have : ((vdot u u : Rat) : ℝ) = 1 := by exact_mod_cast hu
      simp only [vdot] at this; push_cast at this; linarith
    obtain ⟨q, hq, hle⟩ := hB (u.x, u.y, u.z) (b.r * u.x, b.r * u.y, b.r * u.z) (le_of_eq (by
      show (b.r * u.x : ℝ) ^ 2 + (b.r * u.y) ^ 2 + (b.r * u.z) ^ 2 = _; linear_combination (b.r : ℝ) ^ 2 * huR))
    obtain ⟨⟨p, r⟩, hp, hpq, -⟩ := hcov q hq
    obtain ⟨hr0, hlt⟩ := hall (p, r) hp
    simp only at hpq hr0 hlt
    subst hpq
    have h1 : ((vdot u p : Rat) : ℝ) + r < vdot u b.centre + b.r := by exact_mod_cast hlt
    have h0 : (0:ℝ) ≤ r := by exact_mod_cast hr0
    simp only [vdot] at h1; push_cast at h1
    simp only [rdot] at hle
    have e : (u.x * (b.r * u.x) + u.y * (b.r * u.y) + u.z * (b.r * u.z) : ℝ) = b.r := by linear_combination (b.r : ℝ) * huR
    linarith
  · simp only
    split
    · rename_i h
      refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
      have := ball_behind (not_lt.mp hr) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2)
      intro u w hw
      obtain ⟨q, hq, hle⟩ := this u w hw
      exact ⟨q, by simpa using (List.mem_filter.mp hq).2, hle⟩
    · exact Decides.unknown _

def V_2_1_2.Spec (d : Design) : Prop := ∃ bs, headAndHands d = some bs ∧ ∀ b ∈ bs, Behind (framePoints d) b
theorem V_2_1_2.decides (d : Design) : Decides (V_2_1_2.decide d) (V_2_1_2.Spec d) := by
  simp only [V_2_1_2, V_2_1_2.Spec]
  cases headAndHands d with
  | none => exact Decides.unknown _
  | some bs => exact (Decides.all fun b _ => ballTri_decides _ _ b).congr (by simp)

def T_1_3_1.Spec (d : Design) : Prop := ∃ bs, hips d = some bs ∧ ∀ b ∈ bs, Behind ((majorPoints d).map (·.1)) b
theorem T_1_3_1.decides (d : Design) : Decides (T_1_3_1.decide d) (T_1_3_1.Spec d) := by
  simp only [T_1_3_1, T_1_3_1.Spec]
  cases hips d with
  | none => exact Decides.unknown _
  | some bs => exact (Decides.all fun b _ => ballTri_decides _ _ b).congr (by simp)

end Fsae.Detail
