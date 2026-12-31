import Fsae.Exact.Fixed
import FsaeProofs.Bridge.Interval

/-!
# The fixed-point reading of a formula contains its real value
-/

namespace Fsae

namespace Iv

/-- The real number `x` lies in the interval. -/
def Holds (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * (one : ℝ) ∧ x * (one : ℝ) ≤ (I.hi : ℝ)

theorem one_pos : (0 : ℝ) < (one : ℝ) := by norm_num [one]
theorem one_pos' : (0 : ℤ) < one := by norm_num [one]

theorem down_le {a b : ℤ} (hb : 0 < b) : ((down a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem le_up {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ ((up a b : ℤ) : ℝ) := by
  have h := down_le (a := -a) hb
  unfold down at h
  unfold up
  push_cast at h ⊢
  have e : (-(a : ℝ)) / b = -((a : ℝ) / b) := by ring
  rw [e] at h
  linarith

theorem holds_ofRat (q : ℚ) : Holds (ofRat q) (q : ℝ) := by
  have hd : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have e : (q : ℝ) * (one : ℝ) = ((q.num * one : ℤ) : ℝ) / ((q.den : ℤ) : ℝ) := by
    rw [Rat.cast_def]; push_cast; ring
  unfold Holds ofRat
  rw [e]
  exact ⟨down_le hd, le_up hd⟩

/-- Between two numbers' intervals: the lower end of the first and the upper end of the second. -/
theorem holds_between {I J : Iv} {a b x : ℝ} (ha : Holds I a) (hb : Holds J b) (h0 : a ≤ x) (h1 : x ≤ b) : Holds ⟨I.lo, J.hi⟩ x :=
  ⟨ha.1.trans (mul_le_mul_of_nonneg_right h0 one_pos.le), (mul_le_mul_of_nonneg_right h1 one_pos.le).trans hb.2⟩

theorem holds_ofInterval {I : Interval} {x : ℝ} (h : I.Holds x) : Holds (ofInterval I) x :=
  holds_between (holds_ofRat I.lo) (holds_ofRat I.hi) h.1 h.2

theorem holds_add {a b : Iv} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) : Holds (add a b) (x + y) := by
  unfold Holds add at *
  push_cast
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem holds_sub {a b : Iv} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) : Holds (sub a b) (x - y) := by
  unfold Holds sub at *
  push_cast
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem mul_corners {a b c d X Y : ℝ} (h1 : a ≤ X) (h2 : X ≤ b) (h3 : c ≤ Y) (h4 : Y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y ∧ X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have lo : ∀ t : ℝ, min (t * c) (t * d) ≤ t * Y ∧ t * Y ≤ max (t * c) (t * d) := by
    intro t
    rcases le_total 0 t with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 h), (mul_le_mul_of_nonneg_left h4 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 h), (mul_le_mul_of_nonpos_left h3 h).trans (le_max_left _ _)⟩
  rcases le_total 0 Y with h | h
  · exact ⟨((min_le_left _ _).trans (lo a).1).trans (mul_le_mul_of_nonneg_right h1 h),
      (mul_le_mul_of_nonneg_right h2 h).trans ((lo b).2.trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans (lo b).1).trans (mul_le_mul_of_nonpos_right h2 h),
      (mul_le_mul_of_nonpos_right h1 h).trans ((lo a).2.trans (le_max_left _ _))⟩

theorem holds_mul {a b : Iv} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) : Holds (mul a b) (x * y) := by
  obtain ⟨l, u⟩ := mul_corners ha.1 ha.2 hb.1 hb.2
  have e : x * y * (one : ℝ) = x * one * (y * one) / one := by field_simp [one_pos.ne']
  unfold Holds
  rw [e]
  simp only [mul]
  constructor
  · refine (down_le one_pos').trans (div_le_div_of_nonneg_right ?_ one_pos.le)
    push_cast
    exact l
  · refine le_trans (div_le_div_of_nonneg_right ?_ one_pos.le) (le_up one_pos')
    push_cast
    exact u

end Iv

/-- A formula read over the reals. -/
def Fm.real {V} (e : V → ℝ) : Fm V → ℝ
  | .var v => e v
  | .int n => n
  | .add a b => a.real e + b.real e
  | .sub a b => a.real e - b.real e
  | .mul a b => a.real e * b.real e

theorem Fm.holds {V} {e : V → Iv} {r : V → ℝ} (h : ∀ v, (e v).Holds (r v)) : ∀ f : Fm V, (f.iv e).Holds (f.real r)
  | .var v => h v
  | .int n => by constructor <;> simp [Fm.iv, Fm.real]
  | .add a b => Iv.holds_add (Fm.holds h a) (Fm.holds h b)
  | .sub a b => Iv.holds_sub (Fm.holds h a) (Fm.holds h b)
  | .mul a b => Iv.holds_mul (Fm.holds h a) (Fm.holds h b)

end Fsae
