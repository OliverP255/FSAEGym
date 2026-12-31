import Fsae.Rules.Tilt
import FsaeProofs.Bridge.Fixed

/-!
# Tilt: what standing and rolling mean, and that the checker proves them

`StandsAt` is the statement. It is about every car the data allow: each axle's roll centre and load shift may be anywhere in their
ranges. `stands_sound` and `rolls_sound` tie the two checks to it.
-/

namespace Fsae
namespace Tilt

/-- A wheel at travel `t` on its axle: `q` pushes it up, its spring (never in tension) and the anti-roll bar push it down, and only at a stop
can one of them win. -/
structure Law (kw kb sag droop bump q t other : ℝ) : Prop where
  low : -droop ≤ t
  high : t ≤ bump
  up : t < bump → q ≤ kw * max 0 (t + sag) + kb * (t - other)
  down : -droop < t → kw * max 0 (t + sag) + kb * (t - other) ≤ q

/-- The numbers of one axle in one pose. -/
noncomputable def renv (C : Car) (A : Axle) (c sn s x j p td tu : ℝ) : V → ℝ
  | .c => c | .sn => sn | .s => s | .cs => √(1 - s ^ 2) | .x => x | .td => td | .tu => tu | .j => j | .p => p | v => (consts C A v : ℝ)

/-- Both wheels of the axle obey their law, and the uphill tyre is pressed no harder than its part `x` of the load says. -/
def Settled (C : Car) (A : Axle) (c sn s x j p td tu : ℝ) : Prop :=
  Law A.kw A.kb A.sagD A.droopD A.bumpD (qd.real (renv C A c sn s x j p td tu)) td tu ∧
  Law A.kw A.kb A.sagU A.droopU A.bumpU (qu.real (renv C A c sn s x j p td tu)) tu td ∧
  0 ≤ off.real (renv C A c sn s x j p td tu)

/-- The moment that turns the car back uphill, for each N of its weight. -/
noncomputable def moment (C : Car) (c sn s : ℝ) (xf jf pf df uf xr jr pr dr ur : ℝ) : ℝ :=
  C.wf * mom.real (renv C C.front c sn s xf jf pf df uf) + (1 - C.wf) * mom.real (renv C C.rear c sn s xr jr pr dr ur)

/-- Tilted by `θ`, the car has a lean, no more than 30°, at which its weight still turns it back uphill. -/
def StandsAt (C : Car) (θ : ℝ) : Prop :=
  ∀ jf jr pf pr : ℝ, C.front.jLo ≤ jf → jf ≤ C.front.jHi → C.rear.jLo ≤ jr → jr ≤ C.rear.jHi →
    C.pLo ≤ pf → pf ≤ C.pHi → C.pLo ≤ pr → pr ≤ C.pHi →
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ ∃ xf xr df uf dr ur : ℝ, 0 ≤ xf ∧ xf ≤ 1 ∧ 0 ≤ xr ∧ xr ≤ 1 ∧
      Settled C C.front (Real.cos θ) (Real.sin θ) s xf jf pf df uf ∧ Settled C C.rear (Real.cos θ) (Real.sin θ) s xr jr pr dr ur ∧
      0 < moment C (Real.cos θ) (Real.sin θ) s xf jf pf df uf xr jr pr dr ur

/-! ## Every push has an answer -/

noncomputable def answer (kw kb sag droop bump q o : ℝ) : ℝ :=
  max (-droop) (min bump (min ((q + kb * o) / kb) ((q + kb * o - kw * sag) / (kw + kb))))

theorem answer_law {kw kb sag droop bump q o : ℝ} (hw : 0 < kw) (hb : 0 < kb) (h0 : 0 ≤ droop) (h1 : 0 ≤ bump) :
    Law kw kb sag droop bump q (answer kw kb sag droop bump q o) o := by
  have hs : 0 < kw + kb := by linarith
  set t := answer kw kb sag droop bump q o with ht
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _), fun h => ?_, fun h => ?_⟩
  · have a : min bump (min ((q + kb * o) / kb) ((q + kb * o - kw * sag) / (kw + kb))) ≤ t := le_max_right _ _
    rcases min_le_iff.mp a with a | a
    · linarith
    rcases min_le_iff.mp a with a | a
    · rw [div_le_iff₀ hb] at a
      nlinarith [mul_nonneg hw.le (le_max_left 0 (t + sag))]
    · rw [div_le_iff₀ hs] at a
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (t + sag)) hw.le]
  · have a : t ≤ min bump (min ((q + kb * o) / kb) ((q + kb * o - kw * sag) / (kw + kb))) := by
      rcases le_max_iff.mp (le_of_eq ht) with a | a
      · linarith
      · exact a
    have a2 := (le_min_iff.mp a).2
    have b1 := (le_div_iff₀ hb).mp (le_min_iff.mp a2).1
    have b2 := (le_div_iff₀ hs).mp (le_min_iff.mp a2).2
    rcases max_cases 0 (t + sag) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

theorem loose_law {kw sag droop bump q : ℝ} (hw : 0 < kw) (h0 : 0 ≤ droop) (h1 : 0 ≤ bump) :
    ∃ t, ∀ o, Law kw 0 sag droop bump q t o := by
  by_cases hq : q < 0
  · refine ⟨-droop, fun o => ⟨le_rfl, by linarith, fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩⟩
    nlinarith [mul_nonneg hw.le (le_max_left 0 (-droop + sag))]
  · push Not at hq
    refine ⟨max (-droop) (min bump (q / kw - sag)), fun o => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _), fun h => ?_, fun h => ?_⟩⟩
    all_goals set t := max (-droop) (min bump (q / kw - sag)) with ht
    · rcases min_le_iff.mp (le_max_right (-droop) (min bump (q / kw - sag)) : _ ≤ t) with a | a
      · linarith
      · have b : q / kw ≤ t + sag := by linarith
        rw [div_le_iff₀ hw] at b
        nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (t + sag)) hw.le]
    · have a : t ≤ q / kw - sag := by
        rcases le_max_iff.mp (le_of_eq ht) with a | a
        · linarith
        · exact (le_min_iff.mp a).2
      have b : t + sag ≤ q / kw := by linarith
      rw [le_div_iff₀ hw] at b
      rcases max_cases 0 (t + sag) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

/-- Whatever pushes the two wheels, there are travels at which both obey their law. -/
theorem exists_travels {kw kb s₁ d₁ b₁ s₂ d₂ b₂ q r : ℝ} (hw : 0 < kw) (hb : 0 ≤ kb) (hd₁ : 0 ≤ d₁) (hb₁ : 0 ≤ b₁) (hd₂ : 0 ≤ d₂)
    (hb₂ : 0 ≤ b₂) : ∃ t u, Law kw kb s₁ d₁ b₁ q t u ∧ Law kw kb s₂ d₂ b₂ r u t := by
  rcases eq_or_lt_of_le hb with e | hb
  · subst e
    obtain ⟨t, ht⟩ := loose_law (sag := s₁) (q := q) hw hd₁ hb₁
    obtain ⟨u, hu⟩ := loose_law (sag := s₂) (q := r) hw hd₂ hb₂
    exact ⟨t, u, ht u, hu t⟩
  · have hc : Continuous fun t => answer kw kb s₁ d₁ b₁ q (answer kw kb s₂ d₂ b₂ r t) := by
      unfold answer; fun_prop
    obtain ⟨t, -, ht⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (a := -d₁) (b := b₁) hc.continuousOn (by linarith)
      (fun t _ => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    refine ⟨t, answer kw kb s₂ d₂ b₂ r t, ?_, answer_law hw hb hd₂ hb₂⟩
    have := answer_law (sag := s₁) (q := q) (o := answer kw kb s₂ d₂ b₂ r t) hw hb hd₁ hb₁
    rwa [show answer kw kb s₁ d₁ b₁ q (answer kw kb s₂ d₂ b₂ r t) = t from ht] at this

/-! ## The bounds of a wheel's travel -/

theorem travel_holds {kw kb sag droop bump : ℚ} {q t o : ℝ} {Q O : Iv} (hw : 0 < kw) (hb : 0 ≤ kb) (hq : Q.Holds q) (ho : O.Holds o)
    (L : Law kw kb sag droop bump q t o) : ((wheelK kw kb sag droop bump).travel Q O).Holds t := by
  have hw' : (0 : ℝ) < kw := by exact_mod_cast hw
  have hb' : (0 : ℝ) ≤ kb := by exact_mod_cast hb
  have hs : (0 : ℝ) < kw + kb := by linarith
  have h1 := Iv.one_pos
  -- the two lines the law can put the wheel on
  have lin : ((((wheelK kw kb sag droop bump).inv |> Q.mul).sub (wheelK kw kb sag droop bump).off).add
      ((wheelK kw kb sag droop bump).share.mul O)).Holds ((q - kw * sag + kb * o) / (kw + kb)) := by
    have := Iv.holds_add (Iv.holds_sub (Iv.holds_mul hq (Iv.holds_ofRat (1 / (kw + kb)))) (Iv.holds_ofRat (kw * sag / (kw + kb))))
      (Iv.holds_mul (Iv.holds_ofRat (kb / (kw + kb))) ho)
    push_cast at this
    have e : (q - kw * sag + kb * o) / (kw + kb) = q * (1 / ((kw : ℝ) + kb)) - kw * sag / (kw + kb) + kb / (kw + kb) * o := by field_simp
    rw [e]
    exact this
  have slack : (O.add (Q.mul (wheelK kw kb sag droop bump).barInv)).Holds (o + q * (1 / kb)) := by
    have := Iv.holds_add ho (Iv.holds_mul hq (Iv.holds_ofRat (1 / kb)))
    push_cast at this
    exact this
  have low : (wheelK kw kb sag droop bump).low.Holds (-droop) := by
    have := Iv.holds_ofRat (-droop); push_cast at this; exact this
  have top : (wheelK kw kb sag droop bump).top.Holds bump := Iv.holds_ofRat bump
  have nsag : (wheelK kw kb sag droop bump).nsag.Holds (-sag) := by
    have := Iv.holds_ofRat (-sag); push_cast at this; exact this
  have T0 : -(droop : ℝ) * Iv.one ≤ t * Iv.one := mul_le_mul_of_nonneg_right L.low h1.le
  have T1 : t * Iv.one ≤ bump * Iv.one := mul_le_mul_of_nonneg_right L.high h1.le
  have kbe : (wheelK kw kb sag droop bump).kb = kb := rfl
  unfold WheelK.travel Iv.Holds
  dsimp only
  rw [kbe]
  constructor
  · -- from below
    push_cast
    refine max_le (low.1.trans T0) ?_
    rcases eq_or_lt_of_le L.high with e | hlt
    · have tt : ((wheelK kw kb sag droop bump).top.lo : ℝ) ≤ t * Iv.one := by rw [e]; exact top.1
      split
      · exact (min_le_left _ _).trans tt
      · split
        · exact low.1.trans T0
        · exact (min_le_left _ _).trans tt
    · have U := L.up hlt
      split
      · rename_i hc
        have hc' : (((wheelK kw kb sag droop bump).nsag.hi : ℤ) : ℝ) < _ := Int.cast_lt.mpr hc
        have g : -(sag : ℝ) * Iv.one < (q - kw * sag + kb * o) / (kw + kb) * Iv.one := lt_of_le_of_lt nsag.2 (lt_of_lt_of_le hc' lin.1)
        have g' : -(sag : ℝ) < (q - kw * sag + kb * o) / (kw + kb) := lt_of_mul_lt_mul_right g h1.le
        have key : (q - kw * sag + kb * o) / (kw + kb) ≤ t := by
          rw [lt_div_iff₀ hs] at g'
          rw [div_le_iff₀ hs]
          rcases max_cases 0 (t + (sag : ℝ)) with ⟨e, f⟩ | ⟨e, -⟩
          · rw [e] at U
            nlinarith [mul_nonneg hb' (sub_nonneg.mpr f)]
          · rw [e] at U; nlinarith
        exact (min_le_right _ _).trans (lin.1.trans (mul_le_mul_of_nonneg_right key h1.le))
      · split
        · exact low.1.trans T0
        · rename_i hk
          have hk' : (0 : ℝ) < kb := lt_of_le_of_ne hb' (by exact_mod_cast Ne.symm hk)
          refine (min_le_right _ _).trans ?_
          rcases max_cases 0 (t + (sag : ℝ)) with ⟨e, -⟩ | ⟨e, -⟩
          · refine (min_le_right _ _).trans (slack.1.trans (mul_le_mul_of_nonneg_right ?_ h1.le))
            rw [e] at U
            have : q * (1 / kb) ≤ t - o := by rw [mul_one_div, div_le_iff₀ hk']; nlinarith
            linarith
          · refine (min_le_left _ _).trans (lin.1.trans (mul_le_mul_of_nonneg_right ?_ h1.le))
            rw [e] at U
            rw [div_le_iff₀ hs]; nlinarith
  · -- from above
    rcases eq_or_lt_of_le L.low with e | hlt
    · have tt : t * Iv.one ≤ ((wheelK kw kb sag droop bump).low.hi : ℝ) := by rw [← e]; exact low.2
      split
      · split
        · exact tt
        · push_cast; exact tt.trans (le_max_left _ _)
      · push_cast; exact tt.trans (le_max_left _ _)
    · have D := L.down hlt
      have m0 := le_max_left 0 (t + (sag : ℝ))
      have m1 := le_max_right 0 (t + (sag : ℝ))
      have onLin : t * Iv.one ≤ (((((wheelK kw kb sag droop bump).inv |> Q.mul).sub (wheelK kw kb sag droop bump).off).add
          ((wheelK kw kb sag droop bump).share.mul O)).hi : ℝ) := by
        refine (mul_le_mul_of_nonneg_right ?_ h1.le).trans lin.2
        rw [le_div_iff₀ hs]
        nlinarith [mul_le_mul_of_nonneg_left m1 hw'.le]
      split
      · rename_i hk
        have hk' : (kb : ℝ) = 0 := by exact_mod_cast hk
        split
        · rename_i hneg
          have n1 : ((Q.hi : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
          have n2 : q * Iv.one < 0 := lt_of_le_of_lt hq.2 n1
          have n3 : q < 0 := by by_contra h; push Not at h; nlinarith [mul_nonneg h h1.le]
          rw [hk'] at D
          nlinarith [mul_nonneg hw'.le m0]
        · push_cast; exact onLin.trans (le_max_right _ _)
      · rename_i hk
        have hk' : (0 : ℝ) < kb := lt_of_le_of_ne hb' (by exact_mod_cast Ne.symm hk)
        push_cast
        refine le_trans (le_min onLin ?_) (le_max_right _ _)
        refine (mul_le_mul_of_nonneg_right ?_ h1.le).trans slack.2
        have : t - o ≤ q * (1 / kb) := by rw [mul_one_div, le_div_iff₀ hk']; nlinarith [mul_nonneg hw'.le m0]
        linarith

/-! ## The bounds of an axle's pose -/

variable {C : Car} {A : Axle} {P : Pose} {c sn s x j p td tu : ℝ} {X : Iv}

/-- The tilt and the lean are within the intervals. -/
def PoseHolds (P : Pose) (c sn s : ℝ) : Prop := P.c.Holds c ∧ P.sn.Holds sn ∧ P.s.Holds s ∧ P.cs.Holds (√(1 - s ^ 2))

/-- The roll centre and the load shift are within the data's ranges. -/
def InRange (C : Car) (A : Axle) (j p : ℝ) : Prop := (A.jLo : ℝ) ≤ j ∧ j ≤ A.jHi ∧ (C.pLo : ℝ) ≤ p ∧ p ≤ C.pHi

theorem env_holds (hP : PoseHolds P c sn s) (hr : InRange C A j p) (hx : X.Holds x) {D U : Iv} (hd : D.Holds td) (hu : U.Holds tu) :
    ∀ v, (env (ready C A) P X D U v).Holds (renv C A c sn s x j p td tu v) := by
  intro v
  cases v
  case c => exact hP.1
  case sn => exact hP.2.1
  case s => exact hP.2.2.1
  case cs => exact hP.2.2.2
  case x => exact hx
  case td => exact hd
  case tu => exact hu
  case j => exact Iv.holds_between (Iv.holds_ofRat _) (Iv.holds_ofRat _) hr.1 hr.2.1
  case p => exact Iv.holds_between (Iv.holds_ofRat _) (Iv.holds_ofRat _) hr.2.2.1 hr.2.2.2
  all_goals exact Iv.holds_ofRat _

theorem zero_holds : (⟨0, 0⟩ : Iv).Holds 0 := by simp [Iv.Holds]

/-- The pushes on the wheels do not depend on the travels. -/
theorem qd_free (a b : ℝ) : qd.real (renv C A c sn s x j p a b) = qd.real (renv C A c sn s x j p 0 0) := rfl
theorem qu_free (a b : ℝ) : qu.real (renv C A c sn s x j p a b) = qu.real (renv C A c sn s x j p 0 0) := rfl

theorem travels_hold (g : A.Good) {q r : ℝ} {Q R : Iv} (hq : Q.Holds q) (hr : R.Holds r)
    (Ld : Law A.kw A.kb A.sagD A.droopD A.bumpD q td tu) (Lu : Law A.kw A.kb A.sagU A.droopU A.bumpU r tu td) :
    ∀ n, (travels (ready C A) Q R n).1.Holds td ∧ (travels (ready C A) Q R n).2.Holds tu
  | 0 => by
    have a (d b : ℚ) {t : ℝ} (h0 : -(d : ℝ) ≤ t) (h1 : t ≤ b) : (⟨(Iv.ofRat (-d)).lo, (Iv.ofRat b).hi⟩ : Iv).Holds t :=
      Iv.holds_between (Iv.holds_ofRat _) (Iv.holds_ofRat _) (by push_cast; exact h0) h1
    exact ⟨a _ _ Ld.low Ld.high, a _ _ Lu.low Lu.high⟩
  | n + 1 => by
    obtain ⟨-, hu⟩ := travels_hold g hq hr Ld Lu n
    have hd := travel_holds g.2.2.2.2.1 g.2.2.2.2.2.1 hq hu Ld
    exact ⟨hd, travel_holds g.2.2.2.2.1 g.2.2.2.2.2.1 hr hd Lu⟩

theorem settle_holds (g : A.Good) (hP : PoseHolds P c sn s) (hr : InRange C A j p) (hx : X.Holds x)
    (Ld : Law A.kw A.kb A.sagD A.droopD A.bumpD (qd.real (renv C A c sn s x j p td tu)) td tu)
    (Lu : Law A.kw A.kb A.sagU A.droopU A.bumpU (qu.real (renv C A c sn s x j p td tu)) tu td) :
    (settle (ready C A) P X).1.Holds td ∧ (settle (ready C A) P X).2.Holds tu := by
  rw [qd_free] at Ld
  rw [qu_free] at Lu
  have e := env_holds hP hr hx zero_holds zero_holds
  exact travels_hold g (Fm.holds e qd) (Fm.holds e qu) Ld Lu _

theorem look_holds (hP : PoseHolds P c sn s) (hr : InRange C A j p) (hx : X.Holds x) {D U : Iv} (hd : D.Holds td) (hu : U.Holds tu) :
    (look (ready C A) P X D U).1.Holds (off.real (renv C A c sn s x j p td tu)) ∧
      (look (ready C A) P X D U).2.Holds (mom.real (renv C A c sn s x j p td tu)) :=
  ⟨Fm.holds (env_holds hP hr hx hd hu) off, Fm.holds (env_holds hP hr hx hd hu) mom⟩

theorem holds_nonneg {I : Iv} {y : ℝ} (h : I.Holds y) (h0 : 0 ≤ I.lo) : 0 ≤ y := by
  have a : (0 : ℝ) ≤ I.lo := by exact_mod_cast h0
  by_contra n; push Not at n
  nlinarith [h.1, mul_neg_of_neg_of_pos n Iv.one_pos]

theorem root_holds {a b : ℚ} {y : ℝ} (a0 : 0 ≤ a) (h0 : (a : ℝ) ≤ y) (h1 : y ≤ b) : (root a b).Holds (√(1 - y ^ 2)) := by
  have a0' : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have ha := Iv.holds_ofInterval (Interval.holds_sqrt (1 - a ^ 2))
  have hb := Iv.holds_ofInterval (Interval.holds_sqrt (1 - b ^ 2))
  push_cast at ha hb
  exact Iv.holds_between hb ha (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_le_sqrt (by nlinarith))

theorem span_holds {a b : ℚ} {y : ℝ} (h0 : (a : ℝ) ≤ y) (h1 : y ≤ b) : (span a b).Holds y :=
  Iv.holds_between (Iv.holds_ofRat a) (Iv.holds_ofRat b) h0 h1

/-! ## Standing -/

/-- `StandsAt`, for the tilt with cosine `c`. -/
def StandsC (C : Car) (c : ℝ) : Prop :=
  ∀ jf jr pf pr : ℝ, InRange C C.front jf pf → InRange C C.rear jr pr →
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ ∃ xf xr df uf dr ur : ℝ, 0 ≤ xf ∧ xf ≤ 1 ∧ 0 ≤ xr ∧ xr ≤ 1 ∧
      Settled C C.front c (√(1 - c ^ 2)) s xf jf pf df uf ∧ Settled C C.rear c (√(1 - c ^ 2)) s xr jr pr dr ur ∧
      0 < moment C c (√(1 - c ^ 2)) s xf jf pf df uf xr jr pr dr ur

theorem standsAt_iff {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : StandsAt C θ ↔ StandsC C (Real.cos θ) := by
  have e : √(1 - Real.cos θ ^ 2) = Real.sin θ := (Real.sin_eq_sqrt_one_sub_cos_sq h0 h1).symm
  unfold StandsAt StandsC InRange
  rw [e]
  constructor
  · intro h jf jr pf pr a b
    exact h jf jr pf pr a.1 a.2.1 b.1 b.2.1 a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2
  · intro h jf jr pf pr a b c d e f g i
    exact h jf jr pf pr ⟨a, b, e, f⟩ ⟨c, d, g, i⟩

theorem shows_sound (g : C.Good) {c₁ c₂ s xf xr : ℚ} (h : Shows (ready C C.front) (ready C C.rear) C.wf c₁ c₂ s xf xr = true)
    (c0 : 0 ≤ c₁) {c : ℝ} (h1 : (c₁ : ℝ) ≤ c) (h2 : c ≤ c₂) : StandsC C c := by
  simp only [Shows, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨s0, s1, xf0, xf1, xr0, xr1⟩, of, or, m⟩ := h
  have hP : PoseHolds ⟨span c₁ c₂, root c₁ c₂, .ofRat s, root s s⟩ c (√(1 - c ^ 2)) s :=
    ⟨span_holds h1 h2, root_holds c0 h1 h2, Iv.holds_ofRat s, root_holds s0 le_rfl le_rfl⟩
  intro jf jr pf pr rf rr
  have pos {A : Axle} (gA : A.Good) (x j p : ℝ) : ∃ t u : ℝ,
      Law A.kw A.kb A.sagD A.droopD A.bumpD (qd.real (renv C A c (√(1 - c ^ 2)) s x j p 0 0)) t u ∧
      Law A.kw A.kb A.sagU A.droopU A.bumpU (qu.real (renv C A c (√(1 - c ^ 2)) s x j p 0 0)) u t := by
    obtain ⟨-, -, -, -, w, b, -, d1, d2, d3, d4⟩ := gA
    exact exists_travels (by exact_mod_cast w) (by exact_mod_cast b) (by exact_mod_cast d1) (by exact_mod_cast d2) (by exact_mod_cast d3)
      (by exact_mod_cast d4)
  obtain ⟨df, uf, Ldf, Luf⟩ := pos g.1 xf jf pf
  obtain ⟨dr, ur, Ldr, Lur⟩ := pos g.2.1 xr jr pr
  rw [← qd_free df uf] at Ldf
  rw [← qu_free df uf] at Luf
  rw [← qd_free dr ur] at Ldr
  rw [← qu_free dr ur] at Lur
  obtain ⟨a1, a2⟩ := settle_holds g.1 hP rf (Iv.holds_ofRat xf) Ldf Luf
  obtain ⟨b1, b2⟩ := settle_holds g.2.1 hP rr (Iv.holds_ofRat xr) Ldr Lur
  obtain ⟨F1, F2⟩ := look_holds hP rf (Iv.holds_ofRat xf) a1 a2
  obtain ⟨R1, R2⟩ := look_holds hP rr (Iv.holds_ofRat xr) b1 b2
  have s1' : (s : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).mpr s1; push_cast at this; exact this
  refine ⟨s, by exact_mod_cast s0, s1', xf, xr, df, uf, dr, ur, by exact_mod_cast xf0, by exact_mod_cast xf1,
    by exact_mod_cast xr0, by exact_mod_cast xr1, ⟨Ldf, Luf, holds_nonneg F1 of⟩, ⟨Ldr, Lur, holds_nonneg R1 or⟩, ?_⟩
  have M := Iv.holds_add (Iv.holds_mul (Iv.holds_ofRat C.wf) F2) (Iv.holds_mul (Iv.holds_ofRat (1 - C.wf)) R2)
  push_cast at M
  have m' : (0 : ℝ) < ((both (.ofRat C.wf) (.ofRat (1 - C.wf)) _ _).lo : ℤ) := Int.cast_pos.mpr m
  exact (mul_pos_iff_of_pos_right Iv.one_pos).mp (lt_of_lt_of_le m' M.1)

theorem standsOn_sound (g : C.Good) {guess : ℚ → Option (ℚ × ℚ × ℚ)} :
    ∀ (n : ℕ) (c₁ c₂ : ℚ), standsOn (ready C C.front) (ready C C.rear) guess C.wf n c₁ c₂ = true → 0 ≤ c₁ →
      ∀ c : ℝ, (c₁ : ℝ) ≤ c → c ≤ c₂ → StandsC C c
  | 0, _, _, h, _, _, _, _ => by simp [standsOn] at h
  | n + 1, c₁, c₂, h, c0, c, h1, h2 => by
    unfold standsOn at h
    split at h
    · simp at h
    · rw [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨a, b⟩
      · exact shows_sound g h c0 h1 h2
      · have c12 : c₁ ≤ c₂ := by exact_mod_cast h1.trans h2
        rcases le_total c (((c₁ + c₂) / 2 : ℚ) : ℝ) with k | k
        · exact standsOn_sound g n _ _ a c0 c h1 k
        · exact standsOn_sound g n _ _ b (by linarith) c k h2

/-- A car stands if each half of its ranges does. -/
theorem halves_stand {D E : Car} (h : C.halves = some (D, E)) {θ : ℝ} (hD : StandsAt D θ) (hE : StandsAt E θ) : StandsAt C θ := by
  unfold Car.halves at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      intro jf jr pf pr a b c d e f g i
      rcases le_total jf (((C.front.jLo + C.front.jHi) / 2 : ℚ) : ℝ) with q | q
      · exact hD jf jr pf pr a q c d e f g i
      · exact hE jf jr pf pr q b c d e f g i
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      intro jf jr pf pr a b c d e f g i
      rcases le_total jr (((C.rear.jLo + C.rear.jHi) / 2 : ℚ) : ℝ) with q | q
      · exact hD jf jr pf pr a b c q e f g i
      · exact hE jf jr pf pr a b q d e f g i

theorem each_stands {f : Car → Bool} {θ : ℝ} (hf : ∀ C, f C = true → StandsAt C θ) : ∀ (n : ℕ) (C : Car), C.each f n = true → StandsAt C θ
  | 0, C, h => hf C h
  | n + 1, C, h => by
    unfold Car.each at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf C h
    · split at h
      · cases h
      · rename_i D E e
        rw [Bool.and_eq_true] at h
        exact halves_stand e (each_stands hf n D h.1) (each_stands hf n E h.2)

theorem stands_sound (h : C.stands = true) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) : StandsAt C θ := by
  refine each_stands (fun C h => ?_) 7 C h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hp := Real.pi_pos
  refine (standsAt_iff h0 (by linarith)).mpr (standsOn_sound h.1 _ _ _ h.2 (by norm_num) _ ?_ ?_)
  · push_cast
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  · push_cast; exact Real.cos_le_one θ

/-! ## Rolling -/

attribute [local irreducible] look settle Fm.real mom off Iv.one

theorem le_clearMom {R : Ready} {D U : Iv} (m : ℤ) : m ≤ clearMom R P X D U m := by
  unfold clearMom
  dsimp only
  by_cases k : (look R P X D U).1.hi < 0 ∨ (look R P X D U).2.hi ≤ m
  · rw [ite_eq_left k]
  · rw [ite_eq_right k]; push Not at k; exact k.2.le

theorem clearMom_sound (hP : PoseHolds P c sn s) (hr : InRange C A j p) (hx : X.Holds x) {D U : Iv} (hd : D.Holds td) (hu : U.Holds tu)
    (h0 : 0 ≤ off.real (renv C A c sn s x j p td tu)) (m : ℤ) :
    mom.real (renv C A c sn s x j p td tu) * (Iv.one : ℝ) ≤ (clearMom (ready C A) P X D U m : ℝ) := by
  obtain ⟨O, M⟩ := look_holds hP hr hx hd hu
  unfold clearMom
  dsimp only
  by_cases k : (look (ready C A) P X D U).1.hi < 0 ∨ (look (ready C A) P X D U).2.hi ≤ m
  · rw [ite_eq_left k]
    rcases k with k | k
    · have k' : (((look (ready C A) P X D U).1.hi : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr k
      have := mul_nonneg h0 Iv.one_pos.le
      exact absurd (O.2.trans_lt k') (not_lt.mpr this)
    · exact M.2.trans (Int.cast_le.mpr k)
  · rw [ite_eq_right k]; exact M.2

theorem le_overTravel {R : Ready} {D : Iv} : ∀ (n : ℕ) (lo hi m : ℤ), m ≤ overTravel R P X D n lo hi m
  | 0, _, _, m => le_clearMom m
  | n + 1, lo, hi, m => by
    rw [overTravel]
    split
    · exact le_clearMom m
    · exact (le_overTravel n _ _ m).trans (le_overTravel n _ _ _)

theorem overTravel_sound (hP : PoseHolds P c sn s) (hr : InRange C A j p) (hx : X.Holds x) {D : Iv} (hd : D.Holds td)
    (h0 : 0 ≤ off.real (renv C A c sn s x j p td tu)) :
    ∀ (n : ℕ) (lo hi m : ℤ), (⟨lo, hi⟩ : Iv).Holds tu →
      mom.real (renv C A c sn s x j p td tu) * (Iv.one : ℝ) ≤ (overTravel (ready C A) P X D n lo hi m : ℝ)
  | 0, _, _, m, hu => clearMom_sound hP hr hx hd hu h0 m
  | n + 1, lo, hi, m, hu => by
    rw [overTravel]
    split
    · exact clearMom_sound hP hr hx hd hu h0 m
    · rcases le_total (tu * (Iv.one : ℝ)) (((lo + hi) / 2 : ℤ) : ℝ) with q | q
      · exact (overTravel_sound hP hr hx hd h0 n lo ((lo + hi) / 2) m ⟨hu.1, q⟩).trans (Int.cast_le.mpr (le_overTravel n _ _ _))
      · exact overTravel_sound hP hr hx hd h0 n _ _ _ ⟨q, hu.2⟩

theorem le_most {R : Ready} : ∀ (n : ℕ) (x₁ x₂ : ℚ) (m : ℤ), m ≤ most R P n x₁ x₂ m
  | 0, _, _, m => le_overTravel _ _ _ m
  | n + 1, x₁, x₂, m => by
    rw [most]
    split
    · exact le_clearMom m
    · exact (le_most n _ _ m).trans (le_most n _ _ _)

theorem most_sound (g : A.Good) (hP : PoseHolds P c sn s) (hr : InRange C A j p) (S : Settled C A c sn s x j p td tu) :
    ∀ (n : ℕ) (x₁ x₂ : ℚ) (m : ℤ), (x₁ : ℝ) ≤ x → x ≤ x₂ →
      mom.real (renv C A c sn s x j p td tu) * (Iv.one : ℝ) ≤ (most (ready C A) P n x₁ x₂ m : ℝ)
  | 0, x₁, x₂, m, h1, h2 => by
    obtain ⟨a, b⟩ := settle_holds g hP hr (span_holds h1 h2) S.1 S.2.1
    exact overTravel_sound hP hr (span_holds h1 h2) a S.2.2 _ _ _ m b
  | n + 1, x₁, x₂, m, h1, h2 => by
    rw [most]
    split
    · obtain ⟨a, b⟩ := settle_holds g hP hr (span_holds h1 h2) S.1 S.2.1
      exact clearMom_sound hP hr (span_holds h1 h2) a b S.2.2 m
    · rcases le_total x (((x₁ + x₂) / 2 : ℚ) : ℝ) with q | q
      · exact (most_sound g hP hr S n x₁ ((x₁ + x₂) / 2) m h1 q).trans (Int.cast_le.mpr (le_most n _ _ _))
      · exact most_sound g hP hr S n _ _ _ q h2

theorem rollsOn_sound (g : C.Good) {ci si : Iv} (hc : ci.Holds c) (hs : si.Holds sn) {xf jf pf df uf xr jr pr dr ur : ℝ}
    (rf : InRange C C.front jf pf) (rr : InRange C C.rear jr pr) (xf0 : 0 ≤ xf) (xf1 : xf ≤ 1) (xr0 : 0 ≤ xr) (xr1 : xr ≤ 1)
    (Sf : Settled C C.front c sn s xf jf pf df uf) (Sr : Settled C C.rear c sn s xr jr pr dr ur) :
    ∀ (n k : ℕ) (s₁ s₂ : ℚ), rollsOn (ready C C.front) (ready C C.rear) (.ofRat C.wf) (.ofRat (1 - C.wf)) ci si n k s₁ s₂ = true →
      0 ≤ s₁ → (s₁ : ℝ) ≤ s → s ≤ s₂ → moment C c sn s xf jf pf df uf xr jr pr dr ur ≤ 0
  | 0, _, _, _, h, _, _, _ => by simp [rollsOn] at h
  | n + 1, k, s₁, s₂, h, s0, h1, h2 => by
    unfold rollsOn at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨a, b⟩
    · have hP : PoseHolds ⟨ci, si, span s₁ s₂, root s₁ s₂⟩ c sn s := ⟨hc, hs, span_holds h1 h2, root_holds s0 h1 h2⟩
      have F := most_sound g.1 hP rf Sf k 0 1 (-10000 * Iv.one) (by simpa using xf0) (by simpa using xf1)
      have R := most_sound g.2.1 hP rr Sr k 0 1 (-10000 * Iv.one) (by simpa using xr0) (by simpa using xr1)
      set a := most (ready C C.front) ⟨ci, si, span s₁ s₂, root s₁ s₂⟩ k 0 1 (-10000 * Iv.one)
      set b := most (ready C C.rear) ⟨ci, si, span s₁ s₂, root s₁ s₂⟩ k 0 1 (-10000 * Iv.one)
      have p1 := Iv.one_pos
      have pt (z : ℤ) : (⟨z, z⟩ : Iv).Holds ((z : ℝ) / Iv.one) := by
        constructor <;> simp [div_mul_cancel₀ _ p1.ne']
      have M := Iv.holds_add (Iv.holds_mul (Iv.holds_ofRat C.wf) (pt a)) (Iv.holds_mul (Iv.holds_ofRat (1 - C.wf)) (pt b))
      push_cast at M
      have h' : (((both (.ofRat C.wf) (.ofRat (1 - C.wf)) ⟨a, a⟩ ⟨b, b⟩).hi : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
      have T := M.2.trans h'
      have w0 : (0 : ℝ) ≤ C.wf := by exact_mod_cast g.2.2.1
      have w1 : (0 : ℝ) ≤ 1 - C.wf := by have : (C.wf : ℝ) ≤ 1 := by exact_mod_cast g.2.2.2.1
                                         linarith
      have F' := (le_div_iff₀ p1).mpr F
      have R' := (le_div_iff₀ p1).mpr R
      have T' : (C.wf : ℝ) * (a / Iv.one) + (1 - C.wf) * (b / Iv.one) ≤ 0 := by
        by_contra n; push Not at n; nlinarith [mul_pos n p1]
      unfold moment
      nlinarith [mul_le_mul_of_nonneg_left F' w0, mul_le_mul_of_nonneg_left R' w1]
    · rcases le_total s (((s₁ + s₂) / 2 : ℚ) : ℝ) with q | q
      · exact rollsOn_sound g hc hs rf rr xf0 xf1 xr0 xr1 Sf Sr n (k + 1) _ _ a s0 h1 q
      · have s12 : s₁ ≤ s₂ := by exact_mod_cast h1.trans h2
        exact rollsOn_sound g hc hs rf rr xf0 xf1 xr0 xr1 Sf Sr n (k + 1) _ _ b (by linarith) q h2

/-- When a half has no lean at which it stands, whatever its values, neither has the car. -/
theorem halves_roll {D E : Car} (h : C.halves = some (D, E)) {θ : ℝ} (hD : ¬StandsAt D θ) (hg : C.front.jLo ≤ C.front.jHi ∧ C.rear.jLo ≤ C.rear.jHi) :
    ¬StandsAt C θ := by
  unfold Car.halves at h
  dsimp only at h
  obtain ⟨g1, g2⟩ := hg
  split at h
  · cases h
  · split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine fun S => hD fun jf jr pf pr a b c d e f g i => S jf jr pf pr a (b.trans ?_) c d e f g i
      exact Rat.cast_le.mpr (by linarith)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine fun S => hD fun jf jr pf pr a b c d e f g i => S jf jr pf pr a b c (d.trans ?_) e f g i
      exact Rat.cast_le.mpr (by linarith)

/-- Halves keep the order of the ranges' ends. -/
theorem halves_order {D E : Car} (h : C.halves = some (D, E)) (hD : D.front.jLo ≤ D.front.jHi ∧ D.rear.jLo ≤ D.rear.jHi) :
    C.front.jLo ≤ C.front.jHi ∧ C.rear.jLo ≤ C.rear.jHi := by
  unfold Car.halves at h
  dsimp only at h
  split at h
  · cases h
  · split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> dsimp only at hD <;> constructor <;> linarith [hD.1, hD.2]

theorem each_rolls {f : Car → Bool} {θ : ℝ}
    (hf : ∀ C, f C = true → (C.front.jLo ≤ C.front.jHi ∧ C.rear.jLo ≤ C.rear.jHi) ∧ ¬StandsAt C θ) :
    ∀ (n : ℕ) (C : Car), C.each f n = true → (C.front.jLo ≤ C.front.jHi ∧ C.rear.jLo ≤ C.rear.jHi) ∧ ¬StandsAt C θ
  | 0, C, h => hf C h
  | n + 1, C, h => by
    unfold Car.each at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf C h
    · split at h
      · cases h
      · rename_i D E e
        rw [Bool.and_eq_true] at h
        obtain ⟨o, no⟩ := each_rolls hf n D h.1
        have o' := halves_order e o
        exact ⟨o', halves_roll e no o'⟩

/-- At 60° a car the checker says rolls has no lean at which it stands, whatever its roll centres and load shifts within their ranges. -/
theorem rolls_sound (h : C.rolls = true) : ¬StandsAt C (Real.pi / 3) := by
  refine (each_rolls (fun C h => ?_) 7 C h).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨g, -⟩, h⟩ := h
  refine ⟨⟨g.1.2.2.2.2.2.2.1, g.2.1.2.2.2.2.2.2.1⟩, ?_⟩
  have hp := Real.pi_pos
  rw [standsAt_iff (by linarith) (by linarith), Real.cos_pi_div_three]
  intro S
  have r {A : Axle} (gA : A.Good) : InRange C A A.jLo C.pLo :=
    ⟨le_rfl, by exact_mod_cast gA.2.2.2.2.2.2.1, le_rfl, by exact_mod_cast g.2.2.2.2.2.2⟩
  obtain ⟨s, s0, s1, xf, xr, df, uf, dr, ur, a0, a1, b0, b1, Sf, Sr, m⟩ := S _ _ _ _ (r g.1) (r g.2.1)
  have hc : (Iv.ofRat (1 / 2)).Holds (1 / 2 : ℝ) := by have := Iv.holds_ofRat (1 / 2); push_cast at this; exact this
  have hs : (root (1 / 2) (1 / 2)).Holds (√(1 - (1 / 2 : ℝ) ^ 2)) := root_holds (by norm_num) (by push_cast; exact le_rfl) (by push_cast; exact le_rfl)
  exact absurd m (not_lt.mpr (rollsOn_sound g hc hs (r g.1) (r g.2.1) a0 a1 b0 b1 Sf Sr _ _ _ _ h le_rfl (by simpa using s0) (by push_cast; exact s1)))

end Tilt
end Fsae
