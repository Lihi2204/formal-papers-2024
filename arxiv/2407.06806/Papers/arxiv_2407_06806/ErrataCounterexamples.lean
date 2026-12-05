module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineSobolev
public import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
public import Papers.arxiv_2407_06806.Hyperuniformity
public import Papers.arxiv_2407_06806.LimitTheorem1D
public import Papers.arxiv_2407_06806.LimitTheoremNd

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Standing-Hypothesis Non-Vacuity Witnesses and Literal-Statement Disproofs

Formal standing-hypothesis non-vacuity checks and counterexamples under standard Lean axioms for
`arXiv:2407.06806` (`main.tex`):

1. **Non-vacuity witnesses (`nonvacuity_thm_LTMA`, `nonvacuity_thm_LTMAd`)**: construct explicit
   non-degenerate moving averages driven by the Dickman subordinator `dickmanLevyMeasure` and the
   bilateral exponential `W^{1,1}(ℝ)` kernel `TauCeti.W1p.realLineExpAbs` satisfying all standing
   hypotheses of Theorems 1 and 2 (including Rajput–Rosiński `(i)`–`(iii)`, antipersistence,
   hyperuniformity, finite nonzero variance, and weak convergence to the multi-corner limit).
2. **Literal `thm:LTMA` disproof (`disproof_literal_thm_LTMA`)**: disproves the single-term
   1D limit claimed in `main.tex` lines 218–222 (`-∫_ℝ g(l - s) Λ(ds)`).
3. **Literal `Example (4)` disproofs (`disproof_literal_example4_reflection_shotNoise`,
   `disproof_literal_example4_reflection_idMovingAverage`,
   `disproof_literal_example4_convergence`)**: disproves both the sign-less reflection identity
   (`main.tex` line 283) and the one-term limit convergence at `m = 1, l_1 = 0` (`main.tex` line
   281).
4. **Literal `thm:LTMAd` disproofs (`disproof_literal_thm_LTMAd`,
   `disproof_literal_thm_LTMAd_dim2`)**: disproves the single-term `d`-dimensional limit claimed in
   `main.tex` lines 291–297 for every `d ≥ 1` (and explicitly at `d = 2`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti.W1p
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_06806

/-! ### Private modulus, integrability, and positivity helpers -/

section Helpers

private lemma integrable_expNegAbs_sq_real :
    Integrable (fun u : ℝ ↦ Real.exp (-|u|) ^ 2) volume := by
  have heq : (fun u : ℝ ↦ Real.exp (-|u|) ^ 2) = fun u : ℝ ↦ Real.exp (-2 * |u|) :=
    funext fun u ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * |u|)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).congr_fun
      (fun u hu ↦ by rw [abs_of_nonpos hu]; ring_nf) measurableSet_Iic
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * |u|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  rw [heq, ← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_expNegAbs_sq_prod (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∏ j : Fin d, Real.exp (-|x j|)) ^ 2) volume := by
  simpa only [Finset.prod_pow] using
    integrable_prod_euclideanSpace (fun _ : Fin d ↦ integrable_expNegAbs_sq_real)

private lemma integrable_one_sub_cos_expNegAbs_prod (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      1 - Real.cos (∏ j : Fin d, Real.exp (-|x j|))) volume := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      1 - Real.cos (∏ j : Fin d, Real.exp (-|x j|))) :=
    measurable_const.sub (Real.continuous_cos.measurable.comp (Finset.measurable_prod Finset.univ
      fun j _ ↦ Real.continuous_exp.measurable.comp
        (continuous_abs.measurable.comp (EuclideanSpace.proj j).continuous.measurable).neg))
  refine ((integrable_expNegAbs_sq_prod d).div_const 2).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hb := one_sub_cos_bounds (∏ j : Fin d, Real.exp (-|x j|))
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

private lemma integral_one_sub_cos_expNegAbs_prod_pos (d : ℕ) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), (1 - Real.cos (∏ j : Fin d, Real.exp (-|x j|))) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - Real.cos (∏ j : Fin d, Real.exp (-|x j|))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ0 : 0 < φ 0 := by
    have hcos : Real.cos 1 < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one
      simpa only [Real.cos_zero] using this
    simpa [φ] using sub_pos.mpr hcos
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ 0 / 2) (half_pos hφ0)
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 r) :=
    Metric.measure_ball_pos volume 0 hr0
  have hball_fin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 r) < ⊤ :=
    measure_ball_lt_top
  have hsub_pos : 0 < (φ 0 / 2) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 r) :=
    mul_pos (half_pos hφ0) (ENNReal.toReal_pos hball_pos.ne' hball_fin.ne)
  have h_le_ball : (φ 0 / 2) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 r) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, φ x := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := eNorm_lt_top.ne))
      (integrable_one_sub_cos_expNegAbs_prod d).integrableOn measurableSet_ball fun x hx ↦ ?_
    have hdist := hr (Metric.mem_ball.mp hx)
    rw [Real.dist_eq] at hdist
    linarith [abs_lt.mp hdist]
  exact hsub_pos.trans_le (h_le_ball.trans (setIntegral_le_integral
    (integrable_one_sub_cos_expNegAbs_prod d)
    (Eventually.of_forall fun x ↦ (one_sub_cos_bounds _).1)))

private lemma integrable_one_sub_cos_expNegAbs_real :
    Integrable (fun s : ℝ ↦ 1 - Real.cos (Real.exp (-|s|))) volume := by
  have hm : Measurable (fun s : ℝ ↦ 1 - Real.cos (Real.exp (-|s|))) := by fun_prop
  refine (integrable_expNegAbs_sq_real.div_const 2).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  have hb := one_sub_cos_bounds (Real.exp (-|s|))
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

private lemma integral_one_sub_cos_expNegAbs_real_pos :
    0 < ∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|))) := by
  let φ : ℝ → ℝ := fun s ↦ 1 - Real.cos (Real.exp (-|s|))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ0 : 0 < φ 0 := by
    have hcos : Real.cos 1 < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one
      simpa only [Real.cos_zero] using this
    simpa [φ] using sub_pos.mpr hcos
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ 0 / 2) (half_pos hφ0)
  have hvol : (volume : Measure ℝ).real (Set.Ioo (-r) r) = 2 * r := by
    rw [measureReal_def, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by linarith)]
  have hsub_pos : 0 < (φ 0 / 2) * (volume : Measure ℝ).real (Set.Ioo (-r) r) := by
    rw [hvol]; positivity
  have h_le : (φ 0 / 2) * (volume : Measure ℝ).real (Set.Ioo (-r) r) ≤
      ∫ s in Set.Ioo (-r) r, φ s := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      (integrableOn_const (hs := (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top).ne)
        (hC := eNorm_lt_top.ne))
      integrable_one_sub_cos_expNegAbs_real.integrableOn measurableSet_Ioo fun s hs ↦ ?_
    have hdist := hr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)
    rw [Real.dist_eq] at hdist
    linarith [abs_lt.mp hdist]
  exact hsub_pos.trans_le (h_le.trans (setIntegral_le_integral
    integrable_one_sub_cos_expNegAbs_real (Eventually.of_forall fun s ↦ (one_sub_cos_bounds _).1)))

private lemma integrable_sin_expNegAbs_real :
    Integrable (fun s : ℝ ↦ Real.sin (Real.exp (-|s|))) volume := by
  have hm : Measurable (fun s : ℝ ↦ Real.sin (Real.exp (-|s|))) := by fun_prop
  refine (integrable_wholeLineEval realLineExpAbs).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  have hs_pos : 0 < Real.sin (Real.exp (-|s|)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.exp_pos _)
      ((Real.exp_le_one_iff.mpr (by simp)).trans_lt (by linarith [Real.two_le_pi]))
  rw [Real.norm_of_nonneg hs_pos.le, wholeLineEval_realLineExpAbs]
  exact (Real.sin_lt (Real.exp_pos _)).le

private lemma integral_sin_expNegAbs_real_bounds :
    0 < ∫ s : ℝ, Real.sin (Real.exp (-|s|)) ∧ ∫ s : ℝ, Real.sin (Real.exp (-|s|)) < 2 := by
  have h1 : 0 < ∫ s : ℝ, Real.sin (Real.exp (-|s|)) := by
    let φ : ℝ → ℝ := fun s ↦ Real.sin (Real.exp (-|s|))
    have hφ_cont : Continuous φ := by fun_prop
    have hφ0 : 0 < φ 0 := by
      simpa [φ] using Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
    obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ 0 / 2) (half_pos hφ0)
    have hvol : (volume : Measure ℝ).real (Set.Ioo (-r) r) = 2 * r := by
      rw [measureReal_def, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofReal (by linarith)]
    have hsub_pos : 0 < (φ 0 / 2) * (volume : Measure ℝ).real (Set.Ioo (-r) r) := by
      rw [hvol]; positivity
    have h_le : (φ 0 / 2) * (volume : Measure ℝ).real (Set.Ioo (-r) r) ≤
        ∫ s in Set.Ioo (-r) r, φ s := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on
        (integrableOn_const (hs := (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top).ne)
          (hC := eNorm_lt_top.ne))
        integrable_sin_expNegAbs_real.integrableOn measurableSet_Ioo fun s hs ↦ ?_
      have hdist := hr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp hdist]
    refine hsub_pos.trans_le (h_le.trans (setIntegral_le_integral integrable_sin_expNegAbs_real
      (Eventually.of_forall fun s ↦ (Real.sin_pos_of_pos_of_lt_pi (Real.exp_pos _)
        ((Real.exp_le_one_iff.mpr (by simp)).trans_lt (by linarith [Real.two_le_pi]))).le)))
  have hg_int : Integrable (fun s : ℝ ↦ Real.exp (-|s|)) volume := by
    simpa only [funext wholeLineEval_realLineExpAbs] using integrable_wholeLineEval realLineExpAbs
  have h2 : ∫ s : ℝ, Real.sin (Real.exp (-|s|)) < 2 := by
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-|s|) - Real.sin (Real.exp (-|s|))
    have hψ_cont : Continuous ψ := by fun_prop
    have hψ_int : Integrable ψ volume := hg_int.sub integrable_sin_expNegAbs_real
    have hψ0 : 0 < ψ 0 := by simpa [ψ] using sub_pos.mpr (Real.sin_lt one_pos)
    obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt (ψ 0 / 2) (half_pos hψ0)
    have hvol : (volume : Measure ℝ).real (Set.Ioo (-r) r) = 2 * r := by
      rw [measureReal_def, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofReal (by linarith)]
    have hsub_pos : 0 < (ψ 0 / 2) * (volume : Measure ℝ).real (Set.Ioo (-r) r) := by
      rw [hvol]; positivity
    have h_le : (ψ 0 / 2) * (volume : Measure ℝ).real (Set.Ioo (-r) r) ≤
        ∫ s in Set.Ioo (-r) r, ψ s := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on
        (integrableOn_const (hs := (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top).ne)
          (hC := eNorm_lt_top.ne))
        hψ_int.integrableOn measurableSet_Ioo fun s hs ↦ ?_
      have hdist := hr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp hdist]
    have hψ_pos : 0 < ∫ s : ℝ, ψ s := hsub_pos.trans_le (h_le.trans (setIntegral_le_integral
      hψ_int (Eventually.of_forall fun s ↦ sub_nonneg.mpr (Real.sin_lt (Real.exp_pos _)).le)))
    have h_eq : ∫ s : ℝ, ψ s = 2 - ∫ s : ℝ, Real.sin (Real.exp (-|s|)) := by
      rw [integral_sub hg_int integrable_sin_expNegAbs_real]
      have h2_eq : ∫ s : ℝ, Real.exp (-|s|) = 2 := by
        simpa only [funext wholeLineEval_realLineExpAbs] using integral_realLineExpAbs_eq
      rw [h2_eq]
    linarith
  exact ⟨h1, h2⟩

private lemma memLp_two_expAbsWeakDeriv :
    MemLp (fun x : ℝ ↦ -Real.sign x * Real.exp (-|x|)) 2 volume := by
  refine (memLp_two_iff_integrable_sq measurable_expAbsWeakDeriv.aestronglyMeasurable).mpr ?_
  refine integrable_expNegAbs_sq_real.mono'
    ((measurable_expAbsWeakDeriv.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, neg_sq]
  have hs : Real.sign x ^ 2 ≤ 1 := by
    rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
  exact mul_le_of_le_one_left (sq_nonneg _) hs

private lemma integral_sq_expAbsWeakDeriv_pos :
    0 < ∫ x : ℝ, (-Real.sign x * Real.exp (-|x|)) ^ 2 := by
  let φ : ℝ → ℝ := fun x ↦ (-Real.sign x * Real.exp (-|x|)) ^ 2
  have hint : Integrable φ volume :=
    (memLp_two_iff_integrable_sq measurable_expAbsWeakDeriv.aestronglyMeasurable).mp
      memLp_two_expAbsWeakDeriv
  have hlo : (Real.exp (-2 : ℝ)) * (volume : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, φ x := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      (integrableOn_const (hs := (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top).ne)
        (hC := eNorm_lt_top.ne))
      hint.integrableOn measurableSet_Ioo fun x hx ↦ ?_
    dsimp only [φ]
    rw [Real.sign_of_pos hx.1, neg_one_mul, neg_sq, abs_of_pos hx.1, sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hx.2])
  have hpos : 0 < Real.exp (-2 : ℝ) * (volume : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) := by
    simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      mul_one]
    exact Real.exp_pos _
  exact hpos.trans_le (hlo.trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
    sq_nonneg _)))

private lemma charFun_idMovingAverageReal_expAbs_dirac_one (c : ℝ) (hc : |c| = 1) :
    charFun ((levyControlMeasureReal (Measure.dirac (1 : ℝ))).poissonLaw.map
        (fun θ ↦ c * idMovingAverageReal (Measure.dirac (1 : ℝ))
          (wholeLineEval realLineExpAbs) 0 θ)) 1 =
      Complex.exp (((-(∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|)))) : ℝ) : ℂ) +
        ((c * (-2 + ∫ s : ℝ, Real.sin (Real.exp (-|s|))) : ℝ) : ℂ) * Complex.I) := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let G := wholeLineEval realLineExpAbs
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν := integrable_dirac eNorm_lt_top
  have hm : Measurable fun θ ↦ c * idMovingAverageReal ν G 0 θ := by
    simp_rw [idMovingAverageReal_apply]
    exact measurable_const.mul ((measurable_poissonIntegral _ _).add measurable_const)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ θ, ((1 : ℝ) : ℂ) * ((c * idMovingAverageReal ν G 0 θ : ℝ) : ℂ) * Complex.I =
      Complex.I * (c : ℂ) * (idMovingAverageReal ν G 0 θ : ℂ) from fun θ ↦ by
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_mul]; ring]
  rw [charFun_idMovingAverageReal (continuous_wholeLineEval realLineExpAbs).measurable
    (integrable_wholeLineEval realLineExpAbs) hν1 0 c]
  have hdrift : shotNoiseDriftReal ν G = 2 := by
    rw [shotNoiseDriftReal_def, integral_realLineExpAbs_eq, setIntegral_dirac]
    simp
  have h1_int : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (c : ℂ) * ((p.2 * G (0 - p.1) : ℝ) : ℂ)) - 1)
      (levyControlMeasureReal ν) := by
    have hk_int := shiftKernelReal_integrable (integrable_wholeLineEval realLineExpAbs) hν1 0
    have hk_m : Measurable (shiftKernelReal G 0) := by
      simp_rw [funext (shiftKernelReal_apply G 0)]
      exact measurable_snd.mul ((continuous_wholeLineEval realLineExpAbs).measurable.comp
        (measurable_const.sub measurable_fst))
    have h_meas : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (c : ℂ) * ((shiftKernelReal G 0 p : ℝ) : ℂ)) - 1 :=
      ((measurable_const.mul hk_m.complex_ofReal).cexp.sub measurable_const)
    refine (hk_int.norm.const_mul |c|).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · simpa only [shiftKernelReal_apply] using h_meas.aestronglyMeasurable
    · dsimp only [G]
      rw [Real.norm_eq_abs]
      simpa only [shiftKernelReal_apply] using
        norm_exp_I_mul_sub_one_le_mul c (p.2 * wholeLineEval realLineExpAbs (0 - p.1))
  have hre : (∫ p : ℝ × ℝ,
      (Complex.exp (Complex.I * (c : ℂ) * ((p.2 * G (0 - p.1) : ℝ) : ℂ)) - 1)
      ∂(levyControlMeasureReal ν)).re = -(∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|)))) := by
    have h1_int' := h1_int
    rw [levyControlMeasureReal_def] at h1_int'
    rw [← RCLike.re_eq_complex_re, ← integral_re h1_int, levyControlMeasureReal_def,
      MeasureTheory.integral_prod _ h1_int'.re]
    simp only [RCLike.re_eq_complex_re]
    have h_dirac (s : ℝ) : (∫ y : ℝ,
        (Complex.exp (Complex.I * (c : ℂ) * ((y * G (0 - s) : ℝ) : ℂ)) - 1).re ∂ν) =
        -(1 - Real.cos (Real.exp (-|s|))) := by
      rw [integral_dirac, Complex.sub_re, Complex.one_re,
        (cexp_I_mul_mul_re_im c (1 * G (0 - s))).1]
      simp only [G, wholeLineEval_realLineExpAbs, one_mul, zero_sub, abs_neg]
      rcases abs_eq zero_le_one |>.mp hc with rfl | rfl
      · simp only [one_mul]; ring
      · rw [show (-1 : ℝ) * Real.exp (-|s|) = -Real.exp (-|s|) by ring, Real.cos_neg]; ring
    simp_rw [h_dirac, integral_neg]
  have him : (∫ p : ℝ × ℝ,
      (Complex.exp (Complex.I * (c : ℂ) * ((p.2 * G (0 - p.1) : ℝ) : ℂ)) - 1)
      ∂(levyControlMeasureReal ν)).im = c * ∫ s : ℝ, Real.sin (Real.exp (-|s|)) := by
    have h1_int' := h1_int
    rw [levyControlMeasureReal_def] at h1_int'
    rw [← RCLike.im_eq_complex_im, ← integral_im h1_int, levyControlMeasureReal_def,
      MeasureTheory.integral_prod _ h1_int'.im]
    simp only [RCLike.im_eq_complex_im]
    have h_dirac (s : ℝ) : (∫ y : ℝ,
        (Complex.exp (Complex.I * (c : ℂ) * ((y * G (0 - s) : ℝ) : ℂ)) - 1).im ∂ν) =
        c * Real.sin (Real.exp (-|s|)) := by
      rw [integral_dirac, Complex.sub_im, Complex.one_im, sub_zero,
        (cexp_I_mul_mul_re_im c (1 * G (0 - s))).2]
      simp only [G, wholeLineEval_realLineExpAbs, one_mul, zero_sub, abs_neg]
      rcases abs_eq zero_le_one |>.mp hc with rfl | rfl
      · simp only [one_mul]
      · rw [show (-1 : ℝ) * Real.exp (-|s|) = -Real.exp (-|s|) by ring, Real.sin_neg]; ring
    simp_rw [h_dirac, integral_const_mul]
  congr 1
  dsimp only [G] at hdrift hre him
  apply Complex.ext
  · rw [Complex.add_re, neg_mul, neg_mul, Complex.neg_re, mul_assoc, ← Complex.ofReal_mul,
      show (Complex.I * ((c * shotNoiseDriftReal ν (wholeLineEval realLineExpAbs) : ℝ) : ℂ)).re =
        0 by simp,
      neg_zero, zero_add, hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_self, add_zero]
  · rw [Complex.add_im, neg_mul, neg_mul, Complex.neg_im, mul_assoc, ← Complex.ofReal_mul,
      show (Complex.I * ((c * shotNoiseDriftReal ν (wholeLineEval realLineExpAbs) : ℝ) : ℂ)).im =
        c * shotNoiseDriftReal ν (wholeLineEval realLineExpAbs) by simp,
      hdrift, him, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero]
    ring

private lemma charFun_idMovingAverageReal_expAbs_dirac_one_norm (c : ℝ) (hc : |c| = 1) :
    ‖charFun ((levyControlMeasureReal (Measure.dirac (1 : ℝ))).poissonLaw.map
        (fun θ ↦ c * idMovingAverageReal (Measure.dirac (1 : ℝ))
          (wholeLineEval realLineExpAbs) 0 θ)) 1‖ =
      Real.exp (-∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|)))) := by
  rw [charFun_idMovingAverageReal_expAbs_dirac_one c hc, Complex.norm_exp]
  simp

private lemma charFun_idMovingAverage_expAbs_prod_dirac_one_norm (d : ℕ) (c : ℝ) (hc : |c| = 1) :
    ‖charFun ((levyControlMeasure d (Measure.dirac (1 : ℝ))).poissonLaw.map
        (fun θ ↦ c * idMovingAverage d (Measure.dirac (1 : ℝ))
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d,
            wholeLineEval realLineExpAbs (x j)) 0 θ)) 1‖ =
      Real.exp (-∫ s : EuclideanSpace ℝ (Fin d),
        (1 - Real.cos (∏ j : Fin d, Real.exp (-|s j|)))) := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, wholeLineEval realLineExpAbs (x j)
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν := integrable_dirac eNorm_lt_top
  have hG_meas : Measurable G := Finset.measurable_prod Finset.univ fun j _ ↦
    (continuous_wholeLineEval realLineExpAbs).measurable.comp
      (EuclideanSpace.proj j).continuous.measurable
  have hG_int : Integrable G volume :=
    integrable_prod_euclideanSpace fun _ ↦ integrable_wholeLineEval realLineExpAbs
  have hm : Measurable fun θ ↦ c * idMovingAverage d ν G 0 θ := by
    simp_rw [idMovingAverage_apply]
    exact measurable_const.mul ((measurable_poissonIntegral _ _).add measurable_const)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ θ, ((1 : ℝ) : ℂ) * ((c * idMovingAverage d ν G 0 θ : ℝ) : ℂ) * Complex.I =
      Complex.I * (c : ℂ) * (idMovingAverage d ν G 0 θ : ℂ) from fun θ ↦ by
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_mul]; ring]
  rw [charFun_idMovingAverage hG_meas hG_int hν1 0 c, Complex.norm_exp, Complex.add_re,
    show (-Complex.I * (c : ℂ) * (shotNoiseDrift d ν G : ℂ)).re = 0 by
      rw [neg_mul, neg_mul, mul_assoc, ← Complex.ofReal_mul]; simp]
  rw [zero_add]
  have h1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Complex.exp (Complex.I * (c : ℂ) * ((p.2 * G (0 - p.1) : ℝ) : ℂ)) - 1)
      (levyControlMeasure d ν) := by
    have hk_int := shiftKernel_integrable hG_int hν1 0
    have hk_m : Measurable (shiftKernel G 0) := by
      simp_rw [funext (shiftKernel_apply G 0)]
      exact measurable_snd.mul (hG_meas.comp (measurable_const.sub measurable_fst))
    have h_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Complex.exp (Complex.I * (c : ℂ) * ((shiftKernel G 0 p : ℝ) : ℂ)) - 1 :=
      ((measurable_const.mul hk_m.complex_ofReal).cexp.sub measurable_const)
    refine (hk_int.norm.const_mul |c|).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · simpa only [shiftKernel_apply] using h_meas.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      simpa only [shiftKernel_apply] using norm_exp_I_mul_sub_one_le_mul c (p.2 * G (0 - p.1))
  have h1_int' := h1_int
  rw [levyControlMeasure_def] at h1_int'
  rw [← RCLike.re_eq_complex_re, ← integral_re h1_int, levyControlMeasure_def,
    MeasureTheory.integral_prod _ h1_int'.re]
  simp only [RCLike.re_eq_complex_re]
  have h_dirac (s : EuclideanSpace ℝ (Fin d)) : (∫ y : ℝ,
      (Complex.exp (Complex.I * (c : ℂ) * ((y * G (0 - s) : ℝ) : ℂ)) - 1).re ∂ν) =
      -(1 - Real.cos (∏ j : Fin d, Real.exp (-|s j|))) := by
    rw [integral_dirac, Complex.sub_re, Complex.one_re, (cexp_I_mul_mul_re_im c (1 * G (0 - s))).1]
    simp only [G, one_mul, zero_sub, PiLp.neg_apply, wholeLineEval_realLineExpAbs, abs_neg]
    rcases abs_eq zero_le_one |>.mp hc with rfl | rfl
    · simp only [one_mul]; ring
    · rw [show (-1 : ℝ) * ∏ j : Fin d, Real.exp (-|s j|) =
        -∏ j : Fin d, Real.exp (-|s j|) by ring, Real.cos_neg]; ring
  simp_rw [h_dirac, integral_neg]

private lemma setIntegral_dickman_one_lt_abs_eq_zero :
    ∫ y in {y : ℝ | (1 : ℝ) < |y|}, y ∂dickmanLevyMeasure = 0 := by
  have hm : Measurable fun y : ℝ ↦
      ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) y) :=
    (measurable_id.inv.indicator measurableSet_Ioo).ennreal_ofReal
  have hs : MeasurableSet {y : ℝ | (1 : ℝ) < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [← integral_indicator hs, dickmanLevyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases h1 : (1 : ℝ) < |y| <;> by_cases h2 : y ∈ Set.Ioo (0 : ℝ) 1
  · exfalso; rw [abs_of_pos h2.1] at h1; linarith [h2.2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma identDistrib_idMovingAverageRealJoint_fdd {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (k : ℕ) (t : Fin k → ℝ) :
    IdentDistrib (fun ω i ↦ idMovingAverageRealJoint ν f (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ)
      (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  have hmX : Measurable fun ω (i : Fin k) ↦ idMovingAverageRealJoint ν f (t i) ω :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_idMovingAverageRealJoint hf_meas).comp measurable_prodMk_left
  exact IdentDistrib.of_ae_eq hmX.aemeasurable
    ((ae_all_iff.mpr fun i : Fin k ↦
      idMovingAverageRealJoint_ae_eq hf_meas hf1 hν1 (t i)).mono fun _ h ↦ funext h)

private lemma identDistrib_idMovingAverageRealJoint_zero {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    IdentDistrib (idMovingAverageRealJoint ν f t) (idMovingAverageRealJoint ν f 0)
      (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  simpa only [Function.comp_def, zero_add] using
    (identDistrib_idMovingAverageRealJoint hf_meas hf1 hν1
      (fun _ : Fin 1 ↦ (0 : ℝ)) t).comp (continuous_apply 0).measurable

private lemma var_idMovingAverageRealJoint_expAbs_pos {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν)
    (hν2_pos : 0 < ∫ y : ℝ, y ^ 2 ∂ν) :
    0 < cov[idMovingAverageRealJoint ν (fun x ↦ -Real.sign x * Real.exp (-|x|)) 0,
      idMovingAverageRealJoint ν (fun x ↦ -Real.sign x * Real.exp (-|x|)) 0;
      (levyControlMeasureReal ν).poissonLaw] := by
  let f : ℝ → ℝ := fun x ↦ -Real.sign x * Real.exp (-|x|)
  have hX_ae : idMovingAverageRealJoint ν f 0 =ᵐ[(levyControlMeasureReal ν).poissonLaw]
      idMovingAverageReal ν f 0 :=
    idMovingAverageRealJoint_ae_eq measurable_expAbsWeakDeriv integrable_expAbsWeakDeriv hν1 0
  have hcov_eq : cov[idMovingAverageRealJoint ν f 0, idMovingAverageRealJoint ν f 0;
      (levyControlMeasureReal ν).poissonLaw] =
      cov[idMovingAverageReal ν f 0, idMovingAverageReal ν f 0;
      (levyControlMeasureReal ν).poissonLaw] := by
    simp only [ProbabilityTheory.covariance]
    rw [integral_congr_ae hX_ae]
    exact integral_congr_ae (hX_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  rw [hcov_eq, covariance_idMovingAverageReal measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv memLp_two_expAbsWeakDeriv hν1 hν2 0]
  have hneg_sq : (fun x : ℝ ↦ f (-x) * f (0 - x)) = fun x : ℝ ↦ f x ^ 2 := funext fun x ↦ by
    have hodd : f (-x) = -f x := by dsimp only [f]; rw [Real.sign_neg, abs_neg]; ring
    rw [zero_sub, hodd]; ring
  rw [hneg_sq]
  exact mul_pos hν2_pos integral_sq_expAbsWeakDeriv_pos

private lemma identDistrib_idMovingAverageJoint_fdd {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF_meas : Measurable F) (hF1 : Integrable F volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω i ↦ idMovingAverageJoint d ν F (t i) ω)
      (fun θ i ↦ idMovingAverage d ν F (t i) θ)
      (levyControlMeasure d ν).poissonLaw (levyControlMeasure d ν).poissonLaw := by
  have hmX : Measurable fun ω (i : Fin k) ↦ idMovingAverageJoint d ν F (t i) ω :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_idMovingAverageJoint hF_meas).comp measurable_prodMk_left
  exact IdentDistrib.of_ae_eq hmX.aemeasurable
    ((ae_all_iff.mpr fun i : Fin k ↦
      idMovingAverageJoint_ae_eq hF_meas hF1 hν1 (t i)).mono fun _ h ↦ funext h)

private lemma identDistrib_idMovingAverageJoint_zero {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF_meas : Measurable F) (hF1 : Integrable F volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (idMovingAverageJoint d ν F t) (idMovingAverageJoint d ν F 0)
      (levyControlMeasure d ν).poissonLaw (levyControlMeasure d ν).poissonLaw := by
  simpa only [Function.comp_def, zero_add] using
    (identDistrib_idMovingAverageJoint hF_meas hF1 hν1
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d))) t).comp (continuous_apply 0).measurable

private lemma var_idMovingAverageJoint_expAbs_prod_pos {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    (hd : 1 ≤ d) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν)
    (hν2_pos : 0 < ∫ y : ℝ, y ^ 2 ∂ν) :
    0 < cov[idMovingAverageJoint d ν
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, -Real.sign (x j) * Real.exp (-|x j|)) 0,
      idMovingAverageJoint d ν
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, -Real.sign (x j) * Real.exp (-|x j|)) 0;
      (levyControlMeasure d ν).poissonLaw] := by
  let f : Fin d → ℝ → ℝ := fun _ x ↦ -Real.sign x * Real.exp (-|x|)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, f j (x j)
  have hf_meas : ∀ j : Fin d, Measurable (f j) := fun _ ↦ measurable_expAbsWeakDeriv
  have hfg : ∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (realLineExpAbs) : ℝ → ℝ) :=
    fun _ ↦ gradient_realLineExpAbs_ae.symm
  have hF_meas : Measurable F := Finset.measurable_prod Finset.univ fun j _ ↦
    (hf_meas j).comp (EuclideanSpace.proj j).continuous.measurable
  have hF1 : Integrable F volume :=
    (isAntipersistentKernel_iff.mp (isAntipersistentKernel_prod_of_ae_eq_gradient hd hfg)).1
  have hF2 : MemLp F 2 volume :=
    memLp_two_prod_euclideanSpace hf_meas (fun _ ↦ memLp_two_expAbsWeakDeriv)
  have hX_ae : idMovingAverageJoint d ν F 0 =ᵐ[(levyControlMeasure d ν).poissonLaw]
      idMovingAverage d ν F 0 :=
    idMovingAverageJoint_ae_eq hF_meas hF1 hν1 0
  have hcov_eq : cov[idMovingAverageJoint d ν F 0, idMovingAverageJoint d ν F 0;
      (levyControlMeasure d ν).poissonLaw] =
      cov[idMovingAverage d ν F 0, idMovingAverage d ν F 0;
      (levyControlMeasure d ν).poissonLaw] := by
    simp only [ProbabilityTheory.covariance]
    rw [integral_congr_ae hX_ae]
    exact integral_congr_ae (hX_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  rw [hcov_eq, covariance_idMovingAverage hF_meas hF1 hF2 hν1 hν2 0]
  have hneg_sq : (fun x : EuclideanSpace ℝ (Fin d) ↦ F (-x) * F (0 - x)) =
      fun x ↦ ∏ j : Fin d, f j (x j) ^ 2 := funext fun x ↦ by
    have hprod : F (-x) = (-1 : ℝ) ^ d * F x := by
      simp only [F, PiLp.neg_apply, f, Real.sign_neg, abs_neg, neg_neg,
        show ∀ u : ℝ, Real.sign u * Real.exp (-|u|) = -(-Real.sign u * Real.exp (-|u|)) by
          intro u; ring,
        Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hneg1 : ((-1 : ℝ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [zero_sub, hprod]
    simp only [F, Finset.prod_pow]
    linear_combination (F x ^ 2) * hneg1
  rw [hneg_sq, integral_prod_euclideanSpace (fun j x ↦ f j x ^ 2)]
  exact mul_pos hν2_pos (Finset.prod_pos fun _ _ ↦ integral_sq_expAbsWeakDeriv_pos)

end Helpers

/-! ### 1. Standing-hypothesis non-vacuity witnesses (`thm:LTMA` and `thm:LTMAd`) -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity for Theorem 1 (`thm:LTMA`)**: the Dickman subordinator
`dickmanLevyMeasure` and `TauCeti.W1p.realLineExpAbs` jointly inhabit all standing assumptions of
Theorem 1 (`IsLevyMeasureReal`, `∫ |y| ν(dy) < ∞`, centeredness `∫_{|y|>1} y ν(dy) = 0`,
Rajput–Rosiński `(i)`–`(iii)`, antipersistence, hyperuniformity, strictly positive variance
`0 < cov[X(0), X(0)]`, and weak convergence of `S_{T,l}` to `cornerLimitFieldReal`). -/
theorem nonvacuity_thm_LTMA :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
      (f : ℝ → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      rajputRosinskiCondIReal ν f ∧ rajputRosinskiCondIIReal ν f ∧ rajputRosinskiCondIIIReal ν f ∧
      Measurable f ∧ f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ) ∧
      Measurable (Function.uncurry X) ∧
      (∀ t : ℝ, IdentDistrib (X t) (X 0) P P) ∧
      (∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw) ∧
      (∀ t : ℝ, ∫ ω, X t ω ∂P = 0) ∧
      0 < cov[X 0, X 0; P] ∧
      (∀ (m : ℕ) (l : Fin m → ℝ),
        TendstoInDistribution (fun (T : ℝ) (ω : Ω) (i : Fin m) ↦ samplePathIntegralReal X T (l i) ω)
          atTop (fun θ i ↦ cornerLimitFieldReal ν g (l i) θ)
          (fun _ ↦ P) (twoEndpointLimitMeasure ν)) := by
  let ν := dickmanLevyMeasure
  let g := realLineExpAbs
  let f : ℝ → ℝ := fun x ↦ -Real.sign x * Real.exp (-|x|)
  let P := (levyControlMeasureReal ν).poissonLaw
  let X := idMovingAverageRealJoint ν f
  have hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ) := gradient_realLineExpAbs_ae.symm
  have hrr := integrable_abs_implies_rajputRosinskiReal measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv integrable_abs_dickmanLevyMeasure
  have hX_ae (t : ℝ) : X t =ᵐ[P] idMovingAverageReal ν f t :=
    idMovingAverageRealJoint_ae_eq measurable_expAbsWeakDeriv integrable_expAbsWeakDeriv
      integrable_abs_dickmanLevyMeasure t
  have hfdd := identDistrib_idMovingAverageRealJoint_fdd measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv integrable_abs_dickmanLevyMeasure
  exact ⟨ν, inferInstance, g, f, Measure (ℝ × ℝ), inferInstance, P, inferInstance, X,
    isLevyMeasureReal_dickmanLevyMeasure, integrable_abs_dickmanLevyMeasure,
    setIntegral_dickman_one_lt_abs_eq_zero,
    hrr.1, hrr.2.1, hrr.2.2.1, measurable_expAbsWeakDeriv, hfg,
    measurable_idMovingAverageRealJoint measurable_expAbsWeakDeriv,
    identDistrib_idMovingAverageRealJoint_zero measurable_expAbsWeakDeriv
      integrable_expAbsWeakDeriv integrable_abs_dickmanLevyMeasure,
    hfdd,
    fun t ↦ (integral_congr_ae (hX_ae t)).trans
      (integral_idMovingAverageReal_eq_zero_of_ae_eq_gradient measurable_expAbsWeakDeriv hfg
        integrable_abs_dickmanLevyMeasure t),
    var_idMovingAverageRealJoint_expAbs_pos integrable_abs_dickmanLevyMeasure
      integrable_sq_dickmanLevyMeasure
      (integral_sq_dickmanLevyMeasure_eq_half ▸ (by norm_num : (0 : ℝ) < 1 / 2)),
    fun m l ↦ tendstoInDistribution_samplePathIntegralReal integrable_abs_dickmanLevyMeasure g
      measurable_expAbsWeakDeriv hfg
      (measurable_idMovingAverageRealJoint measurable_expAbsWeakDeriv) hfdd l⟩

/-- **Standing-hypothesis non-vacuity for Theorem 2 (`thm:LTMAd`)** for every `d ≥ 1`: the
Dickman subordinator `dickmanLevyMeasure` and `∏ j, (gradient realLineExpAbs)(x_j)` jointly inhabit
all hypotheses of Theorem 2 (`∫_{|y|>1} y ν(dy) = 0`, `IsAntipersistentKernel`,
`IsHyperuniformCovariance`, centeredness, finite nonzero variance, and weak convergence of
`S_{T,l}` to `cornerLimitField`). -/
theorem nonvacuity_thm_LTMAd {d : ℕ} (hd : 1 ≤ d) :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν)
      (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (f : Fin d → ℝ → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      rajputRosinskiCondI d ν (fun x ↦ ∏ j, f j (x j)) ∧
      rajputRosinskiCondII d ν (fun x ↦ ∏ j, f j (x j)) ∧
      rajputRosinskiCondIII d ν (fun x ↦ ∏ j, f j (x j)) ∧
      IsAntipersistentKernel (fun x ↦ ∏ j, f j (x j)) ∧
      IsHyperuniformCovariance (fun t ↦
        cov[idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) 0,
          idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) t; (levyControlMeasure d ν).poissonLaw]) ∧
      (∀ j : Fin d, Measurable (f j)) ∧
      (∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ)) ∧
      Measurable (Function.uncurry X) ∧
      (∀ t : EuclideanSpace ℝ (Fin d), IdentDistrib (X t) (X 0) P P) ∧
      (∀ (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin d)), IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) (t i) θ)
        P (levyControlMeasure d ν).poissonLaw) ∧
      (∀ t : EuclideanSpace ℝ (Fin d), ∫ ω, X t ω ∂P = 0) ∧
      0 < cov[X 0, X 0; P] ∧
      (∀ (m : ℕ) (l : Fin m → EuclideanSpace ℝ (Fin d)),
        TendstoInDistribution (fun (T : ℝ) (ω : Ω) (i : Fin m) ↦ sampleBoxIntegral X T (l i) ω)
          atTop (fun θ i ↦ cornerLimitField d ν g (l i) θ)
          (fun _ ↦ P) (cornerLimitMeasure d ν)) := by
  let ν := dickmanLevyMeasure
  let g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1 := fun _ ↦ realLineExpAbs
  let f : Fin d → ℝ → ℝ := fun _ x ↦ -Real.sign x * Real.exp (-|x|)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, f j (x j)
  let P := (levyControlMeasure d ν).poissonLaw
  let X := idMovingAverageJoint d ν F
  have hf_meas : ∀ j : Fin d, Measurable (f j) := fun _ ↦ measurable_expAbsWeakDeriv
  have hfg : ∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ) := fun _ ↦
    gradient_realLineExpAbs_ae.symm
  have hF_meas : Measurable F := Finset.measurable_prod Finset.univ fun j _ ↦
    (hf_meas j).comp (EuclideanSpace.proj j).continuous.measurable
  have hant := isAntipersistentKernel_prod_of_ae_eq_gradient hd hfg
  have hF1 : Integrable F volume := (isAntipersistentKernel_iff.mp hant).1
  have hF2 : MemLp F 2 volume :=
    memLp_two_prod_euclideanSpace hf_meas (fun _ ↦ memLp_two_expAbsWeakDeriv)
  have hrr := integrable_abs_implies_rajputRosinski hF_meas hF1 integrable_abs_dickmanLevyMeasure
  have hX_ae (t : EuclideanSpace ℝ (Fin d)) : X t =ᵐ[P] idMovingAverage d ν F t :=
    idMovingAverageJoint_ae_eq hF_meas hF1 integrable_abs_dickmanLevyMeasure t
  have hfdd := identDistrib_idMovingAverageJoint_fdd hF_meas hF1 integrable_abs_dickmanLevyMeasure
  exact ⟨ν, inferInstance, g, f, Measure (EuclideanSpace ℝ (Fin d) × ℝ), inferInstance, P,
    inferInstance, X, isLevyMeasureReal_dickmanLevyMeasure, integrable_abs_dickmanLevyMeasure,
    setIntegral_dickman_one_lt_abs_eq_zero,
    hrr.1, hrr.2.1, hrr.2.2.1, hant,
    isHyperuniformCovariance_covariance_idMovingAverage hF_meas hant hF2
      integrable_abs_dickmanLevyMeasure integrable_sq_dickmanLevyMeasure,
    hf_meas, hfg, measurable_idMovingAverageJoint hF_meas,
    identDistrib_idMovingAverageJoint_zero hF_meas hF1 integrable_abs_dickmanLevyMeasure,
    hfdd,
    fun t ↦ (integral_congr_ae (hX_ae t)).trans
      (integral_idMovingAverage_prod_eq_zero_of_ae_eq_gradient hd hf_meas hfg
        integrable_abs_dickmanLevyMeasure t),
    var_idMovingAverageJoint_expAbs_prod_pos hd integrable_abs_dickmanLevyMeasure
      integrable_sq_dickmanLevyMeasure
      (integral_sq_dickmanLevyMeasure_eq_half ▸ (by norm_num : (0 : ℝ) < 1 / 2)),
    fun m l ↦ tendstoInDistribution_sampleBoxIntegral hd integrable_abs_dickmanLevyMeasure g
      hf_meas hfg (measurable_idMovingAverageJoint hF_meas) hfdd l⟩

end NonVacuity

/-! ### 2. Standard-Lean-axioms disproofs of literal `thm:LTMA`, `Example (4)`, and `thm:LTMAd` -/

section Disproofs

private lemma norm_charFun_cornerLimitFieldReal_zero_dirac_one :
    ‖charFun ((twoEndpointLimitMeasure (Measure.dirac (1 : ℝ))).map
        (fun θ ↦ cornerLimitFieldReal (Measure.dirac (1 : ℝ)) realLineExpAbs 0 θ)) 1‖ =
      Real.exp (-(2 * ∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|))))) := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let P := (levyControlMeasureReal ν).poissonLaw
  let G := wholeLineEval realLineExpAbs
  have hm : Measurable (idMovingAverageReal ν G 0) := by
    simp_rw [funext fun θ ↦ idMovingAverageReal_apply ν G 0 θ]
    exact (measurable_poissonIntegral _ _).add measurable_const
  have hm_c : Measurable (cornerLimitFieldReal ν realLineExpAbs 0) := by
    simp_rw [funext fun θ ↦ cornerLimitFieldReal_apply ν realLineExpAbs 0 θ]
    exact (hm.comp measurable_fst).sub (hm.comp measurable_snd)
  rw [charFun_apply_real, integral_map hm_c.aemeasurable (by fun_prop), twoEndpointLimitMeasure_def]
  simp_rw [cornerLimitFieldReal_apply, show ∀ θ₁ θ₂,
      ((1 : ℝ) : ℂ) * ((idMovingAverageReal ν (wholeLineEval realLineExpAbs) 0 θ₁ -
        idMovingAverageReal ν (wholeLineEval realLineExpAbs) 0 θ₂ : ℝ) : ℂ) * Complex.I =
      ((1 : ℝ) : ℂ) * ((1 * idMovingAverageReal ν (wholeLineEval realLineExpAbs) 0 θ₁ : ℝ) : ℂ) *
        Complex.I +
        ((1 : ℝ) : ℂ) *
          (((-1 : ℝ) * idMovingAverageReal ν (wholeLineEval realLineExpAbs) 0 θ₂ : ℝ) : ℂ) *
          Complex.I from fun θ₁ θ₂ ↦ by push_cast; ring, Complex.exp_add]
  rw [integral_prod_mul (μ := P) (ν := P)
      (fun θ₁ ↦ Complex.exp (((1 : ℝ) : ℂ) *
        ((1 * idMovingAverageReal ν (wholeLineEval realLineExpAbs) 0 θ₁ : ℝ) : ℂ) * Complex.I))
      (fun θ₂ ↦ Complex.exp (((1 : ℝ) : ℂ) *
        (((-1 : ℝ) * idMovingAverageReal ν (wholeLineEval realLineExpAbs) 0 θ₂ : ℝ) : ℂ) *
        Complex.I)),
    norm_mul]
  have hm1 : Measurable fun θ ↦
      (1 : ℝ) * idMovingAverageReal (Measure.dirac (1 : ℝ)) (wholeLineEval realLineExpAbs) 0 θ :=
    measurable_const.mul (by dsimp only [ν, G] at hm; exact hm)
  have hm2 : Measurable fun θ ↦
      (-1 : ℝ) * idMovingAverageReal (Measure.dirac (1 : ℝ)) (wholeLineEval realLineExpAbs) 0 θ :=
    measurable_const.mul (by dsimp only [ν, G] at hm; exact hm)
  have h1 := charFun_idMovingAverageReal_expAbs_dirac_one_norm 1 (by simp)
  have h2 := charFun_idMovingAverageReal_expAbs_dirac_one_norm (-1) (by simp)
  rw [charFun_apply_real] at h1 h2
  rw [integral_map hm1.aemeasurable (by fun_prop)] at h1
  rw [integral_map hm2.aemeasurable (by fun_prop)] at h2
  dsimp only [ν]
  rw [h1, h2, ← Real.exp_add]; congr 1; ring

/-- **Disproof of literal Theorem 1 (`\label{thm:LTMA}`, `main.tex` L218–222)**: under all
standing and local hypotheses of Theorem 1 (`ν = Measure.dirac 1`, `g = realLineExpAbs`,
`X = idMovingAverageRealJoint ν g'`), `Λ` and `X` are centered with `0 < cov[X 0, X 0]`, yet
`S_{T, 0}` does NOT converge in distribution to `-idMovingAverageReal ν (wholeLineEval g) 0`,
because the true two-endpoint limit has characteristic function modulus `exp (-2 I) < exp (-I)`
at `z = 1`. -/
theorem disproof_literal_thm_LTMA :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
      (f : ℝ → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      rajputRosinskiCondIReal ν f ∧ rajputRosinskiCondIIReal ν f ∧ rajputRosinskiCondIIIReal ν f ∧
      Measurable f ∧ f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ) ∧
      Measurable (Function.uncurry X) ∧
      (∀ t : ℝ, IdentDistrib (X t) (X 0) P P) ∧
      (∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw) ∧
      (∀ t : ℝ, ∫ ω, X t ω ∂P = 0) ∧
      0 < cov[X 0, X 0; P] ∧
      ¬ TendstoInDistribution (fun (T : ℝ) (ω : Ω) (_ : Fin 1) ↦ samplePathIntegralReal X T 0 ω)
        atTop (fun (θ : Measure (ℝ × ℝ)) (_ : Fin 1) ↦
          -idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) 0 θ)
        (fun _ ↦ P) (levyControlMeasureReal ν).poissonLaw := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let g := realLineExpAbs
  let f : ℝ → ℝ := fun x ↦ -Real.sign x * Real.exp (-|x|)
  let P := (levyControlMeasureReal ν).poissonLaw
  let X := idMovingAverageRealJoint ν f
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν := integrable_dirac eNorm_lt_top
  have hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν := integrable_dirac eNorm_lt_top
  have hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ) := gradient_realLineExpAbs_ae.symm
  have hrr := integrable_abs_implies_rajputRosinskiReal measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv hν1
  have hX_ae (t : ℝ) : X t =ᵐ[P] idMovingAverageReal ν f t :=
    idMovingAverageRealJoint_ae_eq measurable_expAbsWeakDeriv integrable_expAbsWeakDeriv hν1 t
  have hfdd := identDistrib_idMovingAverageRealJoint_fdd measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv hν1
  refine ⟨ν, inferInstance, g, f, Measure (ℝ × ℝ), inferInstance, P, inferInstance, X,
    isLevyMeasureReal_of_integrable_abs hν1, hν1, by rw [setIntegral_dirac]; simp,
    hrr.1, hrr.2.1, hrr.2.2.1, measurable_expAbsWeakDeriv, hfg,
    measurable_idMovingAverageRealJoint measurable_expAbsWeakDeriv,
    identDistrib_idMovingAverageRealJoint_zero measurable_expAbsWeakDeriv
      integrable_expAbsWeakDeriv hν1,
    hfdd,
    fun t ↦ (integral_congr_ae (hX_ae t)).trans
      (integral_idMovingAverageReal_eq_zero_of_ae_eq_gradient measurable_expAbsWeakDeriv hfg hν1 t),
    var_idMovingAverageRealJoint_expAbs_pos hν1 hν2
      (by rw [integral_dirac]; norm_num : 0 < ∫ y : ℝ, y ^ 2 ∂ν), ?_⟩
  intro h_lit
  have h_true := tendstoInDistribution_samplePathIntegralReal_zero hν1 g
    measurable_expAbsWeakDeriv hfg (measurable_idMovingAverageRealJoint measurable_expAbsWeakDeriv)
    hfdd
  have h_lit_0 := h_lit.continuous_comp (continuous_apply (0 : Fin 1))
  have heq_cf := tendsto_nhds_unique (h_true.tendsto_charFun_filter 1)
    (h_lit_0.tendsto_charFun_filter (1 : ℝ))
  have h_norm_eq := congrArg norm heq_cf
  rw [norm_charFun_cornerLimitFieldReal_zero_dirac_one] at h_norm_eq
  have h_lit_norm := charFun_idMovingAverageReal_expAbs_dirac_one_norm (-1) (by simp)
  simp only [neg_one_mul] at h_lit_norm
  change Real.exp (-(2 * ∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|))))) =
    ‖charFun (P.map (fun θ ↦ -idMovingAverageReal ν (wholeLineEval g) 0 θ)) 1‖ at h_norm_eq
  rw [h_lit_norm, Real.exp_eq_exp] at h_norm_eq
  linarith [integral_one_sub_cos_expNegAbs_real_pos]

/-- **Disproof of literal Example (4) reflection identity for the shot-noise integral**
(`main.tex` line 283): for the centered Dickman subordinator `dickmanLevyMeasure` and
`g = realLineExpAbs`, `-∫ p.2 * g(-p.1) ∂η` has mean `-2` while `∫ p.2 * g(p.1) ∂η` has mean
`+2`, so they are not identically distributed. -/
theorem disproof_literal_example4_reflection_shotNoise :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      ¬ IdentDistrib
        (fun θ : Measure (ℝ × ℝ) ↦ -∫ p : ℝ × ℝ, p.2 * TauCeti.W1p.wholeLineEval g (-p.1) ∂θ)
        (fun θ : Measure (ℝ × ℝ) ↦ ∫ p : ℝ × ℝ, p.2 * TauCeti.W1p.wholeLineEval g p.1 ∂θ)
        (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  let ν := dickmanLevyMeasure
  let g := realLineExpAbs
  let ℓ := levyControlMeasureReal ν
  refine ⟨ν, inferInstance, g, isLevyMeasureReal_dickmanLevyMeasure,
    integrable_abs_dickmanLevyMeasure, setIntegral_dickman_one_lt_abs_eq_zero, fun hid ↦ ?_⟩
  have hm_pos : Measurable (fun p : ℝ × ℝ ↦ p.2 * wholeLineEval g p.1) :=
    measurable_snd.mul ((continuous_wholeLineEval g).measurable.comp measurable_fst)
  have hm_neg : Measurable (fun p : ℝ × ℝ ↦ p.2 * wholeLineEval g (-p.1)) :=
    measurable_snd.mul ((continuous_wholeLineEval g).measurable.comp measurable_fst.neg)
  have hint_pos : Integrable (fun p : ℝ × ℝ ↦ p.2 * wholeLineEval g p.1) ℓ := by
    rw [show ℓ = volume.prod ν from levyControlMeasureReal_def ν]
    exact ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id ν)
      |>.integrable_comp_of_integrable
      (shiftKernel_integrable_gen (integrable_wholeLineEval g)
        integrable_abs_dickmanLevyMeasure 0)).congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_neg : Integrable (fun p : ℝ × ℝ ↦ p.2 * wholeLineEval g (-p.1)) ℓ := by
    rw [show ℓ = volume.prod ν from levyControlMeasureReal_def ν]
    simpa [zero_sub] using shiftKernel_integrable_gen (integrable_wholeLineEval g)
      integrable_abs_dickmanLevyMeasure (0 : ℝ)
  have hc_pos := integrable_and_integral_poissonLaw ℓ hm_pos hint_pos
  have hc_neg := integrable_and_integral_poissonLaw ℓ hm_neg hint_neg
  have heq_mean := hid.integral_eq
  rw [integral_neg, hc_neg.2, hc_pos.2, show ℓ = volume.prod ν from levyControlMeasureReal_def ν]
    at heq_mean
  simp_rw [mul_comm _ (wholeLineEval g _)] at heq_mean
  rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ wholeLineEval g (-x)) (fun y : ℝ ↦ y),
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ wholeLineEval g x) (fun y : ℝ ↦ y),
    integral_neg_eq_self (fun x : ℝ ↦ wholeLineEval g x), integral_realLineExpAbs_eq] at heq_mean
  have hν_mean : ∫ y : ℝ, y ∂ν = 1 := by
    have hm_d : Measurable fun y : ℝ ↦
        ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) y) :=
      (measurable_id.inv.indicator measurableSet_Ioo).ennreal_ofReal
    rw [show ν = dickmanLevyMeasure from rfl, dickmanLevyMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hm_d
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (fun y : ℝ ↦ (ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator
        (fun t ↦ t⁻¹) y)).toReal • y) = (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
      · simp [hy, ENNReal.toReal_ofReal (inv_nonneg.mpr hy.1.le), inv_mul_cancel₀ hy.1.ne']
      · simp [hy]
    rw [h_eq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  rw [hν_mean] at heq_mean
  linarith

/-- **Disproof of literal Example (4) reflection identity for `idMovingAverageReal`**
(`main.tex` line 283): for the centered unit-jump Lévy measure `ν = Measure.dirac 1`
(`∫_{|y|>1} y ν(dy) = 0`) and `g = realLineExpAbs`, `-idMovingAverageReal ν (fun s ↦ g(-s)) 0`
and `idMovingAverageReal ν g 0` have conjugate characteristic functions with opposite nonzero
imaginary parts at `z = 1`, so they do not have the same distribution. -/
theorem disproof_literal_example4_reflection_idMovingAverage :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      ¬ IdentDistrib
        (fun θ : Measure (ℝ × ℝ) ↦
          -idMovingAverageReal ν (fun s ↦ TauCeti.W1p.wholeLineEval g (-s)) 0 θ)
        (fun θ : Measure (ℝ × ℝ) ↦
          idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) 0 θ)
        (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let g := realLineExpAbs
  let P := (levyControlMeasureReal ν).poissonLaw
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν := integrable_dirac eNorm_lt_top
  refine ⟨ν, inferInstance, g, isLevyMeasureReal_of_integrable_abs hν1, hν1,
    by rw [setIntegral_dirac]; simp, fun hid ↦ ?_⟩
  have h_even : (fun s : ℝ ↦ wholeLineEval g (-s)) = wholeLineEval g := funext fun s ↦ by
    simp [g, wholeLineEval_realLineExpAbs]
  have h_cf := congrArg (fun μ : Measure ℝ ↦ (charFun μ 1).im) hid.map_eq
  rw [h_even] at h_cf
  have h_pos := charFun_idMovingAverageReal_expAbs_dirac_one 1 (by simp)
  have h_neg := charFun_idMovingAverageReal_expAbs_dirac_one (-1) (by simp)
  simp only [one_mul, neg_one_mul] at h_pos h_neg
  change (charFun (P.map fun θ ↦ -idMovingAverageReal ν (wholeLineEval g) 0 θ) 1).im =
    (charFun (P.map fun θ ↦ idMovingAverageReal ν (wholeLineEval g) 0 θ) 1).im at h_cf
  rw [h_neg, h_pos] at h_cf
  let a : ℝ := -(∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|))))
  let β : ℝ := 2 - ∫ s : ℝ, Real.sin (Real.exp (-|s|))
  have hβ1 : 0 < β := sub_pos.mpr integral_sin_expNegAbs_real_bounds.2
  have hβ2 : β < Real.pi := by linarith [integral_sin_expNegAbs_real_bounds.1, Real.two_le_pi]
  have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ1 hβ2
  have him_neg : (Complex.exp ((a : ℂ) + (β : ℂ) * Complex.I)).im = Real.exp a * Real.sin β := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have him_pos : (Complex.exp ((a : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)).im =
      -(Real.exp a * Real.sin β) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_mul, add_zero, mul_neg]
  have h_eq1 : (((-(∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|)))) : ℝ) : ℂ) +
      ((-(-2 + ∫ s : ℝ, Real.sin (Real.exp (-|s|))) : ℝ) : ℂ) * Complex.I) =
      (a : ℂ) + (β : ℂ) * Complex.I := by
    dsimp only [a, β]; push_cast; ring
  have h_eq2 : (((-(∫ s : ℝ, (1 - Real.cos (Real.exp (-|s|)))) : ℝ) : ℂ) +
      ((-2 + ∫ s : ℝ, Real.sin (Real.exp (-|s|)) : ℝ) : ℂ) * Complex.I) =
      (a : ℂ) + ((-β : ℝ) : ℂ) * Complex.I := by
    dsimp only [a, β]; push_cast; ring
  rw [h_eq1, h_eq2, him_neg, him_pos] at h_cf
  nlinarith [Real.exp_pos a]

/-- **Disproof of literal Example (4) one-term convergence (`main.tex` line 281)**: at
`m = 1, l_1 = 0`, under all standing hypotheses (including centeredness `∫_{|y|>1} y ν(dy) = 0`),
`S_{T, 0}` does NOT converge in distribution to `∫ y g(s) η(ds, dy)` nor to
`idMovingAverageReal ν (wholeLineEval g) 0` (take `ν = Measure.dirac 1`, `g = realLineExpAbs`). -/
theorem disproof_literal_example4_convergence :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
      (f : ℝ → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      rajputRosinskiCondIReal ν f ∧ rajputRosinskiCondIIReal ν f ∧ rajputRosinskiCondIIIReal ν f ∧
      Measurable f ∧ f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ) ∧
      Measurable (Function.uncurry X) ∧
      (∀ t : ℝ, IdentDistrib (X t) (X 0) P P) ∧
      (∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw) ∧
      (∀ t : ℝ, ∫ ω, X t ω ∂P = 0) ∧
      ¬ TendstoInDistribution (fun (T : ℝ) (ω : Ω) ↦ samplePathIntegralReal X T 0 ω) atTop
        (fun θ : Measure (ℝ × ℝ) ↦ ∫ p : ℝ × ℝ, p.2 * TauCeti.W1p.wholeLineEval g p.1 ∂θ)
        (fun _ ↦ P) (levyControlMeasureReal ν).poissonLaw ∧
      ¬ TendstoInDistribution (fun (T : ℝ) (ω : Ω) ↦ samplePathIntegralReal X T 0 ω) atTop
        (fun θ : Measure (ℝ × ℝ) ↦ idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) 0 θ)
        (fun _ ↦ P) (levyControlMeasureReal ν).poissonLaw := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let g := realLineExpAbs
  let f : ℝ → ℝ := fun x ↦ -Real.sign x * Real.exp (-|x|)
  let P := (levyControlMeasureReal ν).poissonLaw
  let X := idMovingAverageRealJoint ν f
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν := integrable_dirac eNorm_lt_top
  have hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ) := gradient_realLineExpAbs_ae.symm
  have hrr := integrable_abs_implies_rajputRosinskiReal measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv hν1
  have hX_ae (t : ℝ) : X t =ᵐ[P] idMovingAverageReal ν f t :=
    idMovingAverageRealJoint_ae_eq measurable_expAbsWeakDeriv integrable_expAbsWeakDeriv hν1 t
  have hfdd := identDistrib_idMovingAverageRealJoint_fdd measurable_expAbsWeakDeriv
    integrable_expAbsWeakDeriv hν1
  have h_true := tendstoInDistribution_samplePathIntegralReal_zero hν1 g
    measurable_expAbsWeakDeriv hfg (measurable_idMovingAverageRealJoint measurable_expAbsWeakDeriv)
    hfdd
  refine ⟨ν, inferInstance, g, f, Measure (ℝ × ℝ), inferInstance, P, inferInstance, X,
    isLevyMeasureReal_of_integrable_abs hν1, hν1, by rw [setIntegral_dirac]; simp,
    hrr.1, hrr.2.1, hrr.2.2.1, measurable_expAbsWeakDeriv, hfg,
    measurable_idMovingAverageRealJoint measurable_expAbsWeakDeriv,
    identDistrib_idMovingAverageRealJoint_zero measurable_expAbsWeakDeriv
      integrable_expAbsWeakDeriv hν1,
    hfdd,
    fun t ↦ (integral_congr_ae (hX_ae t)).trans
      (integral_idMovingAverageReal_eq_zero_of_ae_eq_gradient measurable_expAbsWeakDeriv hfg hν1 t),
    ?_, ?_⟩
  · intro h_sn
    have heq_cf := tendsto_nhds_unique (h_true.tendsto_charFun_filter 1)
      (h_sn.tendsto_charFun_filter (1 : ℝ))
    have h_ae : (fun θ : Measure (ℝ × ℝ) ↦ ∫ p : ℝ × ℝ, p.2 * wholeLineEval g p.1 ∂θ) =ᵐ[P]
        fun θ ↦ idMovingAverageReal ν (wholeLineEval g) 0 θ +
          shotNoiseDriftReal ν (wholeLineEval g) := by
      filter_upwards [idMovingAverageReal_ae_eq_shotNoise
        (continuous_wholeLineEval g).measurable (integrable_wholeLineEval g) hν1 0] with θ hθ
      have h_even : (fun p : ℝ × ℝ ↦ p.2 * wholeLineEval g (0 - p.1)) =
          fun p ↦ p.2 * wholeLineEval g p.1 := funext fun p ↦ by
        simp [g, wholeLineEval_realLineExpAbs]
      rw [hθ, h_even]; ring
    have h_cf_sn : ‖charFun (P.map fun θ : Measure (ℝ × ℝ) ↦
        ∫ p : ℝ × ℝ, p.2 * wholeLineEval g p.1 ∂θ) 1‖ =
        ‖charFun (P.map (idMovingAverageReal ν (wholeLineEval g) 0)) 1‖ := by
      have hm1 : Measurable (idMovingAverageReal ν (wholeLineEval g) 0) := by
        simp_rw [funext fun θ ↦ idMovingAverageReal_apply ν (wholeLineEval g) 0 θ]
        exact (measurable_poissonIntegral _ _).add measurable_const
      have hm1c : Measurable fun θ : Measure (ℝ × ℝ) ↦
          idMovingAverageReal ν (wholeLineEval g) 0 θ +
            shotNoiseDriftReal ν (wholeLineEval g) :=
        hm1.add measurable_const
      rw [charFun_apply_real, charFun_apply_real, Measure.map_congr h_ae,
        integral_map hm1c.aemeasurable (by fun_prop),
        integral_map hm1.aemeasurable (by fun_prop)]
      have hfac : (fun θ ↦ Complex.exp (((1 : ℝ) : ℂ) *
          ((idMovingAverageReal ν (wholeLineEval g) 0 θ +
            shotNoiseDriftReal ν (wholeLineEval g) : ℝ) : ℂ) * Complex.I)) =
          fun θ ↦ Complex.exp (Complex.I * (shotNoiseDriftReal ν (wholeLineEval g) : ℂ)) *
            Complex.exp (((1 : ℝ) : ℂ) * ((idMovingAverageReal ν (wholeLineEval g) 0 θ : ℝ) : ℂ) *
              Complex.I) :=
        funext fun θ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfac, integral_const_mul, norm_mul,
        show Complex.I * (shotNoiseDriftReal ν (wholeLineEval g) : ℂ) =
          (shotNoiseDriftReal ν (wholeLineEval g) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have h_norm_eq := congrArg norm heq_cf
    rw [norm_charFun_cornerLimitFieldReal_zero_dirac_one, h_cf_sn] at h_norm_eq
    have h1 := charFun_idMovingAverageReal_expAbs_dirac_one_norm 1 (by simp)
    simp only [one_mul] at h1
    rw [h1, Real.exp_eq_exp] at h_norm_eq
    linarith [integral_one_sub_cos_expNegAbs_real_pos]
  · intro h_ima
    have heq_cf := tendsto_nhds_unique (h_true.tendsto_charFun_filter 1)
      (h_ima.tendsto_charFun_filter (1 : ℝ))
    have h_norm_eq := congrArg norm heq_cf
    rw [norm_charFun_cornerLimitFieldReal_zero_dirac_one] at h_norm_eq
    have h1 := charFun_idMovingAverageReal_expAbs_dirac_one_norm 1 (by simp)
    simp only [one_mul] at h1
    rw [h1, Real.exp_eq_exp] at h_norm_eq
    linarith [integral_one_sub_cos_expNegAbs_real_pos]

/-- **Disproof of literal Theorem 2 (`\label{thm:LTMAd}`, `main.tex` L291–297)** for every `d ≥ 1`:
under all standing and local hypotheses of Theorem 2 (`ν = Measure.dirac 1`, `g_j = realLineExpAbs`,
`X = idMovingAverageJoint d ν F`), `Λ` and `X` are centered, `F` is antipersistent and
hyperuniform, with `0 < cov[X 0, X 0]`, yet the sample box integral `S_{T, 0}` does NOT converge in
distribution to `(-1)^d * idMovingAverage d ν (fun x ↦ ∏ j, wholeLineEval (g j) (x j)) 0`,
because the true `2^d`-corner limit has characteristic function modulus
`exp (-2^d * I_d) < exp (-I_d)` at `z = 1`. -/
theorem disproof_literal_thm_LTMAd {d : ℕ} (hd : 1 ≤ d) :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν)
      (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (f : Fin d → ℝ → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      rajputRosinskiCondI d ν (fun x ↦ ∏ j, f j (x j)) ∧
      rajputRosinskiCondII d ν (fun x ↦ ∏ j, f j (x j)) ∧
      rajputRosinskiCondIII d ν (fun x ↦ ∏ j, f j (x j)) ∧
      IsAntipersistentKernel (fun x ↦ ∏ j, f j (x j)) ∧
      IsHyperuniformCovariance (fun t ↦ cov[idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) 0,
        idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) t; (levyControlMeasure d ν).poissonLaw]) ∧
      (∀ j : Fin d, Measurable (f j)) ∧
      (∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ)) ∧
      Measurable (Function.uncurry X) ∧
      (∀ t : EuclideanSpace ℝ (Fin d), IdentDistrib (X t) (X 0) P P) ∧
      (∀ (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin d)), IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) (t i) θ)
        P (levyControlMeasure d ν).poissonLaw) ∧
      (∀ t : EuclideanSpace ℝ (Fin d), ∫ ω, X t ω ∂P = 0) ∧
      0 < cov[X 0, X 0; P] ∧
      ¬ TendstoInDistribution (fun (T : ℝ) (ω : Ω) (_ : Fin 1) ↦ sampleBoxIntegral X T 0 ω)
        atTop (fun (θ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (_ : Fin 1) ↦
          (-1 : ℝ) ^ d * idMovingAverage d ν
            (fun x ↦ ∏ j : Fin d, TauCeti.W1p.wholeLineEval (g j) (x j)) 0 θ)
        (fun _ ↦ P) (levyControlMeasure d ν).poissonLaw := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1 := fun _ ↦ realLineExpAbs
  let f : Fin d → ℝ → ℝ := fun _ x ↦ -Real.sign x * Real.exp (-|x|)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, f j (x j)
  let P := (levyControlMeasure d ν).poissonLaw
  let X := idMovingAverageJoint d ν F
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν := integrable_dirac eNorm_lt_top
  have hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν := integrable_dirac eNorm_lt_top
  have hf_meas : ∀ j : Fin d, Measurable (f j) := fun _ ↦ measurable_expAbsWeakDeriv
  have hfg : ∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ) := fun _ ↦
    gradient_realLineExpAbs_ae.symm
  have hF_meas : Measurable F := Finset.measurable_prod Finset.univ fun j _ ↦
    (hf_meas j).comp (EuclideanSpace.proj j).continuous.measurable
  have hant := isAntipersistentKernel_prod_of_ae_eq_gradient hd hfg
  have hF1 : Integrable F volume := (isAntipersistentKernel_iff.mp hant).1
  have hF2 : MemLp F 2 volume :=
    memLp_two_prod_euclideanSpace hf_meas (fun _ ↦ memLp_two_expAbsWeakDeriv)
  have hrr := integrable_abs_implies_rajputRosinski hF_meas hF1 hν1
  have hX_ae (t : EuclideanSpace ℝ (Fin d)) : X t =ᵐ[P] idMovingAverage d ν F t :=
    idMovingAverageJoint_ae_eq hF_meas hF1 hν1 t
  have hfdd := identDistrib_idMovingAverageJoint_fdd hF_meas hF1 hν1
  refine ⟨ν, inferInstance, g, f, Measure (EuclideanSpace ℝ (Fin d) × ℝ), inferInstance, P,
    inferInstance, X, isLevyMeasureReal_of_integrable_abs hν1, hν1,
    by rw [setIntegral_dirac]; simp,
    hrr.1, hrr.2.1, hrr.2.2.1,
    hant, isHyperuniformCovariance_covariance_idMovingAverage hF_meas hant hF2 hν1 hν2,
    hf_meas, hfg, measurable_idMovingAverageJoint hF_meas,
    identDistrib_idMovingAverageJoint_zero hF_meas hF1 hν1,
    hfdd,
    fun t ↦ (integral_congr_ae (hX_ae t)).trans
      (integral_idMovingAverage_prod_eq_zero_of_ae_eq_gradient hd hf_meas hfg hν1 t),
    var_idMovingAverageJoint_expAbs_prod_pos hd hν1 hν2
      (by rw [integral_dirac]; norm_num : 0 < ∫ y : ℝ, y ^ 2 ∂ν), ?_⟩
  intro h_lit
  have h_true := (tendstoInDistribution_sampleBoxIntegral hd hν1 g hf_meas hfg
    (measurable_idMovingAverageJoint hF_meas) hfdd (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d)))
    ).continuous_comp (continuous_apply (0 : Fin 1))
  have h_lit_0 := h_lit.continuous_comp (continuous_apply (0 : Fin 1))
  have heq_cf := tendsto_nhds_unique (h_true.tendsto_charFun_filter 1)
    (h_lit_0.tendsto_charFun_filter (1 : ℝ))
  have h_norm_eq := congrArg norm heq_cf
  simp only [Function.comp_def] at h_norm_eq
  let Id : ℝ := ∫ s : EuclideanSpace ℝ (Fin d), (1 - Real.cos (∏ j : Fin d, Real.exp (-|s j|)))
  have hId_pos : 0 < Id := integral_one_sub_cos_expNegAbs_prod_pos d
  have h_true_norm :
      ‖charFun ((cornerLimitMeasure d ν).map fun θ ↦ cornerLimitField d ν g 0 θ) 1‖ =
        Real.exp (-((2 ^ d : ℝ) * Id)) := by
    have h_cf := charFun_cornerLimitField hd hν1 g (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    have hm_c : Measurable fun θ ↦ cornerLimitField d ν g 0 θ := by
      simp_rw [funext fun θ ↦ cornerLimitField_apply d ν g 0 θ]
      exact Finset.measurable_sum _ fun I _ ↦ by
        simp_rw [funext fun θI ↦ idMovingAverage_apply d ν (cornerProductKernel g I) 0 θI]
        exact ((measurable_poissonIntegral _ _).add measurable_const).comp (measurable_pi_apply I)
    have hm_vec : Measurable fun θ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ cornerLimitField d ν g 0 θ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ hm_c)
    have h_lhs : charFun ((cornerLimitMeasure d ν).map
        (fun θ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ cornerLimitField d ν g 0 θ))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) =
        charFun ((cornerLimitMeasure d ν).map fun θ ↦ cornerLimitField d ν g 0 θ) 1 := by
      rw [charFun_apply, charFun_apply_real, integral_map hm_vec.aemeasurable (by fun_prop),
        integral_map hm_c.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      simp [PiLp.inner_apply]
    rw [h_lhs] at h_cf
    rw [h_cf, Complex.norm_exp, Complex.re_sum]
    have h_term (I : Finset (Fin d)) :
        (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (Complex.exp (Complex.I * (p.2 : ℂ) *
          ((∑ _ : Fin 1, (1 : ℝ) * cornerProductKernel g I (0 - p.1)) : ℂ)) - 1)
          ∂(levyControlMeasure d ν)).re = -Id := by
      have hK_meas : Measurable (cornerProductKernel g I) := by
        simp_rw [funext (cornerProductKernel_apply g I)]
        exact measurable_const.mul (Finset.measurable_prod Finset.univ fun j _ ↦
          (continuous_wholeLineEval (g j)).measurable.comp
            (EuclideanSpace.proj j).continuous.measurable)
      have hK_int : Integrable (cornerProductKernel g I) volume := by
        simp_rw [funext (cornerProductKernel_apply g I)]
        exact (integrable_prod_euclideanSpace fun j ↦ integrable_wholeLineEval (g j)).const_mul _
      have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Complex.exp (Complex.I * ((p.2 * cornerProductKernel g I (0 - p.1) : ℝ) : ℂ)) - 1)
          (levyControlMeasure d ν) := by
        have h_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            Complex.exp (Complex.I *
              ((p.2 * cornerProductKernel g I (0 - p.1) : ℝ) : ℂ)) - 1 :=
          (measurable_const.mul (measurable_snd.mul (hK_meas.comp
            (measurable_const.sub measurable_fst))).complex_ofReal).cexp.sub measurable_const
        refine (shiftKernel_integrable hK_int hν1 0).norm.mono' h_meas.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hb := norm_exp_I_mul_sub_one_le_mul 1 (p.2 * cornerProductKernel g I (0 - p.1))
        simpa only [Complex.ofReal_one, mul_one, abs_one, one_mul, shiftKernel_apply] using hb
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
        one_mul, mul_assoc, ← Complex.ofReal_mul]
      have hp_int' := hp_int
      rw [levyControlMeasure_def] at hp_int'
      rw [← RCLike.re_eq_complex_re, ← integral_re hp_int, levyControlMeasure_def,
        MeasureTheory.integral_prod _ hp_int'.re]
      simp only [RCLike.re_eq_complex_re]
      have h_d (s : EuclideanSpace ℝ (Fin d)) : (∫ y : ℝ,
          (Complex.exp (Complex.I * ((y * cornerProductKernel g I (0 - s) : ℝ) : ℂ)) - 1).re
          ∂ν) = -(1 - Real.cos (∏ j : Fin d, Real.exp (-|s j|))) := by
        rw [integral_dirac, Complex.sub_re, Complex.one_re, Complex.ofReal_mul, ← mul_assoc,
          (cexp_I_mul_mul_re_im 1 (cornerProductKernel g I (0 - s))).1, one_mul,
          cornerProductKernel_apply]
        simp only [g, zero_sub, PiLp.neg_apply, wholeLineEval_realLineExpAbs, abs_neg]
        rcases neg_one_pow_eq_or ℝ (d - I.card) with hpow | hpow <;> rw [hpow]
        · simp only [one_mul]; ring
        · rw [show (-1 : ℝ) * ∏ j : Fin d, Real.exp (-|s j|) =
            -∏ j : Fin d, Real.exp (-|s j|) by ring, Real.cos_neg]; ring
      simp_rw [h_d, integral_neg]; rfl
    simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1; ring
  have h_lit_norm := charFun_idMovingAverage_expAbs_prod_dirac_one_norm d ((-1 : ℝ) ^ d) (by simp)
  rw [h_true_norm] at h_norm_eq
  change Real.exp (-((2 ^ d : ℝ) * Id)) =
    ‖charFun (P.map fun θ ↦ (-1 : ℝ) ^ d * idMovingAverage d ν (fun x ↦
      ∏ j : Fin d, wholeLineEval (g j) (x j)) 0 θ) 1‖ at h_norm_eq
  rw [h_lit_norm, Real.exp_eq_exp] at h_norm_eq
  have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    simpa using this
  nlinarith

/-- Explicit two-dimensional (`d = 2`) disproof of literal `thm:LTMAd` (`main.tex` L286–297). -/
theorem disproof_literal_thm_LTMAd_dim2 :
    ∃ (ν : Measure ℝ) (_ : SigmaFinite ν)
      (g : Fin 2 → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (f : Fin 2 → ℝ → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : EuclideanSpace ℝ (Fin 2) → Ω → ℝ),
      IsLevyMeasureReal ν ∧
      Integrable (fun y : ℝ ↦ |y|) ν ∧
      (∫ y in {y : ℝ | 1 < |y|}, y ∂ν = 0) ∧
      rajputRosinskiCondI 2 ν (fun x ↦ ∏ j, f j (x j)) ∧
      rajputRosinskiCondII 2 ν (fun x ↦ ∏ j, f j (x j)) ∧
      rajputRosinskiCondIII 2 ν (fun x ↦ ∏ j, f j (x j)) ∧
      IsAntipersistentKernel (fun x ↦ ∏ j, f j (x j)) ∧
      IsHyperuniformCovariance (fun t ↦ cov[idMovingAverage 2 ν (fun x ↦ ∏ j, f j (x j)) 0,
        idMovingAverage 2 ν (fun x ↦ ∏ j, f j (x j)) t; (levyControlMeasure 2 ν).poissonLaw]) ∧
      (∀ j : Fin 2, Measurable (f j)) ∧
      (∀ j : Fin 2, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ)) ∧
      Measurable (Function.uncurry X) ∧
      (∀ t : EuclideanSpace ℝ (Fin 2), IdentDistrib (X t) (X 0) P P) ∧
      (∀ (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin 2)), IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverage 2 ν (fun x ↦ ∏ j, f j (x j)) (t i) θ)
        P (levyControlMeasure 2 ν).poissonLaw) ∧
      (∀ t : EuclideanSpace ℝ (Fin 2), ∫ ω, X t ω ∂P = 0) ∧
      0 < cov[X 0, X 0; P] ∧
      ¬ TendstoInDistribution (fun (T : ℝ) (ω : Ω) (_ : Fin 1) ↦ sampleBoxIntegral X T 0 ω)
        atTop (fun (θ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (_ : Fin 1) ↦
          (-1 : ℝ) ^ 2 * idMovingAverage 2 ν
            (fun x ↦ ∏ j : Fin 2, TauCeti.W1p.wholeLineEval (g j) (x j)) 0 θ)
        (fun _ ↦ P) (levyControlMeasure 2 ν).poissonLaw :=
  disproof_literal_thm_LTMAd (d := 2) (by norm_num)

end Disproofs

end Papers.arxiv_2407_06806

end
