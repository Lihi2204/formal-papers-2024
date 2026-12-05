module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16153.Defs
public import Papers.arxiv_2401_16153.HaarRademacher
public import PaperLib.Analysis.Fourier.BabenkoBeckner.CentralLimit
public import PaperLib.Analysis.BanachLocalTheory.Khintchine

import PaperLib.Analysis.BooleanFunction.ComplexSpectral
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Central Limit Theorem for Rademacher Sums, Even-Moment Bounds, and Counterexample

This file establishes:
1. The standard Gaussian `L^p` moment formula `∫ |x|^p dN(0,1) = 2^{p/2} Γ((p+1)/2) / √π`
   and its identification with `khintchineGaussianConst p`.
2. The Central Limit Theorem convergence `rademacherUnitNorm p n → khintchineGaussianConst p`
   as `n → ∞`, as well as the even-moment limit `(2k)! / (2^k k!)`.
3. The even-moment upper bound `‖n^{-1/2} ∑_{j=1}^n r_j‖_{2k}^{2k} ≤ (2k)! / (2^k k!)`
   and the binomial series `∑_{k=0}^∞ ((2k)! / (2^k (k!)^2)) λ^k = 1 / √(1 - 2λ)` for
   `0 ≤ λ < 1 / 2`.
4. The exact formulas for `n = 2, 3` and the strict decrease
   `rademacherUnitNorm (5 / 2) 3 < rademacherUnitNorm (5 / 2) 2`.

All results use only standard Lean axioms.

References: Karagulyan, *On the best constants in Khintchine type inequalities for martingales*,
arXiv:2401.16153, Sections 1.3, 4, and 5.
-/

namespace Papers.arxiv_2401_16153

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Nat

public section

/-! ### 1. Standard Gaussian `L^p` Moment Identity -/

private lemma integrableOn_abs_rpow_exp_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Set.Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := p) (by linarith)).integrableOn (s := Set.Ioi 0)
  exact h.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi

private lemma integrable_abs_rpow_exp {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
  let f : ℝ → ℝ := fun x ↦ |x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hIoi : IntegrableOn f (Set.Ioi 0) := integrableOn_abs_rpow_exp_Ioi hp
  have hIio : IntegrableOn f (Set.Iio 0) := by
    have hind : Integrable ((Set.Ioi (0 : ℝ)).indicator f) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
    have hcomp : Integrable (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (-x)) := hind.comp_neg
    have heq : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (-x)) =
        (Set.Iio (0 : ℝ)).indicator f := by
      funext x
      by_cases hx : x < 0
      · have hneg : (0 : ℝ) < -x := neg_pos.mpr hx
        simp [Set.indicator_of_mem, hx, hneg, f]
      · have hneg : ¬ (0 : ℝ) < -x := by linarith
        simp [Set.indicator_of_notMem, hx, hneg]
    rw [heq] at hcomp
    exact (integrable_indicator_iff measurableSet_Iio).mp hcomp
  have hIic : IntegrableOn f (Set.Iic 0) := (integrableOn_Iic_iff_integrableOn_Iio).mpr hIio
  have hunion : IntegrableOn f (Set.Iic 0 ∪ Set.Ioi 0) := hIic.union hIoi
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

/-- Every positive real power `|x|^p` is integrable with respect to the standard Gaussian
distribution `gaussianReal 0 1`. -/
theorem integrable_abs_rpow_gaussianReal {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall (fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top))]
  have hfn : (fun x : ℝ ↦ |x| ^ p * (ProbabilityTheory.gaussianPDF 0 1 x).toReal) =
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (|x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
    funext x
    rw [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [hexp]
    ring
  rw [hfn]
  exact (integrable_abs_rpow_exp hp).const_mul _

/-- Standard Gaussian `L^p` moment formula:
`∫ |x|^p dN(0,1) = 2^{p/2} Γ((p + 1) / 2) / √π` for all `p > 0`. -/
theorem integral_abs_rpow_gaussianReal {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, |x| ^ p ∂ProbabilityTheory.gaussianReal 0 1 =
      (2 : ℝ) ^ (p / 2) * Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hfn : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • |x| ^ p) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (|x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    funext x
    rw [smul_eq_mul, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [hexp]
    ring
  rw [hfn, integral_const_mul]
  let g : ℝ → ℝ := fun x ↦ |x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hg_int : Integrable g := integrable_abs_rpow_exp hp
  have hsplit : ∫ x : ℝ, g x = (∫ x in Set.Iic 0, g x) + ∫ x in Set.Ioi 0, g x := by
    rw [← setIntegral_union (Set.disjoint_left.mpr (fun _ hx1 hx2 ↦ not_lt.mpr hx1 hx2))
        measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hsymm : ∫ x in Set.Iic 0, g x = ∫ x in Set.Ioi 0, g x := by
    rw [show Set.Iic (0 : ℝ) = Set.Iic (-(0 : ℝ)) by simp, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    simp [g]
  have hIoi : ∫ x in Set.Ioi 0, g x =
      (1 / 2 : ℝ) ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2) := by
    have hcongr : ∫ x in Set.Ioi 0, g x =
        ∫ x in Set.Ioi (0 : ℝ), x ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
      simp [g, abs_of_pos hx]
    rw [hcongr]
    exact integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p) (b := 1 / 2)
      (by norm_num) (by linarith) (by norm_num)
  rw [show ∫ x : ℝ, |x| ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = ∫ x : ℝ, g x from rfl,
    hsplit, hsymm, ← two_mul, hIoi]
  have h2pow : (1 / 2 : ℝ) ^ (-(p + 1) / 2) = (2 : ℝ) ^ ((p + 1) / 2) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = (2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow]
  have hcomb : ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ ((p + 1) / 2) = (2 : ℝ) ^ (p / 2) := by
    rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h2pow, hsqrt2pi, mul_inv]
  calc ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
        (2 * ((2 : ℝ) ^ ((p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2)))
      = (((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ ((p + 1) / 2)) *
        Real.Gamma ((p + 1) / 2) * (Real.sqrt Real.pi)⁻¹ := by ring
    _ = (2 : ℝ) ^ (p / 2) * Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi := by
        rw [hcomb, ← div_eq_mul_inv]

/-- The `p`-th root of the standard Gaussian `L^p` moment equals `khintchineGaussianConst p`. -/
theorem integral_abs_rpow_gaussianReal_rpow {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ, |x| ^ p ∂ProbabilityTheory.gaussianReal 0 1) ^ (1 / p) =
      khintchineGaussianConst p := by
  rw [integral_abs_rpow_gaussianReal hp, khintchineGaussianConst_def, mul_div_assoc]
  have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := by positivity
  have hpos2 : (0 : ℝ) ≤ Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.sqrt_nonneg _)
  rw [Real.mul_rpow hpos1 hpos2, ← Real.rpow_mul (by norm_num),
    show p / 2 * (1 / p) = 1 / 2 by field_simp [hp.ne'], ← Real.sqrt_eq_rpow]

/-! ### 2. Gamma Identity and Even-Moment Bounds -/

/-- Closed-form Gamma identity at half-integers:
`2^k Γ(k + 1/2) / √π = (2k)! / (2^k k!)`. -/
theorem two_pow_mul_gamma_div_sqrt_pi (k : ℕ) :
    (2 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / Real.sqrt Real.pi =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add, one_mul, mul_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [Real.Gamma_one_half_eq, div_self hpi]
  | succ m ih =>
    have hG : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      rw [Nat.cast_succ, show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hstep : (2 : ℝ) ^ (m + 1) * Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) / Real.sqrt Real.pi =
        (2 * (m : ℝ) + 1) *
          ((2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + 1 / 2) / Real.sqrt Real.pi) := by
      rw [hG, pow_succ]
      ring
    rw [hstep, ih]
    have hfac : (Nat.factorial (2 * (m + 1)) : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, Nat.factorial_succ, pow_succ]
    push_cast
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2m, hmf, hm1]

/-! ### 3. CLT Limit of `rademacherUnitNorm` -/

private noncomputable def truncAbsRpow (p M : ℝ) (hp : 0 < p) (hM : 0 < M) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ min (|x| ^ p) (M ^ p),
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hp.le)).min continuous_const⟩
    (M ^ p)
    (fun x y ↦ by
      have hx0 : 0 ≤ min (|x| ^ p) (M ^ p) :=
        le_min (Real.rpow_nonneg (abs_nonneg x) p) (Real.rpow_nonneg hM.le p)
      have hy0 : 0 ≤ min (|y| ^ p) (M ^ p) :=
        le_min (Real.rpow_nonneg (abs_nonneg y) p) (Real.rpow_nonneg hM.le p)
      have hxM : min (|x| ^ p) (M ^ p) ≤ M ^ p := min_le_right _ _
      have hyM : min (|y| ^ p) (M ^ p) ≤ M ^ p := min_le_right _ _
      change |min (|x| ^ p) (M ^ p) - min (|y| ^ p) (M ^ p)| ≤ M ^ p
      rw [abs_le]
      constructor <;> linarith)

private lemma truncAbsRpow_apply (p M : ℝ) (hp : 0 < p) (hM : 0 < M) (x : ℝ) :
    truncAbsRpow p M hp hM x = min (|x| ^ p) (M ^ p) := rfl

private lemma tail_bound_truncAbsRpow {p M : ℝ} {K : ℕ} (hp : 0 < p) (hM : 0 < M)
    (hK : p < (K : ℝ)) (x : ℝ) :
    0 ≤ |x| ^ p - truncAbsRpow p M hp hM x ∧
      |x| ^ p - truncAbsRpow p M hp hM x ≤ |x| ^ K / M ^ ((K : ℝ) - p) := by
  rw [truncAbsRpow_apply]
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  by_cases hx : |x| ≤ M
  · have hle : |x| ^ p ≤ M ^ p := Real.rpow_le_rpow (abs_nonneg x) hx hp.le
    rw [min_eq_left hle, sub_self]
    positivity
  · push Not at hx
    have hx_pos : 0 < |x| := lt_trans hM hx
    have hKp : 0 < (K : ℝ) - p := sub_pos.mpr hK
    have hpow_le : M ^ ((K : ℝ) - p) ≤ |x| ^ ((K : ℝ) - p) :=
      Real.rpow_le_rpow hM.le hx.le hKp.le
    have hmin_nonneg : 0 ≤ min (|x| ^ p) (M ^ p) :=
      le_min (Real.rpow_nonneg (abs_nonneg x) p) (Real.rpow_nonneg hM.le p)
    calc |x| ^ p - min (|x| ^ p) (M ^ p)
        ≤ |x| ^ p := sub_le_self _ hmin_nonneg
      _ = |x| ^ (K : ℝ) / |x| ^ ((K : ℝ) - p) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos,
            add_sub_cancel]
      _ = |x| ^ K / |x| ^ ((K : ℝ) - p) := by rw [Real.rpow_natCast]
      _ ≤ |x| ^ K / M ^ ((K : ℝ) - p) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) K)
            (Real.rpow_pos_of_pos hM _) hpow_le

/-- Convergence of the `p`-th absolute moment of the normalized Rademacher sum to the
standard Gaussian `p`-th absolute moment for every `p > 0`. -/
theorem tendsto_integral_abs_rademacherSum_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ p
        ∂BooleanFunction.uniformCubeMeasure (Fin n))
      atTop
      (𝓝 (∫ x : ℝ, |x| ^ p ∂ProbabilityTheory.gaussianReal 0 1)) := by
  let K : ℕ := Nat.ceil p + 1
  have hK : p < (K : ℝ) := by
    have hceil : p ≤ (Nat.ceil p : ℝ) := Nat.le_ceil p
    have : (K : ℝ) = (Nat.ceil p : ℝ) + 1 := by simp [K]
    linarith
  have hKp : 0 < (K : ℝ) - p := sub_pos.mpr hK
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans hp hK
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hγ_int_p : Integrable (fun x : ℝ ↦ |x| ^ p) γ := integrable_abs_rpow_gaussianReal hp
  have hγ_int_K : Integrable (fun x : ℝ ↦ |x| ^ K) γ := by
    simpa only [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal hKpos
  let C₁ : ℝ := 2 * (K.factorial : ℝ) * Real.exp (1 / 2)
  let C₂ : ℝ := ∫ x : ℝ, |x| ^ K ∂γ
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := integral_nonneg (fun x ↦ pow_nonneg (abs_nonneg x) K)
  let C : ℝ := max C₁ C₂ + 1
  have hC_pos : 0 < C := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max 1 ((3 * C / ε + 1) ^ (1 / ((K : ℝ) - p)))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMpow : 3 * C / ε < M ^ ((K : ℝ) - p) := by
    have hbase : 0 ≤ 3 * C / ε + 1 := by positivity
    have hle : ((3 * C / ε + 1) ^ (1 / ((K : ℝ) - p))) ^ ((K : ℝ) - p) ≤ M ^ ((K : ℝ) - p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase _) (le_max_right _ _) hKp.le
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hKp.ne', Real.rpow_one] at hle
    linarith
  have hC_div : C / M ^ ((K : ℝ) - p) < ε / 3 := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hM _)]
    have hmul := (div_lt_iff₀ hε).mp hMpow
    linarith
  let fM := truncAbsRpow p M hp hM
  have hweak : Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ, fM x
        ∂((BooleanFunction.uniformCubeMeasure (Fin n)).map (MeasureTheory.rademacherSum n)))
      atTop (𝓝 (∫ x : ℝ, fM x ∂γ)) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      MeasureTheory.tendsto_probabilityMeasure_map_rademacherSum) fM
    simpa only [Measure.coe_toProbabilityMeasure] using h
  rw [Metric.tendsto_atTop] at hweak
  rcases hweak (ε / 3) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hmap_n : ∫ x : ℝ, fM x
        ∂((BooleanFunction.uniformCubeMeasure (Fin n)).map (MeasureTheory.rademacherSum n)) =
      ∫ ω : Fin n → Bool, fM (MeasureTheory.rademacherSum n ω)
        ∂BooleanFunction.uniformCubeMeasure (Fin n) :=
    integral_map (MeasureTheory.measurable_rademacherSum n).aemeasurable
      fM.continuous.aestronglyMeasurable
  have hdiff_n :
      |∫ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ p
          ∂BooleanFunction.uniformCubeMeasure (Fin n) -
        ∫ ω : Fin n → Bool, fM (MeasureTheory.rademacherSum n ω)
          ∂BooleanFunction.uniformCubeMeasure (Fin n)| < ε / 3 := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    have hnn : 0 ≤ ∫ ω : Fin n → Bool,
        (|MeasureTheory.rademacherSum n ω| ^ p - fM (MeasureTheory.rademacherSum n ω))
        ∂BooleanFunction.uniformCubeMeasure (Fin n) :=
      integral_nonneg (fun ω ↦ (tail_bound_truncAbsRpow hp hM hK _).1)
    rw [abs_of_nonneg hnn]
    calc ∫ ω : Fin n → Bool,
          (|MeasureTheory.rademacherSum n ω| ^ p - fM (MeasureTheory.rademacherSum n ω))
          ∂BooleanFunction.uniformCubeMeasure (Fin n)
        ≤ ∫ ω : Fin n → Bool,
          |MeasureTheory.rademacherSum n ω| ^ K / M ^ ((K : ℝ) - p)
          ∂BooleanFunction.uniformCubeMeasure (Fin n) :=
          integral_mono Integrable.of_finite Integrable.of_finite
            (fun ω ↦ (tail_bound_truncAbsRpow hp hM hK _).2)
      _ = (∫ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ K
            ∂BooleanFunction.uniformCubeMeasure (Fin n)) / M ^ ((K : ℝ) - p) :=
          integral_div _ _
      _ ≤ C₁ / M ^ ((K : ℝ) - p) :=
          div_le_div_of_nonneg_right (MeasureTheory.integral_abs_rademacherSum_pow_le n K)
            (Real.rpow_pos_of_pos hM _).le
      _ ≤ C / M ^ ((K : ℝ) - p) :=
          div_le_div_of_nonneg_right (by linarith [le_max_left C₁ C₂])
            (Real.rpow_pos_of_pos hM _).le
      _ < ε / 3 := hC_div
  have hdiff_γ : |∫ x : ℝ, |x| ^ p ∂γ - ∫ x : ℝ, fM x ∂γ| < ε / 3 := by
    rw [← integral_sub hγ_int_p (fM.integrable γ)]
    have hnn : 0 ≤ ∫ x : ℝ, (|x| ^ p - fM x) ∂γ :=
      integral_nonneg (fun x ↦ (tail_bound_truncAbsRpow hp hM hK x).1)
    rw [abs_of_nonneg hnn]
    calc ∫ x : ℝ, (|x| ^ p - fM x) ∂γ
        ≤ ∫ x : ℝ, |x| ^ K / M ^ ((K : ℝ) - p) ∂γ :=
          integral_mono (hγ_int_p.sub (fM.integrable γ)) (hγ_int_K.div_const _)
            (fun x ↦ (tail_bound_truncAbsRpow hp hM hK x).2)
      _ = C₂ / M ^ ((K : ℝ) - p) := integral_div _ _
      _ ≤ C / M ^ ((K : ℝ) - p) :=
          div_le_div_of_nonneg_right (by linarith [le_max_right C₁ C₂])
            (Real.rpow_pos_of_pos hM _).le
      _ < ε / 3 := hC_div
  have hmid : |∫ ω : Fin n → Bool, fM (MeasureTheory.rademacherSum n ω)
        ∂BooleanFunction.uniformCubeMeasure (Fin n) -
      ∫ x : ℝ, fM x ∂γ| < ε / 3 := by
    have h := hN n hn
    rw [Real.dist_eq, hmap_n] at h
    exact h
  have htri1 := abs_sub_le
    (∫ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ p
      ∂BooleanFunction.uniformCubeMeasure (Fin n))
    (∫ ω : Fin n → Bool, fM (MeasureTheory.rademacherSum n ω)
      ∂BooleanFunction.uniformCubeMeasure (Fin n))
    (∫ x : ℝ, |x| ^ p ∂γ)
  have htri2 := abs_sub_le
    (∫ ω : Fin n → Bool, fM (MeasureTheory.rademacherSum n ω)
      ∂BooleanFunction.uniformCubeMeasure (Fin n))
    (∫ x : ℝ, fM x ∂γ)
    (∫ x : ℝ, |x| ^ p ∂γ)
  have hcomm := abs_sub_comm (∫ x : ℝ, fM x ∂γ) (∫ x : ℝ, |x| ^ p ∂γ)
  linarith

/-- Central Limit Theorem limit of `rademacherUnitNorm`:
`‖n^{-1/2} ∑_{k=1}^n r_k‖_p → √2 (Γ((p + 1) / 2) / √π)^{1/p}` as `n → ∞` for `p > 0`. -/
theorem tendsto_rademacherUnitNorm {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ rademacherUnitNorm p n) atTop (𝓝 (khintchineGaussianConst p)) := by
  have hcont : Continuous (fun y : ℝ ↦ y ^ (1 / p)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  have hlim := (hcont.tendsto _).comp (tendsto_integral_abs_rademacherSum_rpow hp)
  rw [integral_abs_rpow_gaussianReal_rpow hp] at hlim
  exact hlim.congr (fun n ↦ (rademacherUnitNorm_eq_cube hp n).symm)

/-- Even-moment Central Limit Theorem limit:
`‖n^{-1/2} ∑_{j=1}^n r_j‖_{2k}^{2k} → (2k)! / (2^k k!)` as `n → ∞` for every `k : ℕ`. -/
theorem tendsto_rademacherUnitNorm_pow_two_mul (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (rademacherUnitNorm (2 * k : ℝ) n) ^ (2 * k)) atTop
      (𝓝 ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hp : (0 : ℝ) < (2 * (k : ℝ)) := by positivity
    have hlim := (tendsto_rademacherUnitNorm hp).pow (2 * k)
    have hrhs : (khintchineGaussianConst (2 * (k : ℝ))) ^ (2 * k) =
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
      rw [← integral_abs_rpow_gaussianReal_rpow hp]
      have hnn : 0 ≤ ∫ x : ℝ, |x| ^ (2 * (k : ℝ)) ∂ProbabilityTheory.gaussianReal 0 1 :=
        integral_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_mul, Nat.cast_ofNat,
        one_div_mul_cancel hp.ne', Real.rpow_one, integral_abs_rpow_gaussianReal hp]
      have hhalf : (2 * (k : ℝ)) / 2 = (k : ℝ) := by ring
      have harg : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
      rw [hhalf, harg, Real.rpow_natCast, two_pow_mul_gamma_div_sqrt_pi k]
    rwa [hrhs] at hlim

/-! ### 4. Even-Moment Bound and Binomial Series -/

private def boolEquivUnitsInt : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> decide
  right_inv u := by
    have hu : u = 1 ∨ u = -1 := Int.units_eq_one_or u
    rcases hu with rfl | rfl <;> decide

private lemma boolEquivUnitsInt_smul (b : Bool) (r : ℝ) :
    (boolEquivUnitsInt b) • r = (if b then (1 : ℝ) else -1) * r := by
  cases b <;> simp [boolEquivUnitsInt]

/-- Even-moment Khintchine upper bound for normalized Rademacher sums:
`‖n^{-1/2} ∑_{j=1}^n r_j‖_{2k}^{2k} ≤ (2k)! / (2^k k!)` for all `k, n : ℕ`. -/
theorem rademacherUnitNorm_pow_two_mul_le (k n : ℕ) :
    (rademacherUnitNorm (2 * k : ℝ) n) ^ (2 * k) ≤
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrad : rademacherUnitNorm (2 * (k : ℝ)) 0 = 0 := by
      rw [rademacherUnitNorm_def]; simp
    rw [hrad, zero_pow (by omega)]
    positivity
  have hp : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hnn : 0 ≤ ∫ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ (2 * (k : ℝ))
      ∂BooleanFunction.uniformCubeMeasure (Fin n) :=
    integral_nonneg (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [rademacherUnitNorm_eq_cube hp n, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
    Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hnatpow : (fun ω : Fin n → Bool ↦ |MeasureTheory.rademacherSum n ω| ^ (2 * (k : ℝ))) =
      fun ω : Fin n → Bool ↦ |MeasureTheory.rademacherSum n ω| ^ (2 * k) := by
    funext ω
    rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [hnatpow, BooleanFunction.integral_uniformCubeMeasure_eq_sum, Fintype.card_fin,
    smul_eq_mul, inv_pow]
  let a : Fin n → ℝ := fun _ ↦ (Real.sqrt n)⁻¹
  let e : (Fin n → Bool) ≃ (Fin n → ℤˣ) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivUnitsInt
  have hsum_eq :
      ∑ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ (2 * k) =
        ∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ε i • a i| ^ (2 * k) := by
    refine Fintype.sum_equiv e _ _ (fun ω ↦ ?_)
    congr 2
    rw [MeasureTheory.rademacherSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    change (Real.sqrt n)⁻¹ * (if ω i then 1 else -1) = (boolEquivUnitsInt (ω i)) • (Real.sqrt n)⁻¹
    rw [boolEquivUnitsInt_smul, mul_comm]
  have hcard : (Fintype.card (Fin n → ℤˣ) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_congr e.symm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  have hexp :
      ((2 : ℝ) ^ n)⁻¹ * ∑ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ (2 * k) =
        Finset.univ.expect (fun ε : Fin n → ℤˣ ↦ |∑ i : Fin n, ε i • a i| ^ (2 * k)) := by
    rw [hsum_eq, Finset.expect_eq_sum_div_card, Finset.card_univ, ← hcard, div_eq_inv_mul]
  have hnorm : ‖WithLp.toLp 2 a‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsq : ∑ i : Fin n, ‖a i‖ ^ 2 = 1 := by
      simp only [a, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    rw [hsq, Real.sqrt_one]
  have hbound :
      ((2 : ℝ) ^ n)⁻¹ * ∑ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ (2 * k) ≤
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
    rw [hexp]
    calc Finset.univ.expect (fun ε : Fin n → ℤˣ ↦ |∑ i : Fin n, ε i • a i| ^ (2 * k))
        ≤ TauCeti.oddDoubleFactorial k * ‖WithLp.toLp 2 a‖ ^ (2 * k) :=
          TauCeti.expect_abs_sum_units_smul_pow_two_mul_le k a
      _ = TauCeti.oddDoubleFactorial k := by rw [hnorm, one_pow, mul_one]
      _ = (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) :=
          TauCeti.oddDoubleFactorial_eq_factorial_div k
  convert hbound using 2
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma choose_neg_half_mul_neg_two_pow (k : ℕ) :
    Ring.choose (-(1 / 2 : ℝ)) k * (-2 : ℝ) ^ k =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * Ring.choose (-(1 / 2 : ℝ)) (m + 1) =
        (-(1 / 2 : ℝ) - (m : ℝ)) * Ring.choose (-(1 / 2 : ℝ)) m := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-(1 / 2 : ℝ)) (m + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-(1 / 2 : ℝ)) m
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, h2] at h1
      simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at h1
      have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      apply mul_left_cancel₀ hmf
      linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hchoose : Ring.choose (-(1 / 2 : ℝ)) (m + 1) =
        (-(1 / 2 : ℝ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) * Ring.choose (-(1 / 2 : ℝ)) m := by
      rw [div_mul_eq_mul_div, eq_div_iff hm1, mul_comm _ ((m + 1 : ℕ) : ℝ)]
      exact hstep
    rw [hchoose, pow_succ]
    calc (-(1 / 2 : ℝ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) * Ring.choose (-(1 / 2 : ℝ)) m *
          ((-2 : ℝ) ^ m * (-2 : ℝ))
        = (2 * (m : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) *
          (Ring.choose (-(1 / 2 : ℝ)) m * (-2 : ℝ) ^ m) := by ring
      _ = (2 * (m : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) *
          ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by rw [ih]
      _ = (Nat.factorial (2 * (m + 1)) : ℝ) /
          ((2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2) := by
          have hfac : (Nat.factorial (2 * (m + 1)) : ℝ) =
              (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
            push_cast
            ring
          rw [hfac, Nat.factorial_succ, pow_succ]
          push_cast
          have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h2m, hmf, hm1']
          ring

/-- Binomial series identity:
`∑_{k=0}^∞ ((2k)! / (2^k (k!)^2)) t^k = 1 / √(1 - 2t)` for `0 ≤ t < 1 / 2`. -/
theorem hasSum_centralBinom_div_two_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    HasSum
      (fun k : ℕ ↦
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * t ^ k)
      (1 / Real.sqrt (1 - 2 * t)) := by
  have hps := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))
  have hmem : (-(2 * t) : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg,
      abs_of_nonneg (by linarith)]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hsum := hps.hasSum_sub hmem
  simp only [sub_zero, binomialSeries_apply, smul_eq_mul, List.prod_ofFn,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsum
  have hval : (1 + -(2 * t)) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 - 2 * t) := by
    rw [← sub_eq_add_neg, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
  rw [hval] at hsum
  refine hsum.congr_fun (fun k ↦ ?_)
  rw [show -(2 * t) = (-2 : ℝ) * t by ring, mul_pow, ← mul_assoc,
    choose_neg_half_mul_neg_two_pow k]

/-! ### 5. Section 5 Counterexample at `p = 5 / 2` -/

/-- Exact `p`-th moment formula for `n = 2`:
`‖(r_1 + r_2) / √2‖_p^p = 2^{p/2} / 2` for `p > 0`. -/
theorem rademacherUnitNorm_two_rpow {p : ℝ} (hp : 0 < p) :
    (rademacherUnitNorm p 2) ^ p = (2 : ℝ) ^ (p / 2) / 2 := by
  have hnn : 0 ≤ ∫ ω : Fin 2 → Bool, |MeasureTheory.rademacherSum 2 ω| ^ p
      ∂BooleanFunction.uniformCubeMeasure (Fin 2) :=
    integral_nonneg (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [rademacherUnitNorm_eq_cube hp 2, ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne',
    Real.rpow_one, BooleanFunction.integral_uniformCubeMeasure_eq_sum, Fintype.card_fin,
    smul_eq_mul, inv_pow]
  have hsum :
      ∑ ω : Fin 2 → Bool, |MeasureTheory.rademacherSum 2 ω| ^ p =
        2 * (2 : ℝ) ^ (p / 2) := by
    rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) _
        (fun ab : Bool × Bool ↦
          |(Real.sqrt 2)⁻¹ * ((if ab.1 then (1 : ℝ) else -1) +
            (if ab.2 then (1 : ℝ) else -1))| ^ p)
        (fun ω ↦ by
          congr 2
          rw [MeasureTheory.rademacherSum_def, Fin.sum_univ_two]
          rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hzero : |(Real.sqrt 2)⁻¹ * ((1 : ℝ) + -1)| ^ p = 0 := by
      simp [Real.zero_rpow hp.ne']
    have hzero' : |(Real.sqrt 2)⁻¹ * ((-1 : ℝ) + 1)| ^ p = 0 := by
      simp [Real.zero_rpow hp.ne']
    have hpos : |(Real.sqrt 2)⁻¹ * ((1 : ℝ) + 1)| ^ p = (2 : ℝ) ^ (p / 2) := by
      have h1 : (Real.sqrt 2)⁻¹ * ((1 : ℝ) + 1) = Real.sqrt 2 := by
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; linarith
      rw [h1, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hneg : |(Real.sqrt 2)⁻¹ * ((-1 : ℝ) + -1)| ^ p = (2 : ℝ) ^ (p / 2) := by
      have h1 : (Real.sqrt 2)⁻¹ * ((-1 : ℝ) + -1) = -((Real.sqrt 2)⁻¹ * ((1 : ℝ) + 1)) := by ring
      rw [h1, abs_neg, hpos]
    rw [hpos, hzero, hzero', hneg]
    ring
  have hres : ((2 : ℝ) ^ 2)⁻¹ * ∑ ω : Fin 2 → Bool, |MeasureTheory.rademacherSum 2 ω| ^ p =
      (2 : ℝ) ^ (p / 2) / 2 := by
    rw [hsum]
    ring
  convert hres using 2
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) (fun _ _ ↦ rfl)

private def finThreeEquivBool : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) where
  toFun ω := (ω 0, (ω 1, ω 2))
  invFun t i := match i with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2
  left_inv ω := by
    funext i
    fin_cases i <;> rfl
  right_inv t := by rfl

/-- Exact `p`-th moment formula for `n = 3`:
`‖(r_1 + r_2 + r_3) / √3‖_p^p = 3^{p/2} / 4 + 3 / (4 * 3^{p/2})` for `p > 0`. -/
theorem rademacherUnitNorm_three_rpow {p : ℝ} (hp : 0 < p) :
    (rademacherUnitNorm p 3) ^ p = (3 : ℝ) ^ (p / 2) / 4 + 3 / (4 * (3 : ℝ) ^ (p / 2)) := by
  have hnn : 0 ≤ ∫ ω : Fin 3 → Bool, |MeasureTheory.rademacherSum 3 ω| ^ p
      ∂BooleanFunction.uniformCubeMeasure (Fin 3) :=
    integral_nonneg (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [rademacherUnitNorm_eq_cube hp 3, ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne',
    Real.rpow_one, BooleanFunction.integral_uniformCubeMeasure_eq_sum, Fintype.card_fin,
    smul_eq_mul, inv_pow]
  have hsum :
      ∑ ω : Fin 3 → Bool, |MeasureTheory.rademacherSum 3 ω| ^ p =
        2 * (3 : ℝ) ^ (p / 2) + 6 * ((3 : ℝ) ^ (p / 2))⁻¹ := by
    rw [Fintype.sum_equiv finThreeEquivBool _
        (fun t : Bool × (Bool × Bool) ↦
          |(Real.sqrt 3)⁻¹ * ((if t.1 then (1 : ℝ) else -1) +
            (if t.2.1 then (1 : ℝ) else -1) + (if t.2.2 then (1 : ℝ) else -1))| ^ p)
        (fun ω ↦ by
          congr 2
          rw [MeasureTheory.rademacherSum_def, Fin.sum_univ_three]
          rfl)]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have h3 : |(Real.sqrt 3)⁻¹ * ((1 : ℝ) + 1 + 1)| ^ p = (3 : ℝ) ^ (p / 2) := by
      have h1 : (Real.sqrt 3)⁻¹ * ((1 : ℝ) + 1 + 1) = Real.sqrt 3 := by
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; linarith
      rw [h1, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h1val : |(Real.sqrt 3)⁻¹ * 1| ^ p = ((3 : ℝ) ^ (p / 2))⁻¹ := by
      rw [mul_one, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), Real.inv_rpow (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have hm1val : |(Real.sqrt 3)⁻¹ * (-1 : ℝ)| ^ p = ((3 : ℝ) ^ (p / 2))⁻¹ := by
      rw [mul_neg, abs_neg, h1val]
    have hm3 : |(Real.sqrt 3)⁻¹ * ((-1 : ℝ) + -1 + -1)| ^ p = (3 : ℝ) ^ (p / 2) := by
      have hneg : (Real.sqrt 3)⁻¹ * ((-1 : ℝ) + -1 + -1) =
          -((Real.sqrt 3)⁻¹ * ((1 : ℝ) + 1 + 1)) := by ring
      rw [hneg, abs_neg, h3]
    have h1a : ((1 : ℝ) + 1 + -1) = 1 := by norm_num
    have h1b : ((1 : ℝ) + -1 + 1) = 1 := by norm_num
    have h1c : ((-1 : ℝ) + 1 + 1) = 1 := by norm_num
    have hm1a : ((1 : ℝ) + -1 + -1) = -1 := by norm_num
    have hm1b : ((-1 : ℝ) + 1 + -1) = -1 := by norm_num
    have hm1c : ((-1 : ℝ) + -1 + 1) = -1 := by norm_num
    rw [h3, hm3, h1a, h1b, h1c, hm1a, hm1b, hm1c, h1val, hm1val]
    ring
  have hres : ((2 : ℝ) ^ 3)⁻¹ * ∑ ω : Fin 3 → Bool, |MeasureTheory.rademacherSum 3 ω| ^ p =
      (3 : ℝ) ^ (p / 2) / 4 + 3 / (4 * (3 : ℝ) ^ (p / 2)) := by
    rw [hsum]
    have hne : (3 : ℝ) ^ (p / 2) ≠ 0 := by positivity
    field_simp [hne]
    ring
  convert hres using 2
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- Counterexample to monotonicity of normalized Rademacher norms at `p = 5 / 2`: the `5/2`-th
power of the normalized Rademacher sum norm strictly decreases from `n = 2` to `n = 3`. -/
theorem section5_counterexample_rpow :
    (rademacherUnitNorm (5 / 2 : ℝ) 3) ^ (5 / 2 : ℝ) <
      (rademacherUnitNorm (5 / 2 : ℝ) 2) ^ (5 / 2 : ℝ) := by
  rw [rademacherUnitNorm_three_rpow (by norm_num), rademacherUnitNorm_two_rpow (by norm_num)]
  set a : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  set b : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have ha4 : a ^ 4 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hb4 : b ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_lt : a < 132 / 100 := by
    have h : a ^ 4 < (132 / 100 : ℝ) ^ 4 := by rw [ha4]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h
  have ha_gt : 131 / 100 < a := by
    have h : (131 / 100 : ℝ) ^ 4 < a ^ 4 := by rw [ha4]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 ha_pos.le h
  have hb_gt : 1189 / 1000 < b := by
    have h : (1189 / 1000 : ℝ) ^ 4 < b ^ 4 := by rw [hb4]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 hb_pos.le h
  have h3_54 : (3 : ℝ) ^ ((5 / 2 : ℝ) / 2) = 3 * a := by
    rw [show (5 / 2 : ℝ) / 2 = 1 + 1 / 4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2_54 : (2 : ℝ) ^ ((5 / 2 : ℝ) / 2) = 2 * b := by
    rw [show (5 / 2 : ℝ) / 2 = 1 + 1 / 4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h3_54, h2_54]
  have hinv : 3 / (4 * (3 * a)) = 1 / (4 * a) := by
    field_simp [ha_pos.ne']
  have hinv_lt : 1 / (4 * a) < 100 / (4 * 131) := by
    have h1 : 4 * (131 / 100 : ℝ) < 4 * a := by linarith
    have h2 : (4 * a)⁻¹ < (4 * (131 / 100 : ℝ))⁻¹ :=
      inv_strictAnti₀ (by norm_num) h1
    rw [one_div]
    linarith [show (4 * (131 / 100 : ℝ))⁻¹ = 100 / (4 * 131) by norm_num]
  rw [hinv]
  linarith

/-- Strict decrease of the normalized Rademacher `L^{5/2}` norm from `n = 2` to `n = 3`:
`rademacherUnitNorm (5 / 2) 3 < rademacherUnitNorm (5 / 2) 2`. -/
theorem section5_counterexample :
    rademacherUnitNorm (5 / 2 : ℝ) 3 < rademacherUnitNorm (5 / 2 : ℝ) 2 := by
  by_contra h
  push Not at h
  have hnn : 0 ≤ rademacherUnitNorm (5 / 2 : ℝ) 2 := by
    rw [rademacherUnitNorm_def]
    exact ENNReal.toReal_nonneg
  have hle := Real.rpow_le_rpow hnn h (by norm_num : (0 : ℝ) ≤ 5 / 2)
  linarith [section5_counterexample_rpow]

end

end Papers.arxiv_2401_16153
