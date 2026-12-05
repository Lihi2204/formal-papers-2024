module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02951.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2410_02951.LMixingIntegral
import Papers.arxiv_2410_02951.SpectralMixing

/-!
# Main $L^q$ Convergence Bound for Bartlett and Welch Estimators

Proves the iterative error recursion and the $L^q$ convergence theorems
for Bartlett, Welch, and general unit-norm spectral estimators on discrete-time zero-mean
$L$-mixing processes under standard Lean axioms, establishing both the sharper `repairedBq`
bounds and the literal `arXiv:2410.02951v2` `paperBq` bounds across overlapping Welch
(`1 ≤ K ≤ M`), Bartlett (`K = M ≥ 1`), and `K > M` parameter regimes.

## Main declarations

- `Papers.arxiv_2410_02951.iterSpectralEstimator_error_step`,
  `Papers.arxiv_2410_02951.iterSpectralEstimator_error_expand`:
  iterative error recursion `e_{k+1} = (1 - α_k) e_k + α_k z̃_k` and finite-horizon product
  expansion (`main.tex:652-662`).
- `Papers.arxiv_2410_02951.theorem_main_centered_sharp`,
  `Papers.arxiv_2410_02951.theorem_main_centered`:
  sharp `repairedBq / √k` and `log₂(log₂ k) / √k` bounds for centered estimator deviations
  without requiring second-order stationarity.
- `Papers.arxiv_2410_02951.theorem_main`,
  `Papers.arxiv_2410_02951.theorem_main_batch`,
  `Papers.arxiv_2410_02951.theorem_main_bartlett`,
  `Papers.arxiv_2410_02951.theorem_main_welch`:
  general-`K` `repairedBq` versions of `\label{theorem_main}` against `barZ = 𝔼[z₀]` under
  second-order stationarity, plus $M$-independent Bartlett and general Welch specializations.
- `Papers.arxiv_2410_02951.theorem_main_centered_sharp_paperBq`,
  `Papers.arxiv_2410_02951.theorem_main_centered_paperBq`:
  literal `paperBq` (`arXiv:2410.02951v2`) centered convergence bounds for overlapping Welch
  (`1 ≤ K ≤ M`).
- `Papers.arxiv_2410_02951.theorem_main_paperBq`,
  `Papers.arxiv_2410_02951.theorem_main_batch_paperBq`,
  `Papers.arxiv_2410_02951.theorem_main_bartlett_paperBq`,
  `Papers.arxiv_2410_02951.theorem_main_welch_overlap_paperBq`:
  literal `paperBq` (`arXiv:2410.02951v2`) stationary `\label{theorem_main}` bounds against
  `barZ = 𝔼[z₀]`, including Bartlett (`K = M ≥ 1`) and overlapping Welch (`1 ≤ K ≤ M`).
- `Papers.arxiv_2410_02951.theorem_main_centered_paperBq_of_q_le`,
  `Papers.arxiv_2410_02951.theorem_main_centered_paperBq_of_k_le`:
  literal `paperBq` centered convergence bounds extending to `K > M` when `q ≤ 1458` or
  `4 ≤ k ≤ 96`.

## Source correspondence

Corresponds to Theorem 1 in Section 3 and Section 5.1 of
`main.tex` (`arXiv:2410.02951v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_02951

/-! ### Section 1: Iterative estimator error recursion -/

section IterativeRecursion

/-- One-step recursion for the centered iterative estimator error `e_k = x_k - barZ` with
step size `α_k = (k + 1)⁻¹` (`main.tex:656-657`). -/
theorem iterSpectralEstimator_error_step {n : ℕ} (z : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (barZ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    iterSpectralEstimator z (k + 1) - barZ =
      (1 - ((k + 1 : ℂ)⁻¹)) • (iterSpectralEstimator z k - barZ) +
        ((k + 1 : ℂ)⁻¹) • (z k - barZ) := by
  ext a b
  simp only [iterSpectralEstimator_succ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Multi-step expansion of `e_k = iterSpectralEstimator z k - barZ` starting from `k₀ ≤ k`
(`main.tex:661`). -/
theorem iterSpectralEstimator_error_expand {n : ℕ} (z : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (barZ : Matrix (Fin n) (Fin n) ℂ) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    let α : ℕ → ℂ := fun j ↦ ((j + 1 : ℂ)⁻¹)
    iterSpectralEstimator z k - barZ =
      (∏ i ∈ Finset.Ico k₀ k, (1 - α i)) • (iterSpectralEstimator z k₀ - barZ) +
        ∑ i ∈ Finset.Ico k₀ k, ((∏ j ∈ Finset.Ico (i + 1) k, (1 - α j)) * α i) •
          (z i - barZ) := by
  intro α
  induction k with
  | zero =>
    have hk0 : k₀ = 0 := by omega
    subst hk0
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp
    · have hk_le : k₀ ≤ k := Nat.lt_succ_iff.mp hlt
      rw [iterSpectralEstimator_error_step, ih hk_le, Finset.prod_Ico_succ_top hk_le,
        Finset.sum_Ico_succ_top hk_le]
      have hterm : ∑ i ∈ Finset.Ico k₀ k,
          ((∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - α j)) * α i) • (z i - barZ) =
          (1 - α k) • ∑ i ∈ Finset.Ico k₀ k,
            ((∏ j ∈ Finset.Ico (i + 1) k, (1 - α j)) * α i) • (z i - barZ) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i + 1 ≤ k := (Finset.mem_Ico.mp hi).2
        rw [Finset.prod_Ico_succ_top hi_le, smul_smul]
        congr 1
        ring
      have hlast : (∏ j ∈ Finset.Ico (k + 1) (k + 1), (1 - α j)) * α k = α k := by simp
      rw [hterm, hlast, smul_add, smul_smul]
      have hprod_comm : (1 - α k) * ∏ i ∈ Finset.Ico k₀ k, (1 - α i) =
          (∏ i ∈ Finset.Ico k₀ k, (1 - α i)) * (1 - α k) := mul_comm _ _
      rw [hprod_comm]
      dsimp only [α]
      abel

end IterativeRecursion

/-! ### Section 2: Centering discrete-time $L$-mixing processes and Frobenius expectations -/

section CenteredMixing

private lemma isDiscLMixing_integrable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) (i : ℕ) : Integrable (Z i) μ := by
  refine memLp_one_iff_integrable.mp ?_
  rw [memLp_iff, ← ENNReal.ofReal_one]
  refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hZ.mBounded 1 le_rfl)
  rw [discMomentBoundENN_def]
  exact le_iSup (fun r : ℕ ↦ eLpNorm (Z r) (ENNReal.ofReal 1) μ) i

private lemma isZeroMeanDisc_centered {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) :
    IsZeroMeanDisc μ (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) := by
  rw [isZeroMeanDisc_iff]
  intro i
  rw [integral_sub (isDiscLMixing_integrable hZ i) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

private lemma eLpNorm_centered_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) {q : ℝ} (hq : 1 ≤ q) (i : ℕ) :
    eLpNorm (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) (ENNReal.ofReal q) μ ≤
      2 * eLpNorm (Z i) (ENNReal.ofReal q) μ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hint := isDiscLMixing_integrable hZ i
  have hmean_norm : ‖∫ ω', Z i ω' ∂μ‖ ≤ ∫ ω', ‖Z i ω'‖ ∂μ := norm_integral_le_integral_norm _
  have hmean_enn : eLpNorm (fun _ : Ω ↦ ∫ ω', Z i ω' ∂μ) (ENNReal.ofReal q) μ ≤
      eLpNorm (Z i) (ENNReal.ofReal q) μ := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq_pos).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm]
    calc ENNReal.ofReal ‖∫ ω', Z i ω' ∂μ‖
        ≤ ENNReal.ofReal (∫ ω', ‖Z i ω'‖ ∂μ) := ENNReal.ofReal_le_ofReal hmean_norm
      _ = ∫⁻ ω', ‖Z i ω'‖ₑ ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hint.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          exact lintegral_congr fun ω ↦ ofReal_norm (Z i ω)
      _ = eLpNorm (Z i) 1 μ := (eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable).symm
      _ ≤ eLpNorm (Z i) (ENNReal.ofReal q) μ := eLpNorm_le_eLpNorm_of_exponent_le hq1
  rw [show (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) = Z i + -(fun _ : Ω ↦ ∫ ω', Z i ω' ∂μ) from
    funext fun _ ↦ sub_eq_add_neg _ _]
  refine (eLpNorm_add_le hq1).trans ?_
  rw [eLpNorm_neg, two_mul]
  exact add_le_add le_rfl hmean_enn

private lemma discMomentBound_centered_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) q ≤ 2 * discMomentBound μ Z q := by
  have hfin : discMomentBoundENN μ Z q ≠ ⊤ := (isDiscMBounded_iff.mp hZ.mBounded q hq).ne
  have h_enn : discMomentBoundENN μ (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) q ≤
      2 * discMomentBoundENN μ Z q := by
    rw [discMomentBoundENN_def]
    refine iSup_le fun i ↦ (eLpNorm_centered_le hZ hq i).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [discMomentBoundENN_def]
    exact le_iSup (fun r : ℕ ↦ eLpNorm (Z r) (ENNReal.ofReal q) μ) i
  rw [discMomentBound_def, discMomentBound_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) h_enn).trans_eq
    (by rw [ENNReal.toReal_mul]; simp)

private lemma discMixingCoeff_centered_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) (q : ℝ) (ℓ : ℕ) :
    discMixingCoeff μ ℱplus (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) q ℓ =
      discMixingCoeff μ ℱplus Z q ℓ := by
  rw [discMixingCoeff_def, discMixingCoeff_def, discMixingCoeffENN_def, discMixingCoeffENN_def]
  refine congrArg ENNReal.toReal (iSup_congr fun i ↦ ?_)
  let c : E := ∫ ω', Z i.1 ω' ∂μ
  have hsub_ae : (fun ω ↦ (Z i.1 ω - c) -
        (μ[fun ω' ↦ Z i.1 ω' - c | ℱplus (i.1 - ℓ)]) ω) =ᵐ[μ]
      fun ω ↦ Z i.1 ω - (μ[Z i.1 | ℱplus (i.1 - ℓ)]) ω := by
    have hconst : μ[fun _ : Ω ↦ c | ℱplus (i.1 - ℓ)] = fun _ ↦ c :=
      condExp_const (hZ.pastFuture.le_future (i.1 - ℓ)) c
    have hce_sub := condExp_sub (isDiscLMixing_integrable hZ i.1) (integrable_const c)
      (ℱplus (i.1 - ℓ))
    have heq_f : (fun ω' ↦ Z i.1 ω' - c) = Z i.1 - fun _ : Ω ↦ c := rfl
    rw [heq_f]
    filter_upwards [hce_sub] with ω hω
    rw [hω, Pi.sub_apply, hconst]
    abel
  exact eLpNorm_congr_ae hsub_ae

private lemma isDiscLMixing_centered {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) :
    IsDiscLMixing μ ℱ ℱplus (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) where
  pastFuture := hZ.pastFuture
  adapted i := (hZ.adapted i).sub stronglyMeasurable_const
  mBounded := isDiscMBounded_iff.mpr fun q hq ↦ by
    have hfin := isDiscMBounded_iff.mp hZ.mBounded q hq
    rw [discMomentBoundENN_def]
    refine (iSup_le fun i ↦ (eLpNorm_centered_le hZ hq i).trans ?_).trans_lt
      (ENNReal.mul_lt_top (ENNReal.ofNat_lt_top (n := 2)) hfin)
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [discMomentBoundENN_def]
    exact le_iSup (fun r : ℕ ↦ eLpNorm (Z r) (ENNReal.ofReal q) μ) i
  gammaSummable q hq := by
    rw [show discMixingCoeff μ ℱplus (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) q =
        discMixingCoeff μ ℱplus Z q from funext (discMixingCoeff_centered_eq hZ q)]
    exact hZ.gammaSummable q hq

private lemma discMixingSum_centered_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : IsDiscLMixing μ ℱ ℱplus Z) (q : ℝ) :
    discMixingSum μ ℱplus (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) q =
      discMixingSum μ ℱplus Z q := by
  rw [discMixingSum_def, discMixingSum_def]
  exact tsum_congr (discMixingCoeff_centered_eq hZ q)

private noncomputable def coordCLM (n : ℕ) (p : Fin n × Fin n) :
    EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r v ↦ by simp [Complex.real_smul] }

private lemma coordCLM_apply (n : ℕ) (p : Fin n × Fin n)
    (v : EuclideanSpace ℂ (Fin n × Fin n)) : coordCLM n p v = v p := rfl

private lemma matrixFrobeniusEquiv_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : Integrable (fun ω ↦ matrixFrobeniusEquiv n (A ω)) μ) :
    ∫ ω, matrixFrobeniusEquiv n (A ω) ∂μ =
      matrixFrobeniusEquiv n (Matrix.of fun a b ↦ ∫ ω, A ω a b ∂μ) := by
  ext ⟨a, b⟩
  rw [matrixFrobeniusEquiv_apply, Matrix.of_apply, ← coordCLM_apply n (a, b),
    ← (coordCLM n (a, b)).integral_comp_comm hA]
  simp [coordCLM_apply]

private lemma matrixFrobeniusEquiv_spectralEstimator_sub_mean_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {n M K k : ℕ}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (w : Fin M → ℂ)
    (hZ : IsDiscLMixing μ ℱ ℱplus (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω))) :
    let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) :=
      fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    (fun ω ↦ matrixFrobeniusEquiv n (spectralEstimator y M K w k ω - expEst)) =
      fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • (Z i ω - ∫ ω', Z i ω' ∂μ) := by
  intro Z expEst
  have hZ_int : ∀ i : ℕ, Integrable (Z i) μ := fun i ↦ isDiscLMixing_integrable hZ i
  have hF_eq : (fun ω ↦ matrixFrobeniusEquiv n (spectralEstimator y M K w k ω)) =
      fun ω ↦ ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k, Z i ω := by
    ext ω ⟨a, b⟩
    simp only [matrixFrobeniusEquiv_apply, spectralEstimator_def, Matrix.smul_apply,
      Matrix.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Z]
  have hF_int : Integrable (fun ω ↦ matrixFrobeniusEquiv n (spectralEstimator y M K w k ω)) μ := by
    rw [hF_eq]
    exact (integrable_finsetSum (Finset.range k) fun i _ ↦ hZ_int i).smul ((k : ℂ)⁻¹)
  have hmean_eq : matrixFrobeniusEquiv n expEst =
      ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k, ∫ ω', Z i ω' ∂μ := by
    calc matrixFrobeniusEquiv n expEst
        = ∫ ω, matrixFrobeniusEquiv n (spectralEstimator y M K w k ω) ∂μ :=
          (matrixFrobeniusEquiv_integral_eq hF_int).symm
      _ = ∫ ω, ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k, Z i ω ∂μ := by rw [hF_eq]
      _ = ((k : ℂ)⁻¹) • ∫ ω, ∑ i ∈ Finset.range k, Z i ω ∂μ := integral_smul _ _
      _ = ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k, ∫ ω', Z i ω' ∂μ := by
          rw [integral_finsetSum (Finset.range k) fun i _ ↦ hZ_int i]
  funext ω
  have hFω := congrFun hF_eq ω
  rw [map_sub, hFω, hmean_eq, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Fin.sum_univ_eq_sum_range]

end CenteredMixing

/-! ### Section 3: Main $L^q$ convergence theorems -/

section MainTheorem

private lemma one_le_logb_two_logb_two {k : ℕ} (hk : 4 ≤ k) :
    1 ≤ Real.logb 2 (Real.logb 2 k) := by
  have hk_real : (2 : ℝ) ^ (2 : ℕ) ≤ k := by
    norm_num
    exact_mod_cast hk
  have h_inner : 2 ≤ Real.logb 2 k := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
      _ ≤ Real.logb 2 k := Real.logb_le_logb_of_le one_lt_two (by positivity) hk_real
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (Real.logb 2 k) := Real.logb_le_logb_of_le one_lt_two (by positivity) h_inner

private lemma repairedBq_nonneg (M K : ℕ) (q M4q G4q : ℝ) :
    0 ≤ repairedBq M K q M4q G4q := by
  rw [repairedBq_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Sharp centered $L^{2q}$ convergence bound for `iterSpectralEstimator` with rate `b_q / √k`,
requiring no second-order stationarity. -/
theorem theorem_main_centered_sharp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ (2 * q) (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) /
        Real.sqrt k := by
  intro expEst
  let 𝒢 : ℕ → MeasurableSpace Ω := fun i ↦ ℱ (i * K + (M - 1))
  let 𝒢plus : ℕ → MeasurableSpace Ω := fun i ↦ ℱplus (i * K + (M - 1))
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) :=
    fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
  let Zc : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hZc_mix := isDiscLMixing_centered hZ_mix
  have hZc_zero := isZeroMeanDisc_centered hZ_mix
  have hest_eq : (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) =
      fun ω ↦ spectralEstimator y M K w k ω - expEst := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  have hnorm_eq : lpNorm μ (2 * q) (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) =
      lpNorm μ (2 * q) (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) := by
    rw [hest_eq, lpNorm_def, lpNorm_def]
    have hpt : (fun ω ↦ matrixFrobeniusEquiv n (spectralEstimator y M K w k ω - expEst)) =
        fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω :=
      matrixFrobeniusEquiv_spectralEstimator_sub_mean_eq w hZ_mix
    have hsm : AEStronglyMeasurable (fun ω ↦ spectralEstimator y M K w k ω - expEst) μ := by
      have hsum_sm : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) μ :=
        (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin k)) fun i _ ↦
          ((hZc_mix.adapted i.1).mono (hZc_mix.pastFuture.le_past i.1)).const_smul
            ((k : ℂ)⁻¹)).aestronglyMeasurable
      have hpre := (matrixFrobeniusEquiv n).symm.continuous.comp_aestronglyMeasurable hsum_sm
      refine hpre.congr (Eventually.of_forall fun ω ↦ ?_)
      have hω := congrFun hpt ω
      dsimp only
      rw [← hω, LinearIsometryEquiv.symm_apply_apply]
    have hsm_vec : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) μ := by
      rw [← hpt]
      exact (matrixFrobeniusEquiv n).continuous.comp_aestronglyMeasurable hsm
    congr 1
    exact eLpNorm_congr_norm_ae hsm hsm_vec (Eventually.of_forall fun ω ↦ by
      have hω := congrFun hpt ω
      rw [← hω, (matrixFrobeniusEquiv n).norm_map])
  have hcor := cor_sum_sharp hZc_mix hZc_zero (fun _ : Fin k ↦ ((k : ℂ)⁻¹)) hq
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hu_sum : Real.sqrt (∑ _i : Fin k, ‖((k : ℂ)⁻¹)‖ ^ 2) = (Real.sqrt k)⁻¹ := by
    simp only [norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow]
    rw [show (k : ℝ) * ((k : ℝ) ^ 2)⁻¹ = (k : ℝ)⁻¹ by field_simp [hk_pos.ne'], Real.sqrt_inv]
  have h2q : 1 ≤ 2 * q := by linarith
  have hM_bound : discMomentBound μ Zc (2 * q) ≤
      16 * (4 * q - 1) * discMomentBound μ y (4 * q) * discMixingSum μ ℱplus y (4 * q) := by
    have h1 := discMomentBound_centered_le hZ_mix h2q
    have h2 := prop_mixingMatrices_momentBound hy hzero hK hw h2q
    have h22 : 2 * (2 * q) = 4 * q := by ring
    rw [h22] at h2
    linarith
  have hG_bound : discMixingSum μ 𝒢plus Zc (2 * q) ≤
      12 * Real.sqrt (2 * (4 * q - 1) *
          discMomentBound μ y (4 * q) * discMixingSum μ ℱplus y (4 * q)) *
        (4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
            Real.sqrt (2 * (4 * q - 1) *
              discMomentBound μ y (4 * q) * discMixingSum μ ℱplus y (4 * q)) +
          ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y (4 * q)) := by
    rw [discMixingSum_centered_eq hZ_mix (2 * q)]
    have h2 := prop_mixingMatrices_mixingSum_repaired hy hzero hK hw h2q
    have h22 : 2 * (2 * q) = 4 * q := by ring
    simpa only [h22] using h2
  have h2q1_nn : 0 ≤ 2 * q - 1 := by linarith
  have hM_nn := discMomentBound_nonneg μ Zc (2 * q)
  have hG_nn := discMixingSum_nonneg μ 𝒢plus Zc (2 * q)
  have hMy_nn := discMomentBound_nonneg μ y (4 * q)
  have hGy_nn := discMixingSum_nonneg μ ℱplus y (4 * q)
  let M4q := discMomentBound μ y (4 * q)
  let G4q := discMixingSum μ ℱplus y (4 * q)
  let W : ℝ := 4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
      Real.sqrt (2 * (4 * q - 1) * M4q * G4q) +
    ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * G4q
  have h4q1 : 0 ≤ 4 * q - 1 := by linarith
  have hW_nn : 0 ≤ W := by
    dsimp [W]
    positivity
  have hprod_rad : (2 * q - 1) * discMomentBound μ Zc (2 * q) * discMixingSum μ 𝒢plus Zc (2 * q) ≤
      64 * (3 * (2 * q - 1) * (4 * q - 1)) *
        (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) * W) := by
    have hM' : (2 * q - 1) * discMomentBound μ Zc (2 * q) ≤
        (2 * q - 1) * (16 * (4 * q - 1) * M4q * G4q) :=
      mul_le_mul_of_nonneg_left hM_bound h2q1_nn
    have h_rhs :
        ((2 * q - 1) * (16 * (4 * q - 1) * M4q * G4q)) *
          (12 * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) * W) =
        64 * (3 * (2 * q - 1) * (4 * q - 1)) *
          (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) * W) := by ring
    exact (mul_le_mul hM' hG_bound hG_nn (by positivity)).trans_eq h_rhs
  have hpref_le : 2 * Real.sqrt ((2 * q - 1) * discMomentBound μ Zc (2 * q) *
      discMixingSum μ 𝒢plus Zc (2 * q)) ≤ repairedBq M K q M4q G4q := by
    calc 2 * Real.sqrt ((2 * q - 1) * discMomentBound μ Zc (2 * q) *
          discMixingSum μ 𝒢plus Zc (2 * q))
        ≤ 2 * Real.sqrt (64 * (3 * (2 * q - 1) * (4 * q - 1)) *
            (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) * W)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_rad) zero_le_two
      _ = 2 * (Real.sqrt (64 * (3 * (2 * q - 1) * (4 * q - 1))) *
            Real.sqrt (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) * W)) := by
          rw [Real.sqrt_mul (by positivity)]
      _ = 2 * ((8 * Real.sqrt (3 * (2 * q - 1) * (4 * q - 1))) *
            Real.sqrt (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) * W)) := by
          rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ = repairedBq M K q M4q G4q := by
          rw [repairedBq_def]; dsimp [M4q, G4q, W]; ring
  rw [hu_sum] at hcor
  rw [hnorm_eq]
  refine hcor.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hpref_le (inv_nonneg.mpr (Real.sqrt_nonneg k))

/-- Centered $L^q$ convergence bound for `iterSpectralEstimator` at rate `log₂(log₂ k) / √k`
for `k ≥ 4`, requiring no second-order stationarity. -/
theorem theorem_main_centered {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  intro expEst
  have hsharp := theorem_main_centered_sharp (by omega : 1 ≤ k) hK hy hzero hw hq
  dsimp only at hsharp
  have hlp_le : lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      lpNorm μ (2 * q) (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) := by
    have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
    have hZc_mix := isDiscLMixing_centered hZ_mix
    have hpt := matrixFrobeniusEquiv_spectralEstimator_sub_mean_eq (k := k) w hZ_mix
    have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) •
        (matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) -
          ∫ ω', matrixFrobeniusEquiv n (spectralMatrix y M K w i ω') ∂μ))
        (ENNReal.ofReal (2 * q)) μ := by
      refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
      have hi_mem : MemLp (fun ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) -
          ∫ ω', matrixFrobeniusEquiv n (spectralMatrix y M K w i ω') ∂μ)
          (ENNReal.ofReal (2 * q)) μ := by
        rw [memLp_iff]
        refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hZc_mix.mBounded (2 * q) (by linarith))
        rw [discMomentBoundENN_def]
        exact le_iSup (fun r : ℕ ↦ eLpNorm
          (fun ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w r ω) -
            ∫ ω', matrixFrobeniusEquiv n (spectralMatrix y M K w r ω') ∂μ)
          (ENNReal.ofReal (2 * q)) μ) i.1
      exact hi_mem.const_smul ((k : ℂ)⁻¹)
    have hest : (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) =
        fun ω ↦ spectralEstimator y M K w k ω - expEst := by
      ext ω a b
      rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
    have hsm : AEStronglyMeasurable (fun ω ↦ spectralEstimator y M K w k ω - expEst) μ := by
      have hpre := (matrixFrobeniusEquiv n).symm.continuous.comp_aestronglyMeasurable
        hsum_mem.aestronglyMeasurable
      refine hpre.congr (Eventually.of_forall fun ω ↦ ?_)
      have hω := congrFun hpt ω
      dsimp only at hω ⊢
      rw [← hω, LinearIsometryEquiv.symm_apply_apply]
    have hsm_vec : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) •
        (matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) -
          ∫ ω', matrixFrobeniusEquiv n (spectralMatrix y M K w i ω') ∂μ)) μ :=
      hsum_mem.aestronglyMeasurable
    have hel_eq : eLpNorm (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
        (ENNReal.ofReal (2 * q)) μ =
        eLpNorm (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) •
          (matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) -
            ∫ ω', matrixFrobeniusEquiv n (spectralMatrix y M K w i ω') ∂μ))
          (ENNReal.ofReal (2 * q)) μ := by
      rw [hest]
      exact eLpNorm_congr_norm_ae hsm hsm_vec (Eventually.of_forall fun ω ↦ by
        have hω := congrFun hpt ω
        dsimp only at hω ⊢
        rw [← hω, (matrixFrobeniusEquiv n).norm_map])
    have hne_top : eLpNorm (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
        (ENNReal.ofReal (2 * q)) μ ≠ ⊤ := by
      rw [hel_eq]
      exact hsum_mem.eLpNorm_lt_top.ne
    rw [lpNorm_def, lpNorm_def]
    exact ENNReal.toReal_mono hne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hlog := one_le_logb_two_logb_two hk
  have hbq_nn := repairedBq_nonneg M K q (discMomentBound μ y (4 * q))
    (discMixingSum μ ℱplus y (4 * q))
  have hsqrt_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  calc lpNorm μ q (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
      ≤ lpNorm μ (2 * q) (fun ω ↦
          iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) := hlp_le
    _ ≤ repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) /
          Real.sqrt k := hsharp
    _ = repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
          (1 / Real.sqrt k) := by ring
    _ ≤ repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
          (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by gcongr

private lemma expEst_eq_barZ_of_stationary {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 1 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (hK : 1 ≤ K)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) :
    (Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ) =
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ := by
  have hy_int2 : ∀ r : ℕ, MemLp (y r) 2 μ := fun r ↦ by
    have hlt : eLpNorm (y r) (ENNReal.ofReal 2) μ < ⊤ := by
      refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hy.mBounded 2 one_le_two)
      rw [discMomentBoundENN_def]
      exact le_iSup (fun s : ℕ ↦ eLpNorm (y s) (ENNReal.ofReal 2) μ) r
    rw [memLp_iff]
    simpa using hlt
  have hy_prod : ∀ i j a b, Integrable (fun ω ↦ y i ω a * y j ω b) μ := fun i j a b ↦ by
    have hci : MemLp (fun ω ↦ y i ω a) 2 μ := by
      have hsm : StronglyMeasurable (fun ω ↦ y i ω a) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).comp_stronglyMeasurable
          ((hy.adapted i).mono (hy.pastFuture.le_past i))
      exact (hy_int2 i).norm.mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa using PiLp.norm_apply_le (y i ω) a)
    have hcj : MemLp (fun ω ↦ y j ω b) 2 μ := by
      have hsm : StronglyMeasurable (fun ω ↦ y j ω b) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) b).comp_stronglyMeasurable
          ((hy.adapted j).mono (hy.pastFuture.le_past j))
      exact (hy_int2 j).norm.mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa using PiLp.norm_apply_le (y j ω) b)
    exact hci.integrable_mul hcj
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hZ_int : ∀ i : ℕ, ∀ a b : Fin n,
      Integrable (fun ω ↦ spectralMatrix y M K w i ω a b) μ := fun i a b ↦ by
    have hint := isDiscLMixing_integrable hZ_mix i
    refine ((coordCLM n (a, b)).integrable_comp hint).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [coordCLM_apply, matrixFrobeniusEquiv_apply]
  ext a b
  simp only [Matrix.of_apply, spectralEstimator_def, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum (Finset.range k) fun i _ ↦ hZ_int i a b]
  have hterm : ∀ i ∈ Finset.range k,
      ∫ ω, spectralMatrix y M K w i ω a b ∂μ =
        ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ := fun i _ ↦ by
    have h := congrFun (congrFun (hstat.integral_spectralMatrix_eq_zero hy_prod M K w i) a) b
    simpa only [Matrix.of_apply] using h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_mul_cancel₀ hkC, one_mul]

/-- Repaired main $L^q$ convergence theorem for `iterSpectralEstimator`
against `barZ = 𝔼[z₀]` under second-order stationarity. -/
theorem theorem_main {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - barZ) ≤
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  intro barZ
  have hbar : barZ = Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ :=
    (expEst_eq_barZ_of_stationary (by omega) hy hzero hstat hK hw).symm
  rw [hbar]
  exact theorem_main_centered hk hK hy hzero hw hq

/-- Batch-form equivalent of `theorem_main` for `spectralEstimator`. -/
theorem theorem_main_batch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦ spectralEstimator y M K w k ω - barZ) ≤
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  have heq : (fun ω ↦ spectralEstimator y M K w k ω) =
      fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  simpa only [heq] using theorem_main hk hK hy hzero hstat hw hq

/-- Bartlett specialization (`K = M ≥ 1`, `w = bartlettFourierWeight M s`) of `theorem_main`,
exhibiting an explicit window-length-independent constant (`main.tex:1016`). -/
theorem theorem_main_bartlett {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M k : ℕ} (hM : 1 ≤ M) (hk : 4 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (s : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    let w := bartlettFourierWeight M s
    let M4q := discMomentBound μ y (4 * q)
    let G4q := discMixingSum μ ℱplus y (4 * q)
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M M w 0 ω a b ∂μ
    let bBartlett : ℝ := 16 * Real.sqrt (3 * (2 * q - 1) * (4 * q - 1)) *
      Real.sqrt (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) *
        (4 * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) + G4q))
    lpNorm μ q (fun ω ↦ spectralEstimator y M M w k ω - barZ) ≤
      bBartlett * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  intro w M4q G4q barZ bBartlett
  have hmain := theorem_main_batch hk hM hy hzero hstat (sum_norm_sq_bartlettFourierWeight hM s) hq
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hceil1_nat : Nat.ceil (((M : ℝ) - 1) / M) ≤ 1 :=
    Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_one hMpos]; linarith)
  have hceil1 : ((Nat.ceil (((M : ℝ) - 1) / M) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hceil1_nat
  have hceil2 : ((Nat.ceil ((M : ℝ) / M) : ℕ) : ℝ) = 1 := by
    rw [div_self hMpos.ne', Nat.ceil_one, Nat.cast_one]
  have hM4q_nn : 0 ≤ M4q := discMomentBound_nonneg _ _ _
  have hG4q_nn : 0 ≤ G4q := discMixingSum_nonneg _ _ _ _
  have hbq_le : repairedBq M M q M4q G4q ≤ bBartlett := by
    rw [repairedBq_def, hceil2, one_mul]
    dsimp only [bBartlett]
    have h3 : 0 ≤ 3 * (2 * q - 1) * (4 * q - 1) := by
      have : 0 ≤ 2 * q - 1 := by linarith
      have : 0 ≤ 4 * q - 1 := by linarith
      positivity
    have h4c : 4 * ((Nat.ceil (((M : ℝ) - 1) / M) : ℕ) : ℝ) ≤ 4 := by linarith
    gcongr
  have hlog_nn : 0 ≤ Real.logb 2 (Real.logb 2 k) / Real.sqrt k :=
    div_nonneg (zero_le_one.trans (one_le_logb_two_logb_two hk)) (Real.sqrt_nonneg k)
  exact hmain.trans (mul_le_mul_of_nonneg_right hbq_le hlog_nn)

/-- Welch specialization (`w = welchFourierWeight v s` for nonzero `v : Fin M → ℝ`) of
`theorem_main`. -/
theorem theorem_main_welch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) {v : Fin M → ℝ} (hv : v ≠ 0) (s : ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    let w := welchFourierWeight v s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦ spectralEstimator y M K w k ω - barZ) ≤
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) :=
  theorem_main_batch hk hK hy hzero hstat (sum_norm_sq_welchFourierWeight hv s) hq

end MainTheorem

/-! ### Section 4: Literal `arXiv:2410.02951v2` (`paperBq`) convergence bounds -/

section PaperBqMainTheorem

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  have hmul : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma sqrt_add_ge_div_sqrt_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 / Real.sqrt 2) * (Real.sqrt u + Real.sqrt v) ≤ Real.sqrt (u + v) := by
  have hsq : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 2 * (u + v) := by
    have hdiff : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hle : Real.sqrt u + Real.sqrt v ≤ Real.sqrt 2 * Real.sqrt (u + v) := by
    calc Real.sqrt u + Real.sqrt v
        = Real.sqrt ((Real.sqrt u + Real.sqrt v) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))).symm
      _ ≤ Real.sqrt (2 * (u + v)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Real.sqrt (u + v) := Real.sqrt_mul zero_le_two _
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [one_div, inv_mul_le_iff₀ hs2]
  exact hle

private lemma lpNorm_iterEstimator_sub_expEst_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n M K k : ℕ} (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) (p : ℝ) :
    let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) :=
      fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
    let Zc : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ p (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) =
      lpNorm μ p (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) := by
  intro Z Zc expEst
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hZc_mix := isDiscLMixing_centered hZ_mix
  have hest_eq : (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) =
      fun ω ↦ spectralEstimator y M K w k ω - expEst := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  have hpt : (fun ω ↦ matrixFrobeniusEquiv n (spectralEstimator y M K w k ω - expEst)) =
      fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω :=
    matrixFrobeniusEquiv_spectralEstimator_sub_mean_eq w hZ_mix
  have hsm : AEStronglyMeasurable (fun ω ↦ spectralEstimator y M K w k ω - expEst) μ := by
    have hsum_sm : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) μ :=
      (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin k)) fun i _ ↦
        ((hZc_mix.adapted i.1).mono (hZc_mix.pastFuture.le_past i.1)).const_smul
          ((k : ℂ)⁻¹)).aestronglyMeasurable
    have hpre := (matrixFrobeniusEquiv n).symm.continuous.comp_aestronglyMeasurable hsum_sm
    refine hpre.congr (Eventually.of_forall fun ω ↦ ?_)
    have hω := congrFun hpt ω
    dsimp only
    rw [← hω, LinearIsometryEquiv.symm_apply_apply]
  have hsm_vec : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) μ := by
    rw [← hpt]
    exact (matrixFrobeniusEquiv n).continuous.comp_aestronglyMeasurable hsm
  rw [hest_eq, lpNorm_def, lpNorm_def]
  congr 1
  exact eLpNorm_congr_norm_ae hsm hsm_vec (Eventually.of_forall fun ω ↦ by
    have hω := congrFun hpt ω
    rw [← hω, (matrixFrobeniusEquiv n).norm_map])

private lemma lpNorm_iterEstimator_sub_expEst_le_two_mul {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n M K k : ℕ} (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      lpNorm μ (2 * q) (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) := by
  intro expEst
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hZc_mix := isDiscLMixing_centered hZ_mix
  let Zc : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun i ω ↦
    matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) -
      ∫ ω', matrixFrobeniusEquiv n (spectralMatrix y M K w i ω') ∂μ
  have hpt := matrixFrobeniusEquiv_spectralEstimator_sub_mean_eq (k := k) w hZ_mix
  have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω)
      (ENNReal.ofReal (2 * q)) μ := by
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    have hi_mem : MemLp (Zc i.1) (ENNReal.ofReal (2 * q)) μ := by
      rw [memLp_iff]
      refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hZc_mix.mBounded (2 * q) (by linarith))
      rw [discMomentBoundENN_def]
      exact le_iSup (fun r : ℕ ↦ eLpNorm (Zc r) (ENNReal.ofReal (2 * q)) μ) i.1
    exact hi_mem.const_smul ((k : ℂ)⁻¹)
  have hest : (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) =
      fun ω ↦ spectralEstimator y M K w k ω - expEst := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  have hsm : AEStronglyMeasurable (fun ω ↦ spectralEstimator y M K w k ω - expEst) μ := by
    have hpre := (matrixFrobeniusEquiv n).symm.continuous.comp_aestronglyMeasurable
      hsum_mem.aestronglyMeasurable
    refine hpre.congr (Eventually.of_forall fun ω ↦ ?_)
    have hω := congrFun hpt ω
    dsimp only at hω ⊢
    rw [← hω, LinearIsometryEquiv.symm_apply_apply]
  have hel_eq : eLpNorm (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
      (ENNReal.ofReal (2 * q)) μ =
      eLpNorm (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) (ENNReal.ofReal (2 * q)) μ := by
    rw [hest]
    exact eLpNorm_congr_norm_ae hsm hsum_mem.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      have hω := congrFun hpt ω
      dsimp only at hω ⊢
      rw [← hω, (matrixFrobeniusEquiv n).norm_map])
  have hne_top : eLpNorm (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
      (ENNReal.ofReal (2 * q)) μ ≠ ⊤ := by
    rw [hel_eq]
    exact hsum_mem.eLpNorm_lt_top.ne
  rw [lpNorm_def, lpNorm_def]
  exact ENNReal.toReal_mono hne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith)))

private lemma centered_lpNorm_two_mul_tail_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
    let M4q := discMomentBound μ y (4 * q)
    let G4q := discMixingSum μ ℱplus y (4 * q)
    let X := (4 * q - 1) * M4q * G4q
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ (2 * q) (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      2 * Real.sqrt ((2 * q - 1) * (16 * X) *
        (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X)) / Real.sqrt k := by
  intro L₀ M4q G4q X expEst
  let 𝒢plus : ℕ → MeasurableSpace Ω := fun i ↦ ℱplus (i * K + (M - 1))
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) :=
    fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
  let Zc : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ
  let ŷ := spectralVec y M K w
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hZc_mix := isDiscLMixing_centered hZ_mix
  have hZc_zero := isZeroMeanDisc_centered hZ_mix
  have hnorm_eq := lpNorm_iterEstimator_sub_expEst_eq (k := k) hK hy hzero hw (2 * q)
  have hcor := cor_sum_sharp hZc_mix hZc_zero (fun _ : Fin k ↦ ((k : ℂ)⁻¹)) hq
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hu_sum : Real.sqrt (∑ _i : Fin k, ‖((k : ℂ)⁻¹)‖ ^ 2) = (Real.sqrt k)⁻¹ := by
    simp only [norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow]
    rw [show (k : ℝ) * ((k : ℝ) ^ 2)⁻¹ = (k : ℝ)⁻¹ by field_simp [hk_pos.ne'], Real.sqrt_inv]
  have h2q : 1 ≤ 2 * q := by linarith
  have hM_bound : discMomentBound μ Zc (2 * q) ≤ 16 * X := by
    have h1 := discMomentBound_centered_le hZ_mix h2q
    have h2 := prop_mixingMatrices_momentBound hy hzero hK hw h2q
    have h22 : 2 * (2 * q) = 4 * q := by ring
    rw [h22] at h2
    dsimp only [X, M4q, G4q]
    linarith
  have hMy_nn : 0 ≤ M4q := discMomentBound_nonneg _ _ _
  have hGy_nn : 0 ≤ G4q := discMixingSum_nonneg _ _ _ _
  have hŷ_bd := lem_transformMixing_momentBound hy hzero (K := K) hw (by linarith : 1 ≤ 4 * q)
  rw [max_eq_left (by linarith : 2 ≤ 4 * q)] at hŷ_bd
  have hŷ_sq : discMomentBound μ ŷ (4 * q) ^ 2 ≤ 8 * X := by
    refine (pow_le_pow_left₀ (discMomentBound_nonneg _ _ _) hŷ_bd 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith) hMy_nn) hGy_nn)]
    dsimp only [X, M4q, G4q]; ring
  have htail_bd : 12 * ((M : ℝ) / K) * M4q * G4q ≤ 4 * ((M : ℝ) / K) * X := by
    have hq3 : (3 : ℝ) ≤ 4 * q - 1 := by linarith
    have hMK_nn : 0 ≤ (M : ℝ) / K := by positivity
    calc 12 * ((M : ℝ) / K) * M4q * G4q
        = 4 * ((M : ℝ) / K) * (3 * M4q * G4q) := by ring
      _ ≤ 4 * ((M : ℝ) / K) * ((4 * q - 1) * M4q * G4q) := by gcongr
      _ = 4 * ((M : ℝ) / K) * X := by rfl
  have hG_bound : discMixingSum μ 𝒢plus Zc (2 * q) ≤
      16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X := by
    rw [discMixingSum_centered_eq hZ_mix (2 * q)]
    have htail := prop_mixingMatrices_mixingSum_tail hy hzero hK hw h2q
    have h22 : 2 * (2 * q) = 4 * q := by ring
    simp only [h22] at htail
    calc discMixingSum μ 𝒢plus Z (2 * q)
        ≤ 2 * (1 + (L₀ : ℝ)) * discMomentBound μ ŷ (4 * q) ^ 2 +
            12 * ((M : ℝ) / K) * M4q * G4q := by
          refine htail.trans_eq ?_; ring
      _ ≤ 2 * (1 + (L₀ : ℝ)) * (8 * X) + 4 * ((M : ℝ) / K) * X :=
          add_le_add (mul_le_mul_of_nonneg_left hŷ_sq (by positivity)) htail_bd
      _ = 16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X := by ring
  have h2q1_nn : 0 ≤ 2 * q - 1 := by linarith
  have hG_nn := discMixingSum_nonneg μ 𝒢plus Zc (2 * q)
  have hrad : (2 * q - 1) * discMomentBound μ Zc (2 * q) * discMixingSum μ 𝒢plus Zc (2 * q) ≤
      (2 * q - 1) * (16 * X) * (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hM_bound h2q1_nn) hG_bound hG_nn
      (mul_nonneg h2q1_nn (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by linarith) hMy_nn) hGy_nn)))
  rw [hu_sum] at hcor
  rw [hnorm_eq]
  refine hcor.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) zero_le_two)
    (inv_nonneg.mpr (Real.sqrt_nonneg k))

private lemma paperBq_u_part_eq {a c X : ℝ} (hc : 0 ≤ c) (hX : 0 < X) :
    3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * a) * X ^ ((3 : ℝ) / 4) *
        Real.sqrt (4 * c * Real.sqrt (2 * X)) =
      384 * Real.sqrt 6 * Real.sqrt a * Real.sqrt c * X := by
  have hsqrt_3a : Real.sqrt (3 * a) = Real.sqrt 3 * Real.sqrt a := Real.sqrt_mul (by norm_num) a
  have hsqrt_2X : Real.sqrt (Real.sqrt (2 * X)) = (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = 1 / 4 by norm_num, Real.mul_rpow zero_le_two hX.le]
  have hsqrt_u : Real.sqrt (4 * c * Real.sqrt (2 * X)) =
      2 * Real.sqrt c * (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, hsqrt_2X]
    ring
  have h2pow : (2 : ℝ) ^ ((25 : ℝ) / 4) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) = 128 * Real.sqrt 2 := by
    calc (2 : ℝ) ^ ((25 : ℝ) / 4) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 4)
        = (2 : ℝ) ^ ((25 : ℝ) / 4) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((25 : ℝ) / 4 + 1 + 1 / 4) := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
      _ = (2 : ℝ) ^ ((7 : ℝ) + 1 / 2) := by norm_num
      _ = (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add zero_lt_two _ _
      _ = 128 * Real.sqrt 2 := by
          rw [← Real.sqrt_eq_rpow, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
  have hXpow : X ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) = X := by
    rw [← Real.rpow_add hX]
    norm_num
  calc 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * a) * X ^ ((3 : ℝ) / 4) *
        Real.sqrt (4 * c * Real.sqrt (2 * X))
      = 3 * ((2 : ℝ) ^ ((25 : ℝ) / 4) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
          Real.sqrt 3 * Real.sqrt a * Real.sqrt c * (X ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4)) := by
        rw [hsqrt_3a, hsqrt_u]; ring
    _ = 3 * (128 * Real.sqrt 2) * Real.sqrt 3 * Real.sqrt a * Real.sqrt c * X := by
        rw [h2pow, hXpow]
    _ = 384 * (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt a * Real.sqrt c * X := by ring
    _ = 384 * Real.sqrt 6 * Real.sqrt a * Real.sqrt c * X := by
        rw [← Real.sqrt_mul zero_le_two]; norm_num

private lemma one_fourth_le_logb_div_sqrt {k : ℕ} (hk : 4 ≤ k) (hk_ub : k ≤ 96) :
    1 / 4 ≤ Real.logb 2 (Real.logb 2 k) / Real.sqrt k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  rcases le_or_gt k 16 with hk16 | hk16
  · have hlog : 1 ≤ Real.logb 2 (Real.logb 2 k) := one_le_logb_two_logb_two hk
    have hsqrt : Real.sqrt k ≤ 4 := by
      calc Real.sqrt k ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by exact_mod_cast hk16)
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [le_div_iff₀ hsqrt_pos]
    linarith
  · rcases le_or_gt k 64 with hk64 | hk64
    · have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ k := by
        have : 16 ≤ k := by omega
        norm_num
        exact_mod_cast this
      have h_inner : 4 ≤ Real.logb 2 k := by
        calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
          _ ≤ Real.logb 2 k := Real.logb_le_logb_of_le one_lt_two (by positivity) h16
      have hlog : 2 ≤ Real.logb 2 (Real.logb 2 k) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
          _ ≤ Real.logb 2 (Real.logb 2 k) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
      have hsqrt : Real.sqrt k ≤ 8 := by
        calc Real.sqrt k ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by exact_mod_cast hk64)
          _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [le_div_iff₀ hsqrt_pos]
      linarith
    · have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ k := by
        have : 64 ≤ k := by omega
        norm_num
        exact_mod_cast this
      have h_inner : 6 ≤ Real.logb 2 k := by
        calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
          _ ≤ Real.logb 2 k := Real.logb_le_logb_of_le one_lt_two (by positivity) h64
      have hpow52 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 6 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two]
        norm_num
      have hlog : 5 / 2 ≤ Real.logb 2 (Real.logb 2 k) := by
        calc (5 : ℝ) / 2 = Real.logb 2 ((2 : ℝ) ^ ((5 : ℝ) / 2)) := by
              rw [Real.logb_rpow zero_lt_two one_lt_two.ne']
          _ ≤ Real.logb 2 6 := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow52
          _ ≤ Real.logb 2 (Real.logb 2 k) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) h_inner
      have hsqrt : Real.sqrt k ≤ 10 := by
        calc Real.sqrt k ≤ Real.sqrt 100 :=
              Real.sqrt_le_sqrt (by exact_mod_cast hk_ub.trans (by norm_num))
          _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [le_div_iff₀ hsqrt_pos]
      linarith

/-- Sharp centered $L^{2q}$ convergence bound for `iterSpectralEstimator` with the literal
`arXiv:2410.02951v2` constant `paperBq / √k` in the overlapping Welch regime `1 ≤ K ≤ M`. -/
theorem theorem_main_centered_sharp_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ (2 * q) (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) /
        Real.sqrt k := by
  intro expEst
  let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
  let M4q := discMomentBound μ y (4 * q)
  let G4q := discMixingSum μ ℱplus y (4 * q)
  let X := (4 * q - 1) * M4q * G4q
  have hcore := centered_lpNorm_two_mul_tail_bound hk hK hy hzero hw hq
  dsimp only at hcore
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hMK_ge : (1 : ℝ) ≤ (M : ℝ) / K := (one_le_div hKpos).mpr (by exact_mod_cast hKM)
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hK.trans hKM
  have hL₀_lt : (L₀ : ℝ) < ((M : ℝ) - 1) / K + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hKpos.le)
  have hsub_le : ((M : ℝ) - 1) / K ≤ (M : ℝ) / K :=
    div_le_div_of_nonneg_right (by linarith) hKpos.le
  have h1L₀ : 1 + (L₀ : ℝ) ≤ 3 * ((M : ℝ) / K) := by linarith
  have hMy_nn : 0 ≤ M4q := discMomentBound_nonneg _ _ _
  have hGy_nn : 0 ≤ G4q := discMixingSum_nonneg _ _ _ _
  have hX_nn : 0 ≤ X := mul_nonneg (mul_nonneg (by linarith) hMy_nn) hGy_nn
  have h2q1_nn : 0 ≤ 2 * q - 1 := by linarith
  have hMK_nn : 0 ≤ (M : ℝ) / K := by positivity
  have hrad_le : (2 * q - 1) * (16 * X) * (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X) ≤
      (16 * 52) * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2 := by
    have hinner : 16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X ≤
        52 * ((M : ℝ) / K) * X := by
      calc 16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X
          ≤ 16 * (3 * ((M : ℝ) / K)) * X + 4 * ((M : ℝ) / K) * X := by gcongr
        _ = 52 * ((M : ℝ) / K) * X := by ring
    calc (2 * q - 1) * (16 * X) * (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X)
        ≤ (2 * q - 1) * (16 * X) * (52 * ((M : ℝ) / K) * X) := by gcongr
      _ = (16 * 52) * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2 := by ring
  have hlhs_le : 2 * Real.sqrt ((2 * q - 1) * (16 * X) *
        (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X)) ≤
      8 * Real.sqrt 52 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by
    calc 2 * Real.sqrt ((2 * q - 1) * (16 * X) *
          (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X))
        ≤ 2 * Real.sqrt ((16 * 52) * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2) := by gcongr
      _ = 2 * (Real.sqrt 16 * Real.sqrt 52 * Real.sqrt (2 * q - 1) *
            Real.sqrt ((M : ℝ) / K) * Real.sqrt (X ^ 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 8 * Real.sqrt 52 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hX_nn]
          ring
  have hpref_le : 8 * Real.sqrt 52 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X ≤
      paperBq M K q M4q G4q := by
    rcases eq_or_lt_of_le hX_nn with hX0 | hX_pos
    · rw [← hX0, mul_zero]
      exact paperBq_nonneg hq hMy_nn hGy_nn
    · have hconst : 8 * Real.sqrt 52 ≤ 384 * Real.sqrt 6 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hbq_lb : 384 * Real.sqrt 6 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X ≤
          paperBq M K q M4q G4q := by
        have h2X : 2 * (4 * q - 1) * M4q * G4q = 2 * X := by dsimp only [X]; ring
        have h32X : 32 * (4 * q - 1) * M4q * G4q = 32 * X := by dsimp only [X]; ring
        rw [paperBq_def, h2X, h32X]
        calc 384 * Real.sqrt 6 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X
            = 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) * X ^ ((3 : ℝ) / 4) *
                Real.sqrt (4 * ((M : ℝ) / K) * Real.sqrt (2 * X)) :=
              (paperBq_u_part_eq hMK_nn hX_pos).symm
          _ ≤ 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) * X ^ ((3 : ℝ) / 4) *
                Real.sqrt (4 * ((M : ℝ) / K) * Real.sqrt (2 * X) + 2 * G4q) := by gcongr; linarith
          _ ≤ 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) * X ^ ((3 : ℝ) / 4) *
                Real.sqrt (4 * ((M : ℝ) / K) * Real.sqrt (2 * X) + 2 * G4q) + 32 * X :=
              le_add_of_nonneg_right (mul_nonneg (by norm_num) hX_nn)
      calc 8 * Real.sqrt 52 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X
          ≤ 384 * Real.sqrt 6 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by gcongr
        _ ≤ paperBq M K q M4q G4q := hbq_lb
  exact hcore.trans (div_le_div_of_nonneg_right (hlhs_le.trans hpref_le) (Real.sqrt_nonneg k))

private lemma lpNorm_iterEstimator_paperBq_of_sharp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q)
    (hsharp : lpNorm μ (2 * q) (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k -
        Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) /
        Real.sqrt k) :
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k -
        Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  have hlp := lpNorm_iterEstimator_sub_expEst_le_two_mul (k := k) hK hy hzero hw hq
  have hlog := one_le_logb_two_logb_two hk
  have hbq_nn : 0 ≤ paperBq M K q (discMomentBound μ y (4 * q))
      (discMixingSum μ ℱplus y (4 * q)) :=
    paperBq_nonneg hq (discMomentBound_nonneg _ _ _) (discMixingSum_nonneg _ _ _ _)
  have hsqrt_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  calc lpNorm μ q (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k -
          Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ)
      ≤ lpNorm μ (2 * q) (fun ω ↦
          iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k -
            Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ) := hlp
    _ ≤ paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) /
          Real.sqrt k := hsharp
    _ = paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
          (1 / Real.sqrt k) := by ring
    _ ≤ paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
          (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by gcongr

/-- Centered $L^q$ convergence bound for `iterSpectralEstimator` with literal `paperBq` at rate
`log₂(log₂ k) / √k` in the overlapping Welch regime (`1 ≤ K ≤ M`, `4 ≤ k`). -/
theorem theorem_main_centered_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) :=
  lpNorm_iterEstimator_paperBq_of_sharp hk hK hy hzero hw hq
    (theorem_main_centered_sharp_paperBq (by omega : 1 ≤ k) hK hKM hy hzero hw hq)

/-- Literal `arXiv:2410.02951v2` main $L^q$ convergence theorem for
`iterSpectralEstimator` against `barZ = 𝔼[z₀]` in the overlapping Welch regime (`1 ≤ K ≤ M`). -/
theorem theorem_main_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - barZ) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  intro barZ
  have hbar : barZ = Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ :=
    (expEst_eq_barZ_of_stationary (by omega) hy hzero hstat hK hw).symm
  rw [hbar]
  exact theorem_main_centered_paperBq hk hK hKM hy hzero hw hq

/-- Batch-form equivalent of `theorem_main_paperBq` for `spectralEstimator` (`1 ≤ K ≤ M`). -/
theorem theorem_main_batch_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦ spectralEstimator y M K w k ω - barZ) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  have heq : (fun ω ↦ spectralEstimator y M K w k ω) =
      fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  simpa only [heq] using theorem_main_paperBq hk hK hKM hy hzero hstat hw hq

/-- Bartlett specialization (`K = M ≥ 1`, `w = bartlettFourierWeight M s`) of
`theorem_main_batch_paperBq` with the literal `arXiv:2410.02951v2` constant `paperBq M M`. -/
theorem theorem_main_bartlett_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M k : ℕ} (hM : 1 ≤ M) (hk : 4 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (s : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    let w := bartlettFourierWeight M s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M M w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦ spectralEstimator y M M w k ω - barZ) ≤
      paperBq M M q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) :=
  theorem_main_batch_paperBq hk hM le_rfl hy hzero hstat (sum_norm_sq_bartlettFourierWeight hM s) hq

/-- Overlapping Welch specialization (`1 ≤ K ≤ M`, `w = welchFourierWeight v s` for nonzero
`v : Fin M → ℝ`) of `theorem_main_batch_paperBq`. -/
theorem theorem_main_welch_overlap_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) {v : Fin M → ℝ} (hv : v ≠ 0) (s : ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    let w := welchFourierWeight v s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    lpNorm μ q (fun ω ↦ spectralEstimator y M K w k ω - barZ) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) :=
  theorem_main_batch_paperBq hk hK hKM hy hzero hstat (sum_norm_sq_welchFourierWeight hv s) hq

/-- Centered $L^q$ convergence bound for `iterSpectralEstimator` with literal `paperBq` for all
`K ≥ 1` (including `K > M`) whenever `1 ≤ q ≤ 1458` and `4 ≤ k`. -/
theorem theorem_main_centered_paperBq_of_q_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {q : ℝ} (hq : 1 ≤ q) (hq_ub : q ≤ 1458) :
    let expEst := Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  rcases le_or_gt K M with hKM | hMK
  · exact theorem_main_centered_paperBq hk hK hKM hy hzero hw hq
  · refine lpNorm_iterEstimator_paperBq_of_sharp hk hK hy hzero hw hq ?_
    let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
    let M4q := discMomentBound μ y (4 * q)
    let G4q := discMixingSum μ ℱplus y (4 * q)
    let X := (4 * q - 1) * M4q * G4q
    have hcore := centered_lpNorm_two_mul_tail_bound (by omega : 1 ≤ k) hK hy hzero hw hq
    dsimp only at hcore
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hM_lt_K : (M : ℝ) < K := by exact_mod_cast hMK
    have hL₀_le1 : L₀ ≤ 1 := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_one, div_le_one hKpos]
      linarith
    have h1L₀ : 1 + (L₀ : ℝ) ≤ 2 := by
      have : (L₀ : ℝ) ≤ 1 := by exact_mod_cast hL₀_le1
      linarith
    have hMy_nn : 0 ≤ M4q := discMomentBound_nonneg _ _ _
    have hGy_nn : 0 ≤ G4q := discMixingSum_nonneg _ _ _ _
    have hX_nn : 0 ≤ X := mul_nonneg (mul_nonneg (by linarith) hMy_nn) hGy_nn
    have h2q1_nn : 0 ≤ 2 * q - 1 := by linarith
    have hMK_nn : 0 ≤ (M : ℝ) / K := by positivity
    have hrad_le : (2 * q - 1) * (16 * X) * (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X) ≤
        16 * (32 * (2 * q - 1) * X ^ 2 + 4 * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2) := by
      have hinner : 16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X ≤
          32 * X + 4 * ((M : ℝ) / K) * X := by
        calc 16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X
            ≤ 16 * 2 * X + 4 * ((M : ℝ) / K) * X := by gcongr
          _ = 32 * X + 4 * ((M : ℝ) / K) * X := by ring
      calc (2 * q - 1) * (16 * X) * (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X)
          ≤ (2 * q - 1) * (16 * X) * (32 * X + 4 * ((M : ℝ) / K) * X) := by gcongr
        _ = 16 * (32 * (2 * q - 1) * X ^ 2 + 4 * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2) := by ring
    have hlhs_le : 2 * Real.sqrt ((2 * q - 1) * (16 * X) *
          (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X)) ≤
        8 * Real.sqrt 32 * Real.sqrt (2 * q - 1) * X +
          16 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by
      have ha_nn : 0 ≤ 32 * (2 * q - 1) * X ^ 2 := by positivity
      have hb_nn : 0 ≤ 4 * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2 := by positivity
      calc 2 * Real.sqrt ((2 * q - 1) * (16 * X) *
            (16 * (1 + (L₀ : ℝ)) * X + 4 * ((M : ℝ) / K) * X))
          ≤ 2 * Real.sqrt
              (16 * (32 * (2 * q - 1) * X ^ 2 + 4 * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2)) := by
            gcongr
        _ = 8 * Real.sqrt
              (32 * (2 * q - 1) * X ^ 2 + 4 * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2) := by
            rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
            ring
        _ ≤ 8 * (Real.sqrt (32 * (2 * q - 1) * X ^ 2) +
              Real.sqrt (4 * (2 * q - 1) * ((M : ℝ) / K) * X ^ 2)) :=
            mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt ha_nn hb_nn) (by norm_num)
        _ = 8 * (Real.sqrt 32 * Real.sqrt (2 * q - 1) * Real.sqrt (X ^ 2) +
              Real.sqrt 4 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) *
                Real.sqrt (X ^ 2)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by norm_num)]
        _ = 8 * Real.sqrt 32 * Real.sqrt (2 * q - 1) * X +
              16 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by
            rw [Real.sqrt_sq hX_nn, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
            ring
    have hpref_le : 8 * Real.sqrt 32 * Real.sqrt (2 * q - 1) * X +
          16 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X ≤
        paperBq M K q M4q G4q := by
      rcases eq_or_lt_of_le hX_nn with hX0 | hX_pos
      · rw [← hX0, mul_zero, mul_zero, add_zero]
        exact paperBq_nonneg hq hMy_nn hGy_nn
      · let u : ℝ := 4 * ((M : ℝ) / K) * Real.sqrt (2 * X)
        let v : ℝ := 2 * G4q
        let A : ℝ := 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) * X ^ ((3 : ℝ) / 4)
        have hu_nn : 0 ≤ u := by positivity
        have hv_nn : 0 ≤ v := by positivity
        have hA_nn : 0 ≤ A := by positivity
        have hsplit : A * ((1 / Real.sqrt 2) * Real.sqrt u) +
          A * ((1 / Real.sqrt 2) * Real.sqrt v) ≤
            paperBq M K q M4q G4q := by
          have h2X : 2 * (4 * q - 1) * M4q * G4q = 2 * X := by dsimp only [X]; ring
          have h32X : 32 * (4 * q - 1) * M4q * G4q = 32 * X := by dsimp only [X]; ring
          rw [paperBq_def, h2X, h32X]
          have hge := mul_le_mul_of_nonneg_left (sqrt_add_ge_div_sqrt_two hu_nn hv_nn) hA_nn
          have heq : A * ((1 / Real.sqrt 2) * Real.sqrt u) +
              A * ((1 / Real.sqrt 2) * Real.sqrt v) =
              A * ((1 / Real.sqrt 2) * (Real.sqrt u + Real.sqrt v)) := by ring
          rw [heq]
          exact hge.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hX_nn))
        have hu_bound : 16 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X ≤
            A * ((1 / Real.sqrt 2) * Real.sqrt u) := by
          have hAu : A * Real.sqrt u =
              384 * Real.sqrt 6 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X :=
            paperBq_u_part_eq hMK_nn hX_pos
          have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
            rw [← Real.sqrt_mul zero_le_two]; norm_num
          have hAu_div : A * ((1 / Real.sqrt 2) * Real.sqrt u) =
              384 * Real.sqrt 3 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by
            calc A * ((1 / Real.sqrt 2) * Real.sqrt u)
                = (1 / Real.sqrt 2) * (A * Real.sqrt u) := by ring
              _ = (1 / Real.sqrt 2) *
                    (384 * (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt (2 * q - 1) *
                      Real.sqrt ((M : ℝ) / K) * X) := by rw [hAu, hs6]
              _ = 384 * Real.sqrt 3 * Real.sqrt (2 * q - 1) * Real.sqrt ((M : ℝ) / K) * X := by
                  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
                  field_simp [hs2]
          have h16_le : 16 ≤ 384 * Real.sqrt 3 := by
            have h13 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
            linarith
          rw [hAu_div]
          gcongr
        have hv_bound : 8 * Real.sqrt 32 * Real.sqrt (2 * q - 1) * X ≤
            A * ((1 / Real.sqrt 2) * Real.sqrt v) := by
          have hAv : A * ((1 / Real.sqrt 2) * Real.sqrt v) =
              3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt 3 * Real.sqrt (2 * q - 1) *
                X ^ ((3 : ℝ) / 4) * Real.sqrt G4q := by
            have hs3 : Real.sqrt (3 * (2 * q - 1)) = Real.sqrt 3 * Real.sqrt (2 * q - 1) :=
              Real.sqrt_mul (by norm_num) _
            have hsq2 : (1 / Real.sqrt 2) * Real.sqrt (2 * G4q) = Real.sqrt G4q := by
              rw [Real.sqrt_mul zero_le_two]
              have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
              field_simp [hs2]
            dsimp only [A, v]
            rw [mul_assoc, hsq2, hs3]
            ring
          have hM_le_G : M4q ≤ G4q := discMomentBound_le_discMixingSum hy hzero (by linarith)
          have hX_le : X ≤ 5832 * G4q ^ 2 := by
            dsimp only [X]
            calc (4 * q - 1) * M4q * G4q
                ≤ 5832 * G4q * G4q := by gcongr; linarith
              _ = 5832 * G4q ^ 2 := by ring
          have hX14 : X ^ ((1 : ℝ) / 4) ≤ (5832 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt G4q := by
            calc X ^ ((1 : ℝ) / 4)
                ≤ (5832 * G4q ^ 2) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow hX_pos.le hX_le (by norm_num)
              _ = (5832 : ℝ) ^ ((1 : ℝ) / 4) * (G4q ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) :=
                  Real.mul_rpow (by norm_num) (sq_nonneg _)
              _ = (5832 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt G4q := by
                  rw [← Real.rpow_natCast G4q 2, ← Real.rpow_mul hGy_nn, Real.sqrt_eq_rpow]
                  norm_num
          have hconst4 : 8 * Real.sqrt 32 * (5832 : ℝ) ^ ((1 : ℝ) / 4) ≤
              3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt 3 := by
            refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
            have hl : (8 * Real.sqrt 32 * (5832 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 =
                (8 ^ 4 * (Real.sqrt 32 ^ 2) ^ 2) * ((5832 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
            have hr : (3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt 3) ^ 4 =
                3 ^ 4 * ((2 : ℝ) ^ ((25 : ℝ) / 4)) ^ 4 * (Real.sqrt 3 ^ 2) ^ 2 := by ring
            rw [hl, hr, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
              ← Real.rpow_natCast ((5832 : ℝ) ^ ((1 : ℝ) / 4)) 4,
              ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ ((25 : ℝ) / 4)) 4,
              ← Real.rpow_mul zero_le_two]
            norm_num
          have hX_split : X = X ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hX_pos]; norm_num
          rw [hAv]
          calc 8 * Real.sqrt 32 * Real.sqrt (2 * q - 1) * X
              = (8 * Real.sqrt 32 * X ^ ((1 : ℝ) / 4)) * Real.sqrt (2 * q - 1) *
                  X ^ ((3 : ℝ) / 4) := by
                conv_lhs => rw [hX_split]
                ring
            _ ≤ (8 * Real.sqrt 32 * ((5832 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt G4q)) *
                  Real.sqrt (2 * q - 1) * X ^ ((3 : ℝ) / 4) := by gcongr
            _ = (8 * Real.sqrt 32 * (5832 : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt G4q *
                  Real.sqrt (2 * q - 1) * X ^ ((3 : ℝ) / 4) := by ring
            _ ≤ (3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt 3) * Real.sqrt G4q *
                  Real.sqrt (2 * q - 1) * X ^ ((3 : ℝ) / 4) := by gcongr
            _ = 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt 3 * Real.sqrt (2 * q - 1) *
                  X ^ ((3 : ℝ) / 4) * Real.sqrt G4q := by ring
        exact (add_le_add hv_bound hu_bound).trans ((add_comm _ _).le.trans hsplit)
    exact hcore.trans (div_le_div_of_nonneg_right (hlhs_le.trans hpref_le) (Real.sqrt_nonneg k))

/-- Centered $L^q$ convergence bound for `iterSpectralEstimator` with literal `paperBq` for all
`K ≥ 1` (including `K > M`) and all `1 ≤ q` when `4 ≤ k ≤ 96`. -/
theorem theorem_main_centered_paperBq_of_k_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hk_ub : k ≤ 96) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let expEst := Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) *
        (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by
  intro expEst
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) :=
    fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
  let Zc : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ
  let M4q := discMomentBound μ y (4 * q)
  let G4q := discMixingSum μ ℱplus y (4 * q)
  let X := (4 * q - 1) * M4q * G4q
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hZc_mix := isDiscLMixing_centered hZ_mix
  have hnorm_eq := lpNorm_iterEstimator_sub_expEst_eq (k := k) hK hy hzero hw q
  have htri : lpNorm μ q (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) ≤
      discMomentBound μ Zc q := by
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
    have hk_pos : (0 : ℝ) < k := by positivity
    have hM_fin : discMomentBoundENN μ Zc q ≠ ⊤ :=
      (isDiscMBounded_iff.mp hZc_mix.mBounded q hq).ne
    have h_enn : eLpNorm (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) (ENNReal.ofReal q) μ ≤
        discMomentBoundENN μ Zc q := by
      have hsum_fn : (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) =
          ∑ i : Fin k, fun ω ↦ ((k : ℂ)⁻¹) • Zc i ω := by
        ext ω p; simp
      rw [hsum_fn]
      calc eLpNorm (∑ i : Fin k, fun ω ↦ ((k : ℂ)⁻¹) • Zc i ω) (ENNReal.ofReal q) μ
          ≤ ∑ i : Fin k, eLpNorm (fun ω ↦ ((k : ℂ)⁻¹) • Zc i ω) (ENNReal.ofReal q) μ :=
            eLpNorm_sum_le hq1
        _ ≤ ∑ _i : Fin k, ENNReal.ofReal (k : ℝ)⁻¹ * discMomentBoundENN μ Zc q := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [show (fun ω ↦ ((k : ℂ)⁻¹) • Zc i.1 ω) = ((k : ℂ)⁻¹) • Zc i.1 from rfl,
              eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
            refine mul_le_mul' le_rfl ?_
            rw [discMomentBoundENN_def]
            exact le_iSup (fun r : ℕ ↦ eLpNorm (Zc r) (ENNReal.ofReal q) μ) i.1
        _ = (k : ℝ≥0∞) * ENNReal.ofReal (k : ℝ)⁻¹ * discMomentBoundENN μ Zc q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ = discMomentBoundENN μ Zc q := by
            rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hk_pos.le,
              mul_inv_cancel₀ hk_pos.ne', ENNReal.ofReal_one, one_mul]
    rw [lpNorm_def, discMomentBound_def]
    exact ENNReal.toReal_mono hM_fin h_enn
  have hZc_le : discMomentBound μ Zc q ≤ 2 * discMomentBound μ Z q :=
    discMomentBound_centered_le hZ_mix hq
  have hZ_le : discMomentBound μ Z q ≤
      8 * (2 * q - 1) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) :=
    prop_mixingMatrices_momentBound hy hzero hK hw hq
  have hM_mono : discMomentBound μ y (2 * q) ≤ M4q :=
    discMomentBound_mono hy.mBounded (by linarith) (by linarith)
  have hG_mono : discMixingSum μ ℱplus y (2 * q) ≤ G4q :=
    discMixingSum_mono hy (by linarith) (by linarith)
  have hM2q_nn : 0 ≤ discMomentBound μ y (2 * q) := discMomentBound_nonneg _ _ _
  have hG2q_nn : 0 ≤ discMixingSum μ ℱplus y (2 * q) := discMixingSum_nonneg _ _ _ _
  have hMy_nn : 0 ≤ M4q := discMomentBound_nonneg _ _ _
  have hGy_nn : 0 ≤ G4q := discMixingSum_nonneg _ _ _ _
  have hX_nn : 0 ≤ X := mul_nonneg (mul_nonneg (by linarith) hMy_nn) hGy_nn
  have h8X : lpNorm μ q (fun ω ↦
      iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst) ≤ 8 * X := by
    calc lpNorm μ q (fun ω ↦
          iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
        = lpNorm μ q (fun ω ↦ ∑ i : Fin k, ((k : ℂ)⁻¹) • Zc i ω) := hnorm_eq
      _ ≤ discMomentBound μ Zc q := htri
      _ ≤ 2 * discMomentBound μ Z q := hZc_le
      _ ≤ 2 * (8 * (2 * q - 1) * discMomentBound μ y (2 * q) *
            discMixingSum μ ℱplus y (2 * q)) := mul_le_mul_of_nonneg_left hZ_le zero_le_two
      _ = 8 * ((2 * (2 * q - 1)) * discMomentBound μ y (2 * q) *
            discMixingSum μ ℱplus y (2 * q)) := by ring
      _ ≤ 8 * ((4 * q - 1) * M4q * G4q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul (by linarith) hM_mono hM2q_nn (by linarith)) hG_mono
            hG2q_nn (mul_nonneg (by linarith) hMy_nn)
      _ = 8 * X := rfl
  have hlog : 1 / 4 ≤ Real.logb 2 (Real.logb 2 k) / Real.sqrt k :=
    one_fourth_le_logb_div_sqrt hk hk_ub
  have hlog_nn : 0 ≤ Real.logb 2 (Real.logb 2 k) / Real.sqrt k := by linarith
  have h32_le : 32 * X ≤ paperBq M K q M4q G4q := by
    have h32X : 32 * (4 * q - 1) * M4q * G4q = 32 * X := by dsimp only [X]; ring
    rw [paperBq_def, h32X]
    have hpow : 0 ≤ ((4 * q - 1) * M4q * G4q) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hX_nn _
    have hsq : 0 ≤ Real.sqrt (4 * ((M : ℝ) / K) * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) +
        2 * G4q) := Real.sqrt_nonneg _
    have hterm : 0 ≤ 3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) := by positivity
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hterm hpow) hsq)
  calc lpNorm μ q (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst)
      ≤ 8 * X := h8X
    _ = (32 * X) * (1 / 4) := by ring
    _ ≤ (32 * X) * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by gcongr
    _ ≤ paperBq M K q M4q G4q * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := by gcongr

end PaperBqMainTheorem

end Papers.arxiv_2410_02951
