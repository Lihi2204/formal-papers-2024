module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v2), https://arxiv.org/abs/2405.15415v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_15415.Covariance
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Assumption 1, Cross-Fitting Swap Lemmas, and Asymptotic Probability Helpers

This module formalizes Assumption 1 (vanishing conditional gradient-difference covariance),
its equivalence with entrywise absolute-covariance square-root convergence, the unlabeled and
held-out fold cross-fitting swap lemmas, and reusable probability-convergence and triangular-array
multivariate central limit theorem helpers from Section IV-B of Sifaou and Simeone,
*Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems*
(`arXiv:2405.15415v2`), in Lean under standard Lean axioms.

## Main declarations

* `condGradDiffCov`, `IsVanishingFoldGradVar`, `isVanishingFoldGradVar_iff_entrywise_abs`:
  conditional gradient-difference covariance matrix, Assumption 1, and equivalence between
  diagonal standard-deviation convergence and entrywise `√|C_{i,j}|` convergence in $L^1$.
* `tendsto_measureReal_unlabeled_swap_ge`, `tendsto_measureReal_fold_swap_ge`: unlabeled and
  held-out labeled-fold cross-fitting swap lemmas under Assumption 1.
* `mul_measureReal_abs_sum_centered_le`, `integrable_and_integral_le_of_indepFun`,
  `opNorm_toEuclideanCLM_le_sum_abs`, `tendsto_N_atTop_of_div_tendsto`,
  `tendsto_measureReal_norm_add_le`, `tendsto_measureReal_finsetSum_norm_ge`,
  `tendsto_measureReal_smul_zero_of_tight`, `tendsto_measureReal_smul_zero_of_bounded_prob`,
  `tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_array`,
  `tendstoInDistribution_add_multivariateGaussian_of_indepFun`: Markov–Fubini, Slutsky, and
  triangular-array Gaussian limit helpers for Theorem 1.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v2`):

* Section IV-B, Assumption 1 (`\label{assump2}`, `\eqref{assump_eq}`, lines 503–511):
  `condGradDiffCov`, `IsVanishingFoldGradVar`, `isVanishingFoldGradVar_iff_entrywise_abs`,
  `tendsto_measureReal_unlabeled_swap_ge`, `tendsto_measureReal_fold_swap_ge`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15415

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Assumption 1: Vanishing Conditional Gradient-Difference Covariance -/

section AssumptionOne

section Defs

variable {𝒳 ℳ I₀ : Type*} [MeasurableSpace 𝒳]

/-- Conditional covariance matrix of the fold-predictor gradient difference
`g_pred m_k x - g_fbar x` for a fixed trained model `m_k : ℳ`. -/
def condGradDiffCov (P_X : Measure 𝒳) (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀)
    (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (m_k : ℳ) : Matrix I₀ I₀ ℝ :=
  crossCovMatrix P_X (fun x ↦ g_pred m_k x - g_fbar x) (fun x ↦ g_pred m_k x - g_fbar x)

/-- Definitional expansion of `condGradDiffCov`. -/
lemma condGradDiffCov_def (P_X : Measure 𝒳) (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀)
    (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (m_k : ℳ) :
    condGradDiffCov P_X g_pred g_fbar m_k =
      crossCovMatrix P_X (fun x ↦ g_pred m_k x - g_fbar x)
        (fun x ↦ g_pred m_k x - g_fbar x) := by rfl

/-- Entrywise covariance formula for `condGradDiffCov`. -/
@[simp, grind =] lemma condGradDiffCov_apply (P_X : Measure 𝒳)
    (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀)
    (m_k : ℳ) (i j : I₀) :
    condGradDiffCov P_X g_pred g_fbar m_k i j =
      cov[fun x ↦ g_pred m_k x i - g_fbar x i,
        fun x ↦ g_pred m_k x j - g_fbar x j; P_X] := by
  simp [condGradDiffCov]

/-- Diagonal entries of `condGradDiffCov` are variances, hence nonnegative. -/
lemma condGradDiffCov_diag_nonneg (P_X : Measure 𝒳) (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀)
    (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (m_k : ℳ) (i : I₀) :
    0 ≤ condGradDiffCov P_X g_pred g_fbar m_k i i := by
  rw [condGradDiffCov_apply, covariance]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Assumption 1: the entrywise square roots of the diagonal conditional gradient-difference
variances $\mathbb{E}[\sqrt{\mathrm{Var}((\nabla\ell_\theta(X, f^{(k)}(X)) -
\nabla\ell_\theta(X, \bar f(X)))_i \mid f^{(k)})}]$ are integrable and converge to `0` as
`m → ∞`. Using the diagonal variances (or equivalently `√|C_{i,j}|` via
`isVanishingFoldGradVar_iff_entrywise_abs`) avoids the totalization `Real.sqrt c = 0` on negative
off-diagonal covariances `c < 0`. -/
def IsVanishingFoldGradVar {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) (P_X : Measure 𝒳)
    (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀)
    {K : ℕ} (model : (m : ℕ) → Ω m → Fin K → ℳ) : Prop :=
  (∀ m (k : Fin K) (i : I₀),
    Integrable (fun ω ↦ √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i)) (P m)) ∧
  (∀ (k : Fin K) (i : I₀),
    Tendsto (fun m ↦ ∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i) ∂(P m))
      atTop (𝓝 0))

/-- Definitional expansion of `IsVanishingFoldGradVar`. -/
lemma isVanishingFoldGradVar_def {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) (P_X : Measure 𝒳)
    (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀)
    {K : ℕ} (model : (m : ℕ) → Ω m → Fin K → ℳ) :
    IsVanishingFoldGradVar P P_X g_pred g_fbar model =
      ((∀ m (k : Fin K) (i : I₀),
        Integrable (fun ω ↦ √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i)) (P m)) ∧
      (∀ (k : Fin K) (i : I₀),
        Tendsto (fun m ↦ ∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i) ∂(P m))
          atTop (𝓝 0))) := by rfl

/-- Characterization of `IsVanishingFoldGradVar`. -/
@[simp, grind =] lemma isVanishingFoldGradVar_iff {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) (P_X : Measure 𝒳)
    (g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀)
    {K : ℕ} (model : (m : ℕ) → Ω m → Fin K → ℳ) :
    IsVanishingFoldGradVar P P_X g_pred g_fbar model ↔
      (∀ m (k : Fin K) (i : I₀),
        Integrable (fun ω ↦ √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i)) (P m)) ∧
      (∀ (k : Fin K) (i : I₀),
        Tendsto (fun m ↦ ∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i) ∂(P m))
          atTop (𝓝 0)) := by rfl

end Defs

private lemma abs_covariance_le_sqrt_variance_mul {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} [IsFiniteMeasure μ] {X Y : Ω' → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(Var[X; μ]) * √(Var[Y; μ]) := by
  have hquad (t : ℝ) : 0 ≤ Var[X; μ] + 2 * t * cov[X, Y; μ] + t ^ 2 * Var[Y; μ] := by
    have hv := variance_nonneg (X + t • Y) μ
    rw [variance_add hX (hY.const_smul t), covariance_smul_right, variance_smul] at hv
    linarith
  rcases eq_or_lt_of_le (variance_nonneg Y μ) with hY0 | hY_pos
  · have hc0 : cov[X, Y; μ] = 0 := by
      by_contra hc
      have h := hquad (-(Var[X; μ] + 1) / (2 * cov[X, Y; μ]))
      rw [← hY0] at h
      have hcalc : 2 * (-(Var[X; μ] + 1) / (2 * cov[X, Y; μ])) * cov[X, Y; μ] =
          -(Var[X; μ] + 1) := by field_simp [hc]
      linarith
    simp [hc0, ← hY0]
  · have h := hquad (-cov[X, Y; μ] / Var[Y; μ])
    have hsq : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
      have hm := mul_le_mul_of_nonneg_left h hY_pos.le
      have hcalc : Var[Y; μ] * (Var[X; μ] + 2 * (-cov[X, Y; μ] / Var[Y; μ]) * cov[X, Y; μ] +
          (-cov[X, Y; μ] / Var[Y; μ]) ^ 2 * Var[Y; μ]) =
          Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2 := by field_simp [hY_pos.ne']; ring
      linarith
    rw [← Real.sqrt_mul (variance_nonneg X μ)]
    exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

/-- Measurability of the fiberwise `P_X`-integral `m_k ↦ ∫ x, h m_k x ∂P_X` for jointly
measurable `h : ℳ → 𝒳 → ℝ`. -/
lemma measurable_condMean_coord {𝒳 ℳ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℳ]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {h : ℳ → 𝒳 → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable fun m_k : ℳ ↦ ∫ x, h m_k x ∂P_X :=
  hh.stronglyMeasurable.integral_prod_right.measurable

/-- **Entrywise equivalence of Assumption 1**: because `Real.sqrt` totalizes to `0` on negative
real inputs whereas Cauchy–Schwarz bounds every off-diagonal entry by
`|C_{i,j}| ≤ √C_{i,i} √C_{j,j}` and `√(a * b) ≤ (a + b) / 2`, `IsVanishingFoldGradVar` is
equivalent to integrability and $L^1$ convergence to `0` of `√|C_{i,j}|` for **all** pairs
`(i, j : I₀ × I₀)`. -/
theorem isVanishingFoldGradVar_iff_entrywise_abs {𝒳 ℳ I₀ : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [Fintype I₀]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    {K : ℕ} {model : (m : ℕ) → Ω m → Fin K → ℳ}
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hg_pred_meas : Measurable (Function.uncurry g_pred)) (hg_fbar_meas : Measurable g_fbar)
    (hpred_Lp : ∀ m_k : ℳ, MemLp (fun x ↦ g_pred m_k x - g_fbar x) 2 P_X) :
    IsVanishingFoldGradVar P P_X g_pred g_fbar model ↔
      (∀ m (k : Fin K) (i j : I₀),
        Integrable (fun ω ↦ √|condGradDiffCov P_X g_pred g_fbar (model m ω k) i j|) (P m)) ∧
      (∀ (k : Fin K) (i j : I₀),
        Tendsto (fun m ↦ ∫ ω, √|condGradDiffCov P_X g_pred g_fbar (model m ω k) i j| ∂(P m))
          atTop (𝓝 0)) := by
  rw [isVanishingFoldGradVar_iff]
  constructor
  · rintro ⟨hInt, hTend⟩
    have hpt (m_k : ℳ) (i j : I₀) :
        √|condGradDiffCov P_X g_pred g_fbar m_k i j| ≤
          (√(condGradDiffCov P_X g_pred g_fbar m_k i i) +
            √(condGradDiffCov P_X g_pred g_fbar m_k j j)) / 2 := by
      have hi : MemLp (fun x ↦ g_pred m_k x i - g_fbar x i) 2 P_X :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hpred_Lp m_k)
      have hj : MemLp (fun x ↦ g_pred m_k x j - g_fbar x j) 2 P_X :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hpred_Lp m_k)
      have hcs := abs_covariance_le_sqrt_variance_mul hi hj
      rw [← covariance_self hi.aestronglyMeasurable.aemeasurable,
        ← covariance_self hj.aestronglyMeasurable.aemeasurable,
        ← condGradDiffCov_apply, ← condGradDiffCov_apply, ← condGradDiffCov_apply] at hcs
      let a := √(condGradDiffCov P_X g_pred g_fbar m_k i i)
      let b := √(condGradDiffCov P_X g_pred g_fbar m_k j j)
      have hab : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      exact (Real.sqrt_le_sqrt hcs).trans
        (Real.sqrt_le_iff.mpr ⟨by positivity, hab⟩)
    have hmeas_entry (i j : I₀) :
        Measurable fun m_k : ℳ ↦ √|condGradDiffCov P_X g_pred g_fbar m_k i j| := by
      let h_c (c : I₀) : ℳ → 𝒳 → ℝ := fun m_k x ↦ g_pred m_k x c - g_fbar x c
      have hh_meas (c : I₀) : Measurable (Function.uncurry (h_c c)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp
          (hg_pred_meas.sub (hg_fbar_meas.comp measurable_snd))
      have hμ_meas (c : I₀) : Measurable fun m_k : ℳ ↦ ∫ x, h_c c m_k x ∂P_X :=
        measurable_condMean_coord (hh_meas c)
      have hprod : Measurable fun p : ℳ × 𝒳 ↦
          (h_c i p.1 p.2 - ∫ x, h_c i p.1 x ∂P_X) *
            (h_c j p.1 p.2 - ∫ x, h_c j p.1 x ∂P_X) :=
        (hh_meas i |>.sub ((hμ_meas i).comp measurable_fst)).mul
          (hh_meas j |>.sub ((hμ_meas j).comp measurable_fst))
      have hcov : Measurable fun m_k : ℳ ↦ condGradDiffCov P_X g_pred g_fbar m_k i j :=
        hprod.stronglyMeasurable.integral_prod_right.measurable
      exact (continuous_abs.measurable.comp hcov).sqrt
    have hInt_all (m : ℕ) (k : Fin K) (i j : I₀) :
        Integrable (fun ω ↦ √|condGradDiffCov P_X g_pred g_fbar (model m ω k) i j|) (P m) := by
      refine Integrable.mono' (((hInt m k i).add (hInt m k j)).div_const 2)
        ((hmeas_entry i j).aemeasurable.comp_aemeasurable (hm_meas m k)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hpt (model m ω k) i j
    refine ⟨hInt_all, fun k i j ↦ ?_⟩
    have hdom : Tendsto (fun m ↦
        (∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω k) i i) ∂(P m) +
          ∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω k) j j) ∂(P m)) / 2)
        atTop (𝓝 0) := by
      simpa using ((hTend k i).add (hTend k j)).div_const 2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (fun m ↦ ?_) hdom
    have hbound := integral_mono (hInt_all m k i j)
      (((hInt m k i).add (hInt m k j)).div_const 2) (fun ω ↦ hpt (model m ω k) i j)
    dsimp only [Pi.add_apply] at hbound
    rwa [integral_div, integral_add (hInt m k i) (hInt m k j)] at hbound
  · rintro ⟨hInt, hTend⟩
    have heq (m_k : ℳ) (i : I₀) :
        √|condGradDiffCov P_X g_pred g_fbar m_k i i| =
          √(condGradDiffCov P_X g_pred g_fbar m_k i i) := by
      rw [abs_of_nonneg (condGradDiffCov_diag_nonneg P_X g_pred g_fbar m_k i)]
    refine ⟨fun m k i ↦ ?_, fun k i ↦ ?_⟩
    · simpa only [heq] using hInt m k i i
    · simpa only [heq] using hTend k i i

end AssumptionOne

/-! ### 2. Cross-Fitting Swap Lemmas -/

section SwapLemmas

private lemma integral_abs_le_sqrt_integral_sq {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {f : Ω' → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) := by
  have hf1 : Integrable (fun ω ↦ |f ω|) μ := (hf.integrable one_le_two).abs
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  let m := ∫ ω, |f ω| ∂μ
  have h0 : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (|f ω| - m) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - m ^ 2 := by
    have hpt (ω : Ω') : (|f ω| - m) ^ 2 = (f ω ^ 2 - 2 * m * |f ω|) + m ^ 2 := by
      rw [sub_sq, sq_abs]; ring
    have hlin : Integrable (fun ω ↦ 2 * m * |f ω|) μ := hf1.const_mul _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (f := fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) (hf2.sub hlin) (integrable_const _),
      integral_sub (f := fun ω ↦ f ω ^ 2) hf2 hlin, integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, f ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 = _; ring
  rw [hexp] at h0
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The Euclidean `L²` norm is bounded above by the `L¹` sum of coordinate absolute values. -/
lemma norm_euclidean_le_sum_abs {I₀ : Type*} [Fintype I₀] (v : EuclideanSpace ℝ I₀) :
    ‖v‖ ≤ ∑ i : I₀, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : I₀, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |v i|)
        fun _ _ ↦ abs_nonneg _
  exact (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2

private lemma integral_abs_sub_sum_le_sqrt_variance_pi {𝒳 ι : Type*} [Fintype ι]
    [MeasurableSpace 𝒳] {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] {g : 𝒳 → ℝ}
    (hg : MemLp g 2 P_X) {c : ℝ} (hc : 0 ≤ c) :
    ∫ xvec : ι → 𝒳, |c * ∑ j : ι, (g (xvec j) - ∫ x, g x ∂P_X)| ∂(Measure.pi fun _ ↦ P_X) ≤
      c * √((Fintype.card ι : ℝ) * Var[g; P_X]) := by
  let g0 : 𝒳 → ℝ := fun x ↦ g x - ∫ y, g y ∂P_X
  have hg0 : MemLp g0 2 P_X := hg.sub (memLp_const _)
  have hg0_mean : ∫ x, g0 x ∂P_X = 0 := by
    simp [g0, integral_sub (hg.integrable one_le_two) (integrable_const _)]
  have hcoord (j : ι) : MemLp (fun xvec : ι → 𝒳 ↦ g0 (xvec j)) 2 (Measure.pi fun _ ↦ P_X) :=
    hg0.comp_measurePreserving (measurePreserving_eval (fun _ ↦ P_X) j)
  have hsum_Lp : MemLp (fun xvec : ι → 𝒳 ↦ c * ∑ j : ι, g0 (xvec j)) 2
      (Measure.pi fun _ ↦ P_X) :=
    (memLp_finsetSum Finset.univ fun j _ ↦ hcoord j).const_mul c
  have hsum_mean : ∫ xvec : ι → 𝒳, c * ∑ j : ι, g0 (xvec j) ∂(Measure.pi fun _ ↦ P_X) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hcoord j).integrable one_le_two]
    have hj0 (j : ι) : ∫ xvec : ι → 𝒳, g0 (xvec j) ∂(Measure.pi fun _ ↦ P_X) = 0 := by
      have hmap : Measure.map (Function.eval j) (Measure.pi fun _ : ι ↦ P_X) = P_X :=
        (measurePreserving_eval (fun _ : ι ↦ P_X) j).map_eq
      rw [← integral_map (measurable_pi_apply j).aemeasurable
          (by rw [hmap]; exact (hg0.integrable one_le_two).aestronglyMeasurable),
        hmap, hg0_mean]
    simp [hj0]
  have hvar_eq : Var[fun xvec : ι → 𝒳 ↦ c * ∑ j : ι, g0 (xvec j); Measure.pi fun _ ↦ P_X] =
      ∫ xvec : ι → 𝒳, (c * ∑ j : ι, g0 (xvec j)) ^ 2 ∂(Measure.pi fun _ ↦ P_X) := by
    rw [variance_eq_integral hsum_Lp.aestronglyMeasurable.aemeasurable, hsum_mean]
    simp only [sub_zero]
  have hvar_calc : Var[fun xvec : ι → 𝒳 ↦ c * ∑ j : ι, g0 (xvec j); Measure.pi fun _ ↦ P_X] =
      c ^ 2 * ((Fintype.card ι : ℝ) * Var[g; P_X]) := by
    have hsmul : (fun xvec : ι → 𝒳 ↦ c * ∑ j : ι, g0 (xvec j)) =
        c • ∑ j : ι, (fun xvec ↦ g0 (xvec j)) := by ext xvec; simp
    have hvg0 : Var[g0; P_X] = Var[g; P_X] := by
      change Var[fun x ↦ g x - ∫ y, g y ∂P_X; P_X] = Var[g; P_X]
      exact variance_sub_const hg.aestronglyMeasurable _
    rw [hsmul, variance_smul, variance_sum_pi (fun _ ↦ hg0), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hvg0]
  have hle := integral_abs_le_sqrt_integral_sq hsum_Lp
  rw [← hvar_eq, hvar_calc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at hle
  exact hle

/-- Non-asymptotic conditional-variance Markov–Fubini inequality for an i.i.d. array `Xarr`
independent of a random model `mod`. -/
lemma mul_measureReal_abs_sum_centered_le {Ω' 𝒳 ℳ ι : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [Fintype ι]
    {P₀ : Measure Ω'} [IsProbabilityMeasure P₀] {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {h : ℳ → 𝒳 → ℝ} {mod : Ω' → ℳ} {Xarr : Ω' → ι → 𝒳} {scale thr : ℝ}
    (hscale : 0 ≤ scale) (hm_meas : AEMeasurable mod P₀)
    (hh_meas : Measurable (Function.uncurry h)) (hh_Lp : ∀ m_k : ℳ, MemLp (h m_k) 2 P_X)
    (hXarr_iid : iIndepFun (fun j ω ↦ Xarr ω j) P₀)
    (hXarr_law : ∀ j : ι, HasLaw (fun ω ↦ Xarr ω j) P_X P₀)
    (hIndep : IndepFun mod Xarr P₀)
    (hVar_int : Integrable (fun ω ↦ √(Var[h (mod ω); P_X])) P₀) :
    thr * P₀.real {ω | thr ≤ |scale * ∑ j : ι, (h (mod ω) (Xarr ω j) - ∫ x, h (mod ω) x ∂P_X)|} ≤
      (scale * √(Fintype.card ι : ℝ)) * ∫ ω, √(Var[h (mod ω); P_X]) ∂P₀ := by
  let ν : Measure (ι → 𝒳) := Measure.pi fun _ ↦ P_X
  let ρ : Measure ℳ := P₀.map mod
  have hLawArr : HasLaw Xarr ν P₀ := hXarr_iid.hasLaw_pi hXarr_law
  have hLawPair : HasLaw (fun ω ↦ (mod ω, Xarr ω)) (ρ.prod ν) P₀ :=
    hIndep.hasLaw_prod (hasLaw_map hm_meas) hLawArr
  have hμ_meas : Measurable fun m_k : ℳ ↦ ∫ x, h m_k x ∂P_X := measurable_condMean_coord hh_meas
  let S : ℳ → (ι → 𝒳) → ℝ := fun m_k xvec ↦
    |scale * ∑ j : ι, (h m_k (xvec j) - ∫ x, h m_k x ∂P_X)|
  have hS_meas : Measurable (Function.uncurry S) := by
    refine continuous_abs.measurable.comp
      ((Finset.measurable_sum Finset.univ fun j _ ↦ ?_).const_mul scale)
    have heval : Measurable (fun p : ℳ × (ι → 𝒳) ↦ (p.1, p.2 j)) :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact (hh_meas.comp heval).sub (hμ_meas.comp measurable_fst)
  have hinner_le (m_k : ℳ) :
      ∫ xvec, S m_k xvec ∂ν ≤ (scale * √(Fintype.card ι : ℝ)) * √(Var[h m_k; P_X]) := by
    have hle := integral_abs_sub_sum_le_sqrt_variance_pi (ι := ι) (hh_Lp m_k) hscale
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc] at hle
  have hsqrt_aesm : AEStronglyMeasurable (fun m_k ↦ √(Var[h m_k; P_X])) ρ := by
    have hf1 : Measurable fun p : ℳ × 𝒳 ↦ (h p.1 p.2 - ∫ x, h p.1 x ∂P_X) ^ 2 :=
      (hh_meas.sub (hμ_meas.comp measurable_fst)).pow_const 2
    have hvar_eq (m_k : ℳ) : Var[h m_k; P_X] =
        ∫ x, (h m_k x - ∫ y, h m_k y ∂P_X) ^ 2 ∂P_X :=
      variance_eq_integral (hh_Lp m_k).aestronglyMeasurable.aemeasurable
    simp_rw [hvar_eq]
    exact hf1.stronglyMeasurable.integral_prod_right.measurable.sqrt.aestronglyMeasurable
  have hsqrt_int : Integrable (fun m_k ↦ √(Var[h m_k; P_X])) ρ :=
    (integrable_map_measure hsqrt_aesm hm_meas).mpr hVar_int
  have hdom_int : Integrable
      (fun m_k ↦ (scale * √(Fintype.card ι : ℝ)) * √(Var[h m_k; P_X])) ρ :=
    hsqrt_int.const_mul _
  have hS_int_pair : Integrable (Function.uncurry S) (ρ.prod ν) := by
    rw [integrable_prod_iff hS_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun m_k ↦ ?_, ?_⟩
    · have hsum_Lp : MemLp (fun xvec : ι → 𝒳 ↦ scale * ∑ j : ι,
          (h m_k (xvec j) - ∫ x, h m_k x ∂P_X)) 2 ν :=
        (memLp_finsetSum Finset.univ fun j _ ↦
          ((hh_Lp m_k).sub (memLp_const _)).comp_measurePreserving
            (measurePreserving_eval (fun _ ↦ P_X) j)).const_mul scale
      exact (hsum_Lp.integrable one_le_two).norm
    · have hnorm_eq : (fun x ↦ ∫ y : ι → 𝒳, ‖Function.uncurry S (x, y)‖ ∂ν) =
          fun x ↦ ∫ y : ι → 𝒳, S x y ∂ν := by
        funext x; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact Real.norm_of_nonneg (abs_nonneg _)
      rw [hnorm_eq]
      refine Integrable.mono' hdom_int
        hS_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (Filter.Eventually.of_forall fun m_k ↦ ?_)
      have hnn : 0 ≤ ∫ xvec, S m_k xvec ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hinner_le m_k
  have hS_int_P : Integrable (fun ω ↦ S (mod ω) (Xarr ω)) P₀ :=
    hLawPair.integrable_fun_comp hS_int_pair
  refine (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hS_int_P thr).trans ?_
  calc ∫ ω, S (mod ω) (Xarr ω) ∂P₀
      = ∫ p, Function.uncurry S p ∂(ρ.prod ν) := hLawPair.integral_comp hS_meas.aestronglyMeasurable
    _ = ∫ m_k, (∫ xvec, S m_k xvec ∂ν) ∂ρ := integral_prod _ hS_int_pair
    _ ≤ ∫ m_k, (scale * √(Fintype.card ι : ℝ)) * √(Var[h m_k; P_X]) ∂ρ :=
        integral_mono hS_int_pair.integral_prod_left hdom_int hinner_le
    _ = (scale * √(Fintype.card ι : ℝ)) * ∫ ω, √(Var[h (mod ω); P_X]) ∂P₀ := by
        rw [integral_const_mul]; dsimp only [ρ]; rw [integral_map hm_meas hsqrt_aesm]

/-- Fubini expectation bound for a nonnegative jointly measurable function evaluated at an
independent random model `mod` and covariate `X_pt ~ P_X`. -/
lemma integrable_and_integral_le_of_indepFun {Ω' 𝒳 ℳ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace 𝒳] [MeasurableSpace ℳ]
    {P₀ : Measure Ω'} [IsProbabilityMeasure P₀] {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {h : ℳ → 𝒳 → ℝ} {mod : Ω' → ℳ} {X_pt : Ω' → 𝒳} {C : ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh_nn : ∀ m_k x, 0 ≤ h m_k x)
    (hh_int : ∀ m_k, Integrable (h m_k) P_X)
    (hm_meas : AEMeasurable mod P₀) (hX_law : HasLaw X_pt P_X P₀)
    (hIndep : IndepFun mod X_pt P₀)
    (hmod_int : Integrable (fun ω ↦ ∫ x, h (mod ω) x ∂P_X) P₀)
    (hmod_le : ∫ ω, (∫ x, h (mod ω) x ∂P_X) ∂P₀ ≤ C) :
    Integrable (fun ω ↦ h (mod ω) (X_pt ω)) P₀ ∧
      ∫ ω, h (mod ω) (X_pt ω) ∂P₀ ≤ C := by
  let ρ : Measure ℳ := P₀.map mod
  have hLawPair : HasLaw (fun ω ↦ (mod ω, X_pt ω)) (ρ.prod P_X) P₀ :=
    hIndep.hasLaw_prod (hasLaw_map hm_meas) hX_law
  have hμ_meas : Measurable fun m_k : ℳ ↦ ∫ x, h m_k x ∂P_X := measurable_condMean_coord hh_meas
  have hρ_int : Integrable (fun m_k ↦ ∫ x, h m_k x ∂P_X) ρ :=
    (integrable_map_measure hμ_meas.aestronglyMeasurable hm_meas).mpr hmod_int
  have hprod_int : Integrable (Function.uncurry h) (ρ.prod P_X) := by
    rw [integrable_prod_iff hh_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hh_int, ?_⟩
    have hnorm_eq : (fun m_k ↦ ∫ x, ‖Function.uncurry h (m_k, x)‖ ∂P_X) =
        fun m_k ↦ ∫ x, h m_k x ∂P_X := by
      funext m_k; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact Real.norm_of_nonneg (hh_nn m_k x)
    rwa [hnorm_eq]
  refine ⟨hLawPair.integrable_fun_comp hprod_int, ?_⟩
  calc ∫ ω, h (mod ω) (X_pt ω) ∂P₀
      = ∫ p, Function.uncurry h p ∂(ρ.prod P_X) :=
        hLawPair.integral_comp hh_meas.aestronglyMeasurable
    _ = ∫ m_k, (∫ x, h m_k x ∂P_X) ∂ρ := integral_prod _ hprod_int
    _ = ∫ ω, (∫ x, h (mod ω) x ∂P_X) ∂P₀ := integral_map hm_meas hμ_meas.aestronglyMeasurable
    _ ≤ C := hmod_le

variable {𝒳 ℳ I₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [Fintype I₀]

private lemma tendsto_measureReal_norm_sum_swap_ge {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    {K : ℕ} {model : (m : ℕ) → Ω m → Fin K → ℳ}
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    {Xarr : (m : ℕ) → Ω m → ι m → 𝒳} {scale : ℕ → ℝ} (hscale_nn : ∀ m, 0 ≤ scale m)
    (hcard_le : ∀ᶠ m in atTop, scale m ^ 2 * (Fintype.card (ι m) : ℝ) ≤ 1)
    (hk : Fin K)
    (hm_meas : ∀ m, AEMeasurable (fun ω ↦ model m ω hk) (P m))
    (hg_pred_meas : Measurable (Function.uncurry g_pred)) (hg_fbar_meas : Measurable g_fbar)
    (hpred_Lp : ∀ m_k : ℳ, MemLp (fun x ↦ g_pred m_k x - g_fbar x) 2 P_X)
    (hXarr_iid : ∀ m, iIndepFun (fun j ω ↦ Xarr m ω j) (P m))
    (hXarr_law : ∀ m (j : ι m), HasLaw (fun ω ↦ Xarr m ω j) P_X (P m))
    (hIndep : ∀ m, IndepFun (fun ω ↦ model m ω hk) (fun ω j ↦ Xarr m ω j) (P m))
    (hVan_int : ∀ m (i : I₀),
      Integrable (fun ω ↦ √(condGradDiffCov P_X g_pred g_fbar (model m ω hk) i i)) (P m))
    (hVan_tend : ∀ i : I₀,
      Tendsto (fun m ↦ ∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω hk) i i) ∂(P m))
        atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖scale m • ∑ j : ι m,
      ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
        ∫ x, (g_pred (model m ω hk) x - g_fbar x) ∂P_X)‖}) atTop (𝓝 0) := by
  let δ : ℳ → EuclideanSpace ℝ I₀ := fun m_k ↦ ∫ x, (g_pred m_k x - g_fbar x) ∂P_X
  by_cases hI : IsEmpty I₀
  · have hemp (m : ℕ) : {ω : Ω m | ε ≤ ‖scale m • ∑ j : ι m,
        ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
          δ (model m ω hk))‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : scale m • ∑ j : ι m, ((g_pred (model m ω hk) (Xarr m ω j) -
          g_fbar (Xarr m ω j)) - δ (model m ω hk)) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; exact hε
    simp_rw [show ∀ m, {ω : Ω m | ε ≤ ‖scale m • ∑ j : ι m,
        ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
          ∫ x, (g_pred (model m ω hk) x - g_fbar x) ∂P_X)‖} = ∅ from hemp,
      measureReal_empty]
    exact tendsto_const_nhds
  have hI_ne : Nonempty I₀ := not_isEmpty_iff.mp hI
  let d : ℝ := (Fintype.card I₀ : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let S_coord (m : ℕ) (i : I₀) (m_k : ℳ) (xvec : ι m → 𝒳) : ℝ :=
    |scale m * ∑ j : ι m, ((g_pred m_k (xvec j) i - g_fbar (xvec j) i) -
      ∫ x, (g_pred m_k x i - g_fbar x i) ∂P_X)|
  have hcoord_tend (i : I₀) :
      Tendsto (fun m ↦ (P m).real {ω | ε / d ≤ S_coord m i (model m ω hk) (Xarr m ω)})
        atTop (𝓝 0) := by
    let h_diff : ℳ → 𝒳 → ℝ := fun m_k x ↦ g_pred m_k x i - g_fbar x i
    have hh_meas : Measurable (Function.uncurry h_diff) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hg_pred_meas.sub (hg_fbar_meas.comp measurable_snd))
    have hdiff_Lp (m_k : ℳ) : MemLp (h_diff m_k) 2 P_X :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hpred_Lp m_k)
    have hvar_eq (m_k : ℳ) : Var[h_diff m_k; P_X] = condGradDiffCov P_X g_pred g_fbar m_k i i := by
      rw [← covariance_self (hdiff_Lp m_k).aestronglyMeasurable.aemeasurable, condGradDiffCov_apply]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [zero_div] using (hVan_tend i).div_const (ε / d))
    filter_upwards [hcard_le] with m hm_le
    have hMark := mul_measureReal_abs_sum_centered_le (ι := ι m) (thr := ε / d)
      (hscale_nn m) (hm_meas m) hh_meas hdiff_Lp (hXarr_iid m) (hXarr_law m) (hIndep m)
      (by simpa only [hvar_eq] using hVan_int m i)
    simp_rw [hvar_eq] at hMark
    have hsc_le : scale m * √(Fintype.card (ι m) : ℝ) ≤ 1 := by
      rw [← Real.sqrt_sq (hscale_nn m), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_one.mpr hm_le
    have hnn : 0 ≤ ∫ ω, √(condGradDiffCov P_X g_pred g_fbar (model m ω hk) i i) ∂(P m) :=
      integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    exact (le_div_iff₀' (div_pos hε hd_pos)).mpr
      (hMark.trans (mul_le_of_le_one_left hnn hsc_le))
  have hdom : Tendsto (fun m ↦ ∑ i : I₀,
      (P m).real {ω | ε / d ≤ S_coord m i (model m ω hk) (Xarr m ω)}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord_tend i
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hdom
  have hsub : {ω : Ω m | ε ≤ ‖scale m • ∑ j : ι m,
        ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
          δ (model m ω hk))‖} ⊆
      ⋃ i : I₀, {ω | ε / d ≤ S_coord m i (model m ω hk) (Xarr m ω)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    have hcoord_eq (i : I₀) : (scale m • ∑ j : ι m,
        ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
          δ (model m ω hk))) i =
        scale m * ∑ j : ι m, ((g_pred (model m ω hk) (Xarr m ω j) i - g_fbar (Xarr m ω j) i) -
          ∫ x, (g_pred (model m ω hk) x i - g_fbar x i) ∂P_X) := by
      have hproj : (∑ j : ι m, ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
          δ (model m ω hk))) i = ∑ j : ι m,
            ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
              δ (model m ω hk)) i := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
      rw [PiLp.smul_apply, smul_eq_mul, hproj]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.sub_apply, PiLp.sub_apply]; congr 1
      have hint : Integrable (fun x ↦ g_pred (model m ω hk) x - g_fbar x) P_X :=
        (hpred_Lp (model m ω hk)).integrable one_le_two
      have hic := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
      change (δ (model m ω hk)).ofLp i = _
      simpa only [δ, EuclideanSpace.coe_proj, PiLp.sub_apply] using hic
    have hbound : ‖scale m • ∑ j : ι m,
        ((g_pred (model m ω hk) (Xarr m ω j) - g_fbar (Xarr m ω j)) -
          δ (model m ω hk))‖ < ε := by
      calc ‖_‖ ≤ ∑ i : I₀, |(scale m • ∑ j : ι m, ((g_pred (model m ω hk) (Xarr m ω j) -
            g_fbar (Xarr m ω j)) - δ (model m ω hk))) i| := norm_euclidean_le_sum_abs _
        _ = ∑ i : I₀, S_coord m i (model m ω hk) (Xarr m ω) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcoord_eq i]
        _ < ∑ _i : I₀, (ε / d) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun i _ ↦ hlt i
        _ = ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [d]; field_simp
    exact not_le_of_gt hbound hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

/-- **Unlabeled cross-fitting swap lemma**: under Assumption 1 (`IsVanishingFoldGradVar`), for each
fold `k`, the `(√(N m))⁻¹`-normalized unlabeled centered difference between `g_pred (model m ω k)`
and `g_fbar` converges to `0` in probability. -/
theorem tendsto_measureReal_unlabeled_swap_ge {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    {K : ℕ} {model : (m : ℕ) → Ω m → Fin K → ℳ} {N : ℕ → ℕ}
    {Xtilde : (m : ℕ) → Ω m → Fin (N m) → 𝒳}
    (hN_top : Tendsto N atTop atTop)
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hg_pred_meas : Measurable (Function.uncurry g_pred)) (hg_fbar_meas : Measurable g_fbar)
    (hpred_Lp : ∀ m_k : ℳ, MemLp (fun x ↦ g_pred m_k x - g_fbar x) 2 P_X)
    (hXtilde_iid : ∀ m, iIndepFun (fun j ω ↦ Xtilde m ω j) (P m))
    (hXtilde_law : ∀ m (j : Fin (N m)), HasLaw (fun ω ↦ Xtilde m ω j) P_X (P m))
    (hIndepU : ∀ m k, IndepFun (fun ω ↦ model m ω k) (fun ω j ↦ Xtilde m ω j) (P m))
    (hVan : IsVanishingFoldGradVar P P_X g_pred g_fbar model)
    (k : Fin K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖(√(N m : ℝ))⁻¹ • ∑ j : Fin (N m),
      ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) -
        ∫ x, (g_pred (model m ω k) x - g_fbar x) ∂P_X)‖}) atTop (𝓝 0) := by
  have hcard : ∀ᶠ m in atTop, ((√(N m : ℝ))⁻¹) ^ 2 * (Fintype.card (Fin (N m)) : ℝ) ≤ 1 := by
    filter_upwards [hN_top.eventually_gt_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < N m := Nat.cast_pos.mpr hm
    rw [Fintype.card_fin, inv_pow, Real.sq_sqrt hm_pos.le, inv_mul_cancel₀ hm_pos.ne']
  exact tendsto_measureReal_norm_sum_swap_ge (fun m ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    hcard k (fun m ↦ hm_meas m k) hg_pred_meas hg_fbar_meas hpred_Lp hXtilde_iid hXtilde_law
    (fun m ↦ hIndepU m k) (fun m i ↦ hVan.1 m k i) (fun i ↦ hVan.2 k i) hε

/-- **Labeled-fold cross-fitting swap lemma**: under Assumption 1 (`IsVanishingFoldGradVar`) and
equal-sized folds, for each fold `k`, the `(√(n m))⁻¹`-normalized held-out centered difference
between `g_pred (model m ω k)` and `g_fbar` converges to `0` in probability. -/
theorem tendsto_measureReal_fold_swap_ge {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X]
    {g_pred : ℳ → 𝒳 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    {K : ℕ} {model : (m : ℕ) → Ω m → Fin K → ℳ} {n : ℕ → ℕ}
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {fold : (m : ℕ) → Fin (n m) → Fin K}
    (hn_top : Tendsto n atTop atTop) (hfold : ∀ m, IsEqualSizeFold (fold m))
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hg_pred_meas : Measurable (Function.uncurry g_pred)) (hg_fbar_meas : Measurable g_fbar)
    (hpred_Lp : ∀ m_k : ℳ, MemLp (fun x ↦ g_pred m_k x - g_fbar x) 2 P_X)
    (hX_iid : ∀ m, iIndepFun (fun i ω ↦ X m ω i) (P m))
    (hX_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ X m ω i) P_X (P m))
    (hIndepFold : ∀ m k, IndepFun (fun ω ↦ model m ω k)
      (fun ω (i : Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k) ↦ X m ω i.1) (P m))
    (hVan : IsVanishingFoldGradVar P P_X g_pred g_fbar model)
    (k : Fin K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖(√(n m : ℝ))⁻¹ •
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n m) ↦ fold m i = k),
        ((g_pred (model m ω k) (X m ω i) - g_fbar (X m ω i)) -
          ∫ x, (g_pred (model m ω k) x - g_fbar x) ∂P_X)‖}) atTop (𝓝 0) := by
  let S (m : ℕ) : Finset (Fin (n m)) := Finset.univ.filter (fun i : Fin (n m) ↦ fold m i = k)
  have hcard : ∀ᶠ m in atTop, ((√(n m : ℝ))⁻¹) ^ 2 * (Fintype.card (S m) : ℝ) ≤ 1 := by
    filter_upwards [hn_top.eventually_gt_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < n m := Nat.cast_pos.mpr hm
    have hS_le : (S m).card ≤ n m := by
      have hmul := (hfold m k).symm
      have hK_pos : 0 < K := (hfold m).pos_of_pos hm
      calc (S m).card ≤ (S m).card * K := Nat.le_mul_of_pos_right _ hK_pos
        _ = n m := hmul.symm
    rw [Fintype.card_coe, inv_pow, Real.sq_sqrt hm_pos.le]
    calc (n m : ℝ)⁻¹ * ((S m).card : ℝ) ≤ (n m : ℝ)⁻¹ * (n m : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_le) (by positivity)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  have hres := tendsto_measureReal_norm_sum_swap_ge (ι := fun m ↦ S m)
    (Xarr := fun m ω i ↦ X m ω i.1) (scale := fun m ↦ (√(n m : ℝ))⁻¹)
    (fun m ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) hcard k (fun m ↦ hm_meas m k)
    hg_pred_meas hg_fbar_meas hpred_Lp
    (fun m ↦ (hX_iid m).precomp Subtype.val_injective)
    (fun m i ↦ hX_law m i.1)
    (fun m ↦ hIndepFold m k)
    (fun m i ↦ hVan.1 m k i) (fun i ↦ hVan.2 k i) hε
  refine hres.congr fun m ↦ ?_; congr 2; ext ω
  simp only [Finset.univ_eq_attach]
  rw [Finset.sum_attach (S m) (fun i ↦ (g_pred (model m ω k) (X m ω i) - g_fbar (X m ω i)) -
    ∫ x, (g_pred (model m ω k) x - g_fbar x) ∂P_X)]

end SwapLemmas

/-! ### 3. Operator-Norm, Convergence-in-Probability, and Array-CLT Helpers -/

section Helpers

variable {I₀ : Type*} [Fintype I₀]

/-- The operator norm of `Matrix.toEuclideanCLM A` is bounded by the `L¹` sum of `|A i j|`. -/
lemma opNorm_toEuclideanCLM_le_sum_abs [DecidableEq I₀] (A : Matrix I₀ I₀ ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ∑ i : I₀, ∑ j : I₀, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖
      ≤ ∑ i : I₀, |(Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i| := norm_euclidean_le_sum_abs _
    _ = ∑ i : I₀, |∑ j : I₀, A i j * v j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.toEuclideanCLM_apply_apply]
    _ ≤ ∑ i : I₀, ∑ j : I₀, |A i j| * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
    _ ≤ ∑ i : I₀, ∑ j : I₀, |A i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    _ = (∑ i : I₀, ∑ j : I₀, |A i j|) * ‖v‖ := by
        simp_rw [← Finset.sum_mul]

/-- If `n m → ∞` and `(n m : ℝ) / (N m : ℝ) → r` with `0 < r`, then `N m → ∞`. -/
lemma tendsto_N_atTop_of_div_tendsto {n N : ℕ → ℕ} {r : ℝ}
    (hn : Tendsto n atTop atTop) (hr_pos : 0 < r)
    (hr_lim : Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) atTop (𝓝 r)) :
    Tendsto N atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hev1 : ∀ᶠ m in atTop, 0 < (n m : ℝ) / (N m : ℝ) :=
    hr_lim.eventually (lt_mem_nhds hr_pos)
  have hev2 : ∀ᶠ m in atTop, (n m : ℝ) / (N m : ℝ) < 2 * r :=
    hr_lim.eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ m in atTop, ⌈(2 * r) * (B : ℝ)⌉₊ ≤ n m :=
    hn.eventually_ge_atTop _
  obtain ⟨M, hM⟩ := (hev1.and (hev2.and hev3)).exists_forall_of_atTop
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨hpos_div, hlt_div, hn_ge⟩ := hM m hm
  have hN_pos : (0 : ℝ) < N m := by
    by_contra! hle
    have h0 : (N m : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, div_zero] at hpos_div; exact lt_irrefl 0 hpos_div
  have hn_ge_real : (2 * r) * (B : ℝ) ≤ (n m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn_ge)
  have hmul : (n m : ℝ) < (2 * r) * (N m : ℝ) := (div_lt_iff₀ hN_pos).mp hlt_div
  have hB_lt : (B : ℝ) < (N m : ℝ) :=
    lt_of_mul_lt_mul_left (hn_ge_real.trans_lt hmul) (by positivity)
  exact Nat.le_of_lt (by exact_mod_cast hB_lt)

/-- Sum of two sequences converging to `0` in `(P m).real`-probability also converges to `0` in
`(P m).real`-probability. -/
lemma tendsto_measureReal_norm_add_le {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)] {E : Type*}
    [SeminormedAddCommGroup E] {A B : (m : ℕ) → Ω m → E}
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖A m ω‖}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖B m ω‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖A m ω + B m ω‖}) atTop (𝓝 0) := by
  have hsub (m : ℕ) : {ω : Ω m | ε ≤ ‖A m ω + B m ω‖} ⊆
      {ω | ε / 2 ≤ ‖A m ω‖} ∪ {ω | ε / 2 ≤ ‖B m ω‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    linarith [norm_add_le (A m ω) (B m ω), hlt.1, hlt.2]
  have hdom := (hA (ε / 2) (half_pos hε)).add (hB (ε / 2) (half_pos hε))
  rw [add_zero] at hdom
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun m ↦ (measureReal_mono (hsub m)).trans (measureReal_union_le _ _)) hdom

/-- Finite sum of sequences converging to `0` in `(P m).real`-probability converges to `0` in
`(P m).real`-probability. -/
lemma tendsto_measureReal_finsetSum_norm_ge {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)] {E ι : Type*}
    [SeminormedAddCommGroup E] {s : Finset ι} {A : ι → (m : ℕ) → Ω m → E}
    (hA : ∀ k ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖A k m ω‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖∑ k ∈ s, A k m ω‖}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    have hemp (m : ℕ) : {ω : Ω m | ε ≤ ‖(0 : E)‖} = ∅ := by
      ext ω; simp [not_le_of_gt hε]
    simp_rw [Finset.sum_empty, hemp, measureReal_empty]
    exact tendsto_const_nhds
  | @insert a s' ha ih =>
    intro ε hε
    simp_rw [Finset.sum_insert ha]
    exact tendsto_measureReal_norm_add_le
      (hA a (Finset.mem_insert_self a s'))
      (ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk)) hε

/-- Product of a scalar sequence converging to `0` in probability with a uniformly tight vector
sequence converges to `0` in probability. -/
lemma tendsto_measureReal_smul_zero_of_tight {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : (m : ℕ) → Ω m → ℝ} {V : (m : ℕ) → Ω m → E}
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω | ε ≤ |a m ω|}) atTop (𝓝 0))
    (hV : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ m in atTop, (P m).real {ω | K ≤ ‖V m ω‖} < η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖a m ω • V m ω‖}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨K, hK1, hevK⟩ := hV (η / 2) (half_pos hη)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  filter_upwards [hevK, (ha (ε / K) (div_pos hε hK_pos)).eventually (gt_mem_nhds (half_pos hη))]
    with m hmK hma
  have hma' : (P m).real {ω | ε / K ≤ |a m ω|} < η / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hma
  have hsub : {ω : Ω m | ε ≤ ‖a m ω • V m ω‖} ⊆
      {ω | K ≤ ‖V m ω‖} ∪ {ω | ε / K ≤ |a m ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rw [norm_smul, Real.norm_eq_abs] at hω
    have hmul : |a m ω| * ‖V m ω‖ < (ε / K) * K :=
      mul_lt_mul'' hlt.2 hlt.1 (abs_nonneg _) (norm_nonneg _)
    rw [div_mul_cancel₀ ε hK_pos.ne'] at hmul
    exact not_le_of_gt hmul hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc (P m).real {ω | ε ≤ ‖a m ω • V m ω‖}
      ≤ (P m).real {ω | K ≤ ‖V m ω‖} + (P m).real {ω | ε / K ≤ |a m ω|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ < η := by linarith

/-- Product of a scalar sequence converging in probability to a constant `c` with a vector
sequence converging in probability to `0` converges in probability to `0`. -/
lemma tendsto_measureReal_smul_zero_of_bounded_prob {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : (m : ℕ) → Ω m → ℝ} {c : ℝ} {V : (m : ℕ) → Ω m → E}
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω | ε ≤ |a m ω - c|}) atTop (𝓝 0))
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖V m ω‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖a m ω • V m ω‖}) atTop (𝓝 0) := by
  let M : ℝ := |c| + 1
  have hM_pos : 0 < M := by positivity
  have hsub (m : ℕ) : {ω : Ω m | ε ≤ ‖a m ω • V m ω‖} ⊆
      {ω | 1 ≤ |a m ω - c|} ∪ {ω | ε / M ≤ ‖V m ω‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rw [norm_smul, Real.norm_eq_abs] at hω
    have ha_lt : |a m ω| ≤ M := by
      have htri := abs_add_le (a m ω - c) c
      rw [sub_add_cancel] at htri
      linarith [hlt.1]
    have hmul : |a m ω| * ‖V m ω‖ < M * (ε / M) := by
      calc |a m ω| * ‖V m ω‖ ≤ M * ‖V m ω‖ := mul_le_mul_of_nonneg_right ha_lt (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt.2 hM_pos
    rw [mul_div_cancel₀ ε hM_pos.ne'] at hmul
    exact not_le_of_gt hmul hω
  have hdom := (ha 1 zero_lt_one).add (hV (ε / M) (div_pos hε hM_pos))
  rw [add_zero] at hdom
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun m ↦ (measureReal_mono (hsub m)).trans (measureReal_union_le _ _)) hdom

variable [DecidableEq I₀]

/-- Multivariate central limit theorem for a row-wise i.i.d. array `Z_arr m` with common law
`μ₀` across varying probability spaces `(Ω m, P m)` as `k m → ∞`. -/
lemma tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_array
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {μ₀ : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure μ₀]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Z_arr : (m : ℕ) → Ω m → Fin (k m) → EuclideanSpace ℝ I₀}
    (hind : ∀ m, iIndepFun (fun j ω ↦ Z_arr m ω j) (P m))
    (hident : ∀ m (j : Fin (k m)), HasLaw (fun ω ↦ Z_arr m ω j) μ₀ (P m))
    (hLp : MemLp id 2 μ₀) {W : Ω' → EuclideanSpace ℝ I₀}
    (hW : HasLaw W (multivariateGaussian 0 (TauCeti.covMatrix μ₀)) P') :
    TendstoInDistribution (fun m ω ↦ (√(k m : ℝ))⁻¹ •
      (∑ j : Fin (k m), Z_arr m ω j - (k m : ℝ) • ∫ x, x ∂μ₀)) atTop W P P' := by
  let P₀ : Measure (ℕ → EuclideanSpace ℝ I₀) := Measure.infinitePi (fun _ ↦ μ₀)
  let X_seq : ℕ → (ℕ → EuclideanSpace ℝ I₀) → EuclideanSpace ℝ I₀ := fun j ω ↦ ω j
  have hX_indep : iIndepFun X_seq P₀ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hX_law (j : ℕ) : HasLaw (X_seq j) μ₀ P₀ :=
    (measurePreserving_eval_infinitePi (fun _ ↦ μ₀) j).hasLaw
  have hX_ident (j : ℕ) : IdentDistrib (X_seq j) (X_seq 0) P₀ P₀ :=
    (hX_law j).identDistrib (hX_law 0)
  have hX_Lp : MemLp (X_seq 0) 2 P₀ :=
    hLp.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ ↦ μ₀) 0)
  have hmap_eq : P₀.map (X_seq 0) = μ₀ := (hX_law 0).map_eq
  have hmean_eq : ∫ ω, X_seq 0 ω ∂P₀ = ∫ x, x ∂μ₀ := (hX_law 0).integral_eq
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX_Lp (hmap_eq.symm ▸ hW)
  have hclt_k := hclt.comp_tendsto hk
  have hmeas_arr (m : ℕ) : AEMeasurable (fun ω ↦ (√(k m : ℝ))⁻¹ •
      (∑ j : Fin (k m), Z_arr m ω j - (k m : ℝ) • ∫ x, x ∂μ₀)) (P m) := by
    have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin (k m), Z_arr m ω j) (P m) :=
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hident m j).aemeasurable
    exact (measurable_const_smul (√(k m : ℝ))⁻¹).comp_aemeasurable
      (hsum.sub_const ((k m : ℝ) • ∫ x, x ∂μ₀))
  refine ⟨hmeas_arr, hW.aemeasurable, ?_⟩
  have hpm (m : ℕ) :
      (⟨(P m).map (fun ω ↦ (√(k m : ℝ))⁻¹ •
          (∑ j : Fin (k m), Z_arr m ω j - (k m : ℝ) • ∫ x, x ∂μ₀)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ I₀)) =
      ⟨P₀.map (fun ω ↦ (√(k m : ℝ))⁻¹ •
        (∑ j ∈ Finset.range (k m), X_seq j ω - (k m : ℝ) • ∫ ω', X_seq 0 ω' ∂P₀)),
        inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    let T : (Fin (k m) → EuclideanSpace ℝ I₀) → EuclideanSpace ℝ I₀ := fun v ↦
      (√(k m : ℝ))⁻¹ • (∑ j : Fin (k m), v j - (k m : ℝ) • ∫ x, x ∂μ₀)
    have hT_meas : Measurable T := by fun_prop
    have hLaw1 : HasLaw (fun ω (j : Fin (k m)) ↦ Z_arr m ω j)
        (Measure.pi fun _ : Fin (k m) ↦ μ₀) (P m) :=
      (hind m).hasLaw_pi (hident m)
    have hLaw2 : HasLaw (fun ω (j : Fin (k m)) ↦ X_seq j.1 ω)
        (Measure.pi fun _ : Fin (k m) ↦ μ₀) P₀ :=
      (hX_indep.precomp Fin.val_injective).hasLaw_pi fun j ↦ hX_law j.1
    have hmap1 : (P m).map (fun ω ↦ T (fun j ↦ Z_arr m ω j)) =
        (Measure.pi fun _ : Fin (k m) ↦ μ₀).map T := by
      rw [← hLaw1.map_eq, AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable
        hLaw1.aemeasurable]; rfl
    have hmap2 : P₀.map (fun ω ↦ T (fun j ↦ X_seq j.1 ω)) =
        (Measure.pi fun _ : Fin (k m) ↦ μ₀).map T := by
      rw [← hLaw2.map_eq, AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable
        hLaw2.aemeasurable]; rfl
    have heq : (fun ω : ℕ → EuclideanSpace ℝ I₀ ↦ T (fun j ↦ X_seq j.1 ω)) =
        (fun ω ↦ (√(k m : ℝ))⁻¹ •
          (∑ j ∈ Finset.range (k m), X_seq j ω - (k m : ℝ) • ∫ ω', X_seq 0 ω' ∂P₀)) := by
      funext ω; simp only [T, hmean_eq]; congr 2
      exact Fin.sum_univ_eq_sum_range (fun j ↦ X_seq j ω) _
    simpa only [ProbabilityMeasure.coe_mk, T, heq] using hmap1.trans hmap2.symm
  exact hclt_k.tendsto.congr fun m ↦ (hpm m).symm

/-- **Independent multivariate Gaussian sum**: if `U m` and `V m` are independent under `P m`
and converge in distribution to `N(0, S₁)` and `N(0, S₂)` (`S₁, S₂` positive semidefinite),
then `U m + V m` converges in distribution to `N(0, S₁ + S₂)`. -/
lemma tendstoInDistribution_add_multivariateGaussian_of_indepFun
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {Ω₁ Ω₂ Ω' : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω']
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U V : (m : ℕ) → Ω m → EuclideanSpace ℝ I₀}
    {Z₁ : Ω₁ → EuclideanSpace ℝ I₀} {Z₂ : Ω₂ → EuclideanSpace ℝ I₀}
    {W : Ω' → EuclideanSpace ℝ I₀} {S₁ S₂ : Matrix I₀ I₀ ℝ}
    (hIndep : ∀ m, IndepFun (U m) (V m) (P m))
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hU : TendstoInDistribution U atTop Z₁ P P₁)
    (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 S₁) P₁)
    (hV : TendstoInDistribution V atTop Z₂ P P₂)
    (hZ₂ : HasLaw Z₂ (multivariateGaussian 0 S₂) P₂)
    (hW : HasLaw W (multivariateGaussian 0 (S₁ + S₂)) P') :
    TendstoInDistribution (fun m ω ↦ U m ω + V m ω) atTop W P P' := by
  let E := EuclideanSpace ℝ I₀
  let P_lim : Measure (E × E) := (P₁.map Z₁).prod (P₂.map Z₂)
  have : IsProbabilityMeasure (P₁.map Z₁) :=
    (Measure.isProbabilityMeasure_map_iff hZ₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P₂.map Z₂) :=
    (Measure.isProbabilityMeasure_map_iff hZ₂.aemeasurable).mpr inferInstance
  have hPair : TendstoInDistribution (fun m ω ↦ (U m ω, V m ω)) atTop id P P_lim := by
    refine ⟨fun m ↦ (hU.forall_aemeasurable m).prodMk (hV.forall_aemeasurable m),
      aemeasurable_id, ?_⟩
    let μ₁ : ProbabilityMeasure E := ⟨P₁.map Z₁, inferInstance⟩
    let μ₂ : ProbabilityMeasure E := ⟨P₂.map Z₂, inferInstance⟩
    have hprod_tend := (ProbabilityMeasure.continuous_prod (α := E) (β := E)).tendsto
      (μ₁, μ₂) |>.comp (hU.tendsto.prodMk_nhds hV.tendsto)
    have hlim_eq : ProbabilityMeasure.prod μ₁ μ₂ =
        (⟨P_lim.map id, inferInstance⟩ : ProbabilityMeasure (E × E)) := by
      apply Subtype.ext
      change ((ProbabilityMeasure.prod μ₁ μ₂ : ProbabilityMeasure (E × E)) : Measure (E × E)) =
        P_lim.map id
      rw [ProbabilityMeasure.toMeasure_prod, Measure.map_id]
      rfl
    rw [hlim_eq] at hprod_tend
    refine hprod_tend.congr fun m ↦ ProbabilityMeasure.toMeasure_injective ?_
    have hLaw := (hIndep m).hasLaw_prod (hasLaw_map (hU.forall_aemeasurable m))
      (hasLaw_map (hV.forall_aemeasurable m))
    exact (ProbabilityMeasure.toMeasure_prod _ _).trans hLaw.map_eq.symm
  have hSum := hPair.continuous_comp (g := fun p : E × E ↦ p.1 + p.2) continuous_add
  have hconv : P_lim.map (fun p : E × E ↦ p.1 + p.2) = multivariateGaussian 0 (S₁ + S₂) := by
    dsimp [P_lim]
    rw [hZ₁.map_eq, hZ₂.map_eq]
    simpa only [Measure.conv, zero_add] using
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂
  have hpm : (⟨P_lim.map (fun p : E × E ↦ p.1 + p.2), inferInstance⟩ : ProbabilityMeasure E) =
      ⟨P'.map W, inferInstance⟩ :=
    Subtype.ext (hconv.trans hW.map_eq.symm)
  exact ⟨hSum.forall_aemeasurable, hW.aemeasurable, hpm ▸ hSum.tendsto⟩

end Helpers

end Papers.arxiv_2405_15415
