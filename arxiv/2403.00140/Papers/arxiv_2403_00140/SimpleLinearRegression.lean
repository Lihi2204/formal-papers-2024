module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.MomentAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Simple Linear Regression ($d = 1$): Closed-Form Moment Estimators and Asymptotic Normality

This module formalizes Section 5 (*"The particular case of simple linear regression"*) and the
proof of `\label{lem:d=1}` in Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot,
*"Bootstrap inference for linear regression between variables that are never jointly observed:
application in in vivo experiments"*, `arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.hasFullDesignRank_fin_one_iff`,
  `Papers.arxiv_2403_00140.weightedVar1D_nonneg`,
  `Papers.arxiv_2403_00140.weightedVar1D_pos_of_ne`,
  `Papers.arxiv_2403_00140.weightedVar1D_pos_iff`,
  `Papers.arxiv_2403_00140.weightedVar1D_eq_sum_sq_sub`,
  `Papers.arxiv_2403_00140.weightedCov1D_eq_sum_centered`: identifiability equivalence and
  weighted sample-moment identities in dimension $d = 1$.
- `Papers.arxiv_2403_00140.momentMap_fin_one_eq_joinBeta`,
  `Papers.arxiv_2403_00140.momentMap_fin_one_zero_eq`,
  `Papers.arxiv_2403_00140.momentMap_fin_one_one_eq`,
  `Papers.arxiv_2403_00140.momentBetaEst_fin_one_zero_eq`,
  `Papers.arxiv_2403_00140.momentBetaEst_fin_one_one_eq`,
  `Papers.arxiv_2403_00140.simpleSlopeEst_true_eq`,
  `Papers.arxiv_2403_00140.simpleInterceptEst_true_eq`: closed-form reduction of `momentMap` and
  `momentBetaEst` to `simpleInterceptEst` and `simpleSlopeEst` and population exactness.
- `Papers.arxiv_2403_00140.simpleSlopeGradVec`,
  `Papers.arxiv_2403_00140.hasFDerivAt_simpleSlopeEst`,
  `Papers.arxiv_2403_00140.momentMapJacobian_fin_one_row_one_eq`,
  `Papers.arxiv_2403_00140.momentMapJacobian_fin_one_row_one`,
  `Papers.arxiv_2403_00140.momentAsympCov_fin_one_one_eq_simpleSlopeAsympVar`,
  `Papers.arxiv_2403_00140.simpleSlopeAsympVar_nonneg`,
  `Papers.arxiv_2403_00140.condCovX_diag_nonneg`,
  `Papers.arxiv_2403_00140.simpleSlopeAsympVar_cond_nonneg`,
  `Papers.arxiv_2403_00140.simpleSlopeAsympVar_pos`: explicit slope gradient $\nabla g$,
  Jacobian row correspondence, explicit asymptotic slope variance $\sigma_{\beta_1}^2$, and
  strict positivity under non-degenerate residual variance.
- `Papers.arxiv_2403_00140.lem_d_eq_one`: univariate Gaussian asymptotic normality
  $\sqrt{n + 1}(\widehat{\beta}_1 - \beta_1) \rightsquigarrow \mathcal{N}(0, \sigma_{\beta_1}^2)$
  together with full design rank identifiability.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `Vivo_LR_11-24.tex:284-297`: `hasFullDesignRank_fin_one_iff`, `weightedVar1D_pos_of_ne`,
  `weightedVar1D_pos_iff`, `weightedVar1D_eq_sum_sq_sub`, `weightedCov1D_eq_sum_centered`,
  `momentMap_fin_one_eq_joinBeta`, `momentMap_fin_one_zero_eq`, `momentMap_fin_one_one_eq`,
  `momentBetaEst_fin_one_zero_eq`, `momentBetaEst_fin_one_one_eq`, `simpleSlopeEst_true_eq`,
  `simpleInterceptEst_true_eq`.
- `\label{lem:d=1}` (`Vivo_LR_11-24.tex:301-313, 764-802`): `simpleSlopeGradVec`,
  `hasFDerivAt_simpleSlopeEst`, `momentMapJacobian_fin_one_row_one_eq`,
  `momentMapJacobian_fin_one_row_one`, `momentAsympCov_fin_one_one_eq_simpleSlopeAsympVar`,
  `simpleSlopeAsympVar_pos`, `lem_d_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

section IdentifiabilityAndClosedForm

/-- For $d = 1$, the full-column-rank identifiability condition $\mathbf{H}_1$ holds if and only
if at least two groups have distinct covariate means $\mu_X^j \neq \mu_X^k$. -/
theorem hasFullDesignRank_fin_one_iff {K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin 1)} :
    HasFullDesignRank μX ↔ ∃ j k : Fin K, μX j 0 ≠ μX k 0 := by
  rw [hasFullDesignRank_iff_injective]
  constructor
  · intro hinj
    by_contra hcon
    push Not at hcon
    let c : ℝ := if hK : 0 < K then μX ⟨0, hK⟩ 0 else 0
    have hconst : ∀ m : Fin K, μX m 0 = c := fun m ↦ by
      dsimp only [c]
      split_ifs with h0
      · exact hcon m ⟨0, h0⟩
      · exact absurd (Nat.pos_of_ne_zero (Fin.pos m).ne') h0
    have hv : (augDesignMatrix μX).mulVec ![-c, 1] = (augDesignMatrix μX).mulVec 0 := by
      ext m
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [Fin.sum_univ_two]
      simp only [augDesignMatrix_apply_zero, Matrix.cons_val_zero,
        show (1 : Fin (1 + 1)) = Fin.succ (0 : Fin 1) from rfl, augDesignMatrix_apply_succ,
        hconst m, show ![-c, 1] (Fin.succ (0 : Fin 1)) = (1 : ℝ) from rfl]
      ring
    have heq := congrFun (hinj hv) 1
    simp only [Matrix.cons_val_one, Pi.zero_apply] at heq
    exact one_ne_zero heq
  · rintro ⟨j, k, hjk⟩ v₁ v₂ hv
    have hj := congrFun hv j
    have hk := congrFun hv k
    simp only [Matrix.mulVec, dotProduct] at hj hk
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hj hk
    simp only [augDesignMatrix_apply_zero, one_mul,
      show (1 : Fin (1 + 1)) = Fin.succ (0 : Fin 1) from rfl, augDesignMatrix_apply_succ] at hj hk
    change v₁ 0 + μX j 0 * v₁ 1 = v₂ 0 + μX j 0 * v₂ 1 at hj
    change v₁ 0 + μX k 0 * v₁ 1 = v₂ 0 + μX k 0 * v₂ 1 at hk
    have h1 : v₁ 1 = v₂ 1 := by
      have hmul : (μX j 0 - μX k 0) * (v₁ 1 - v₂ 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hjk))
    have h0 : v₁ 0 = v₂ 0 := by
      rw [h1] at hj
      linarith [hj]
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Weighted between-group variance `weightedVar1D w μ` is nonnegative whenever all weights are
nonnegative. -/
theorem weightedVar1D_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (μ : Fin K → ℝ) :
    0 ≤ weightedVar1D w μ := by
  rw [weightedVar1D_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Under strictly positive weights $w_k > 0$, the weighted variance $\mathrm{Var}_w(\mu)$ is
strictly positive whenever $\mu_j \neq \mu_k$ for some pair of groups $j, k$. -/
theorem weightedVar1D_pos_of_ne {K : ℕ} {w μ : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hne : ∃ j k : Fin K, μ j ≠ μ k) :
    0 < weightedVar1D w μ := by
  obtain ⟨j, k, hjk⟩ := hne
  rw [weightedVar1D_apply]
  have hi : ∃ i : Fin K, μ i - weightedMean1D w μ ≠ 0 := by
    by_cases hj : μ j - weightedMean1D w μ = 0
    · refine ⟨k, fun hk ↦ hjk ?_⟩
      linarith
    · exact ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hi
  exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hw m).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

/-- Under strictly positive weights $w_k > 0$ summing to $1$, $\mathrm{Var}_w(\mu) > 0$ holds if
and only if $\mu$ takes at least two distinct values across groups. -/
theorem weightedVar1D_pos_iff {K : ℕ} {w μ : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k : Fin K, w k = 1) :
    0 < weightedVar1D w μ ↔ ∃ j k : Fin K, μ j ≠ μ k := by
  refine ⟨fun hpos ↦ ?_, weightedVar1D_pos_of_ne hw⟩
  by_contra hcon
  push Not at hcon
  have hzero : weightedVar1D w μ = 0 := by
    rw [weightedVar1D_apply]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · let k₀ : Fin K := ⟨0, hK⟩
      have hmean : weightedMean1D w μ = μ k₀ := by
        rw [weightedMean1D_apply]
        calc
          ∑ k : Fin K, w k * μ k = ∑ k : Fin K, w k * μ k₀ :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hcon k k₀]
          _ = (∑ k : Fin K, w k) * μ k₀ := (Finset.sum_mul _ _ _).symm
          _ = μ k₀ := by rw [hw_sum, one_mul]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hmean, hcon k k₀, sub_self, sq, mul_zero, mul_zero]
  linarith

/-- Expanded second-moment identity
$\mathrm{Var}_w(\mu) = \sum_{k=1}^K w_k \mu_k^2 - \mu_w^2$ whenever $\sum_{k=1}^K w_k = 1$. -/
theorem weightedVar1D_eq_sum_sq_sub {K : ℕ} {w : Fin K → ℝ} (hw_sum : ∑ k : Fin K, w k = 1)
    (μ : Fin K → ℝ) :
    weightedVar1D w μ = (∑ k : Fin K, w k * μ k ^ 2) - weightedMean1D w μ ^ 2 := by
  rw [weightedVar1D_apply, weightedMean1D_apply]
  set m := ∑ k : Fin K, w k * μ k
  have hterm : ∀ k : Fin K,
      w k * (μ k - m) ^ 2 = w k * μ k ^ 2 - 2 * m * (w k * μ k) + m ^ 2 * w k :=
    fun k ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
  change _ - 2 * m * m + m ^ 2 * 1 = _
  ring

/-- Centered product identity
$\mathrm{Cov}_w(X, Y) = \sum_{k=1}^K w_k (\mu_X^k - \mu_{X,w})(\mu_Y^k - \mu_{Y,w})$
whenever $\sum_{k=1}^K w_k = 1$. -/
theorem weightedCov1D_eq_sum_centered {K : ℕ} {w : Fin K → ℝ} (hw_sum : ∑ k : Fin K, w k = 1)
    (μX μY : Fin K → ℝ) :
    weightedCov1D w μX μY =
      ∑ k : Fin K, w k * (μX k - weightedMean1D w μX) * (μY k - weightedMean1D w μY) := by
  rw [weightedCov1D_apply, weightedMean1D_apply, weightedMean1D_apply]
  set mX := ∑ k : Fin K, w k * μX k
  set mY := ∑ k : Fin K, w k * μY k
  have hterm : ∀ k : Fin K,
      w k * (μX k - mX) * (μY k - mY) =
        w k * μX k * μY k - mY * (w k * μX k) - mX * (w k * μY k) + mX * mY * w k :=
    fun k ↦ by ring
  symm
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
  change _ - mY * mX - mX * mY + mX * mY * 1 = _
  ring

private lemma weightedGram_mulVec_joinBeta_simple {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k : Fin K, w k = 1) (hRank : HasFullDesignRank μX) (μY : Fin K → ℝ) :
    weightedGram w μX *ᵥ
        (joinBeta (simpleInterceptEst w (fun k ↦ μX k 0) μY)
          (WithLp.toLp 2 ![simpleSlopeEst w (fun k ↦ μX k 0) μY])).ofLp =
      (augDesignMatrix μX)ᵀ *ᵥ (Matrix.diagonal w *ᵥ μY) := by
  let μX₁ : Fin K → ℝ := fun k ↦ μX k 0
  let b₁ : ℝ := simpleSlopeEst w μX₁ μY
  let b₀ : ℝ := simpleInterceptEst w μX₁ μY
  let γ : EuclideanSpace ℝ (Fin 2) := joinBeta b₀ (WithLp.toLp 2 ![b₁])
  have hvar_pos : 0 < weightedVar1D w μX₁ :=
    weightedVar1D_pos_of_ne hw (hasFullDesignRank_fin_one_iff.mp hRank)
  have hb₀ : b₀ = weightedMean1D w μY - b₁ * weightedMean1D w μX₁ :=
    simpleInterceptEst_apply w μX₁ μY
  have hb₁_mul : b₁ * weightedVar1D w μX₁ = weightedCov1D w μX₁ μY := by
    dsimp only [b₁]
    rw [simpleSlopeEst_apply]
    exact div_mul_cancel₀ _ hvar_pos.ne'
  have hγ_row (k : Fin K) : (augDesignMatrix μX *ᵥ γ.ofLp) k = b₀ + b₁ * μX₁ k := by
    rw [augDesignMatrix_mulVec_ofLp_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [γ, b₀, b₁, μX₁, RCLike.inner_apply, conj_trivial]
    ring
  rw [weightedGram_def]
  change ((augDesignMatrix μX)ᵀ * Matrix.diagonal w * augDesignMatrix μX) *ᵥ γ.ofLp =
    (augDesignMatrix μX)ᵀ *ᵥ (Matrix.diagonal w *ᵥ μY)
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext i
  rw [Matrix.mulVec, Matrix.mulVec]
  simp only [dotProduct, Matrix.transpose_apply, Matrix.mulVec_diagonal, hγ_row]
  fin_cases i
  · simp only [Fin.zero_eta, augDesignMatrix_apply_zero, one_mul, mul_add, Finset.sum_add_distrib]
    have hmeanX : ∑ k : Fin K, w k * μX₁ k = weightedMean1D w μX₁ :=
      (weightedMean1D_apply w μX₁).symm
    have hmeanY : ∑ k : Fin K, w k * μY k = weightedMean1D w μY :=
      (weightedMean1D_apply w μY).symm
    rw [show (∑ k : Fin K, w k * (b₁ * μX₁ k)) = b₁ * ∑ k : Fin K, w k * μX₁ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      show (∑ k : Fin K, w k * b₀) = (∑ k : Fin K, w k) * b₀ by rw [Finset.sum_mul],
      hw_sum, one_mul, hmeanX, hmeanY, hb₀]
    ring
  · have hsucc : (⟨1, by decide⟩ : Fin (1 + 1)) = Fin.succ (0 : Fin 1) := rfl
    simp only [hsucc, augDesignMatrix_apply_succ]
    change ∑ k : Fin K, μX₁ k * (w k * (b₀ + b₁ * μX₁ k)) = ∑ k : Fin K, μX₁ k * (w k * μY k)
    have hsplit : ∑ k : Fin K, μX₁ k * (w k * (b₀ + b₁ * μX₁ k)) =
        b₀ * weightedMean1D w μX₁ + b₁ * ∑ k : Fin K, w k * μX₁ k ^ 2 := by
      simp_rw [show ∀ k : Fin K, μX₁ k * (w k * (b₀ + b₁ * μX₁ k)) =
          b₀ * (w k * μX₁ k) + b₁ * (w k * μX₁ k ^ 2) from fun k ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, weightedMean1D_apply]
    have hsq : ∑ k : Fin K, w k * μX₁ k ^ 2 = weightedVar1D w μX₁ + weightedMean1D w μX₁ ^ 2 := by
      rw [weightedVar1D_eq_sum_sq_sub hw_sum]
      ring
    have hcov : weightedCov1D w μX₁ μY =
        (∑ k : Fin K, μX₁ k * (w k * μY k)) - weightedMean1D w μX₁ * weightedMean1D w μY := by
      rw [weightedCov1D_apply]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hsq, hb₀]
    linarith [hb₁_mul, hcov]

/-- Under strictly positive weights summing to $1$ and $\mathbf{H}_1$, the $d = 1$ moment mapping
`momentMap w μX μY` equals `(simpleInterceptEst, simpleSlopeEst)`. -/
theorem momentMap_fin_one_eq_joinBeta {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k : Fin K, w k = 1) (hRank : HasFullDesignRank μX) (μY : Fin K → ℝ) :
    momentMap w μX μY =
      joinBeta (simpleInterceptEst w (fun k ↦ μX k 0) μY)
        (WithLp.toLp 2 ![simpleSlopeEst w (fun k ↦ μX k 0) μY]) := by
  have hdet : IsUnit (weightedGram w μX).det :=
    isUnit_det_weightedGram_of_hasFullDesignRank hw hRank
  rw [momentMap_def, ← weightedGram_mulVec_joinBeta_simple hw hw_sum hRank μY,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Intercept coordinate of `momentMap` in simple linear regression ($d = 1$). -/
theorem momentMap_fin_one_zero_eq {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k : Fin K, w k = 1) (hRank : HasFullDesignRank μX) (μY : Fin K → ℝ) :
    momentMap w μX μY 0 = simpleInterceptEst w (fun k ↦ μX k 0) μY := by
  rw [momentMap_fin_one_eq_joinBeta hw hw_sum hRank μY, joinBeta_zero]

/-- Slope coordinate of `momentMap` in simple linear regression ($d = 1$). -/
theorem momentMap_fin_one_one_eq {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k : Fin K, w k = 1) (hRank : HasFullDesignRank μX) (μY : Fin K → ℝ) :
    momentMap w μX μY 1 = simpleSlopeEst w (fun k ↦ μX k 0) μY := by
  rw [momentMap_fin_one_eq_joinBeta hw hw_sum hRank μY,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, joinBeta_succ]
  rfl

/-- Closed-form intercept coordinate of the empirical moment estimator `momentBetaEst` in simple
linear regression ($d = 1$). -/
theorem momentBetaEst_fin_one_zero_eq {K : ℕ} {nx ny : Fin K → ℕ} {w : Fin K → ℝ}
    {xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1)
    (hRank : HasFullDesignRank (sampleGroupMeanX xSample))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    momentBetaEst w xSample ySample 0 =
      simpleInterceptEst w (fun k ↦ sampleGroupMeanX xSample k 0) (sampleGroupMeanY ySample) := by
  rw [momentBetaEst_def, momentMap_fin_one_zero_eq hw hw_sum hRank]

/-- Closed-form slope coordinate of the empirical moment estimator `momentBetaEst` in simple linear
regression ($d = 1$). -/
theorem momentBetaEst_fin_one_one_eq {K : ℕ} {nx ny : Fin K → ℕ} {w : Fin K → ℝ}
    {xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1)
    (hRank : HasFullDesignRank (sampleGroupMeanX xSample))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    momentBetaEst w xSample ySample 1 =
      simpleSlopeEst w (fun k ↦ sampleGroupMeanX xSample k 0) (sampleGroupMeanY ySample) := by
  rw [momentBetaEst_def, momentMap_fin_one_one_eq hw hw_sum hRank]

/-- Population exactness of `simpleSlopeEst`: evaluating the simple slope formula at the true
conditional group means recovers $\beta_1$. -/
theorem simpleSlopeEst_true_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin 1)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hne : ∃ j k : Fin K, condMeanX P X G j 0 ≠ condMeanX P X G k 0)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1) :
    simpleSlopeEst w (fun k ↦ condMeanX P X G k 0) (condMeanY P Y G) = β 1 := by
  have hRank : HasFullDesignRank (condMeanX P X G) := hasFullDesignRank_fin_one_iff.mpr hne
  have hβ := mm_ident_beta_weighted h hX hRank hw
  rw [← momentMap_fin_one_one_eq hw hw_sum hRank (condMeanY P Y G)]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hβ.symm

/-- Population exactness of `simpleInterceptEst`: evaluating the simple intercept formula at the
true conditional group means recovers $\beta_0$. -/
theorem simpleInterceptEst_true_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin 1)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hne : ∃ j k : Fin K, condMeanX P X G j 0 ≠ condMeanX P X G k 0)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1) :
    simpleInterceptEst w (fun k ↦ condMeanX P X G k 0) (condMeanY P Y G) = β 0 := by
  have hRank : HasFullDesignRank (condMeanX P X G) := hasFullDesignRank_fin_one_iff.mpr hne
  have hβ := mm_ident_beta_weighted h hX hRank hw
  rw [← momentMap_fin_one_zero_eq hw hw_sum hRank (condMeanY P Y G)]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hβ.symm

end IdentifiabilityAndClosedForm

section GradientAndAsymptoticVariance

/-- Explicit gradient vector $\nabla g \in \mathbb{R}^{K + K}$ of the simple linear regression slope
functional $g(\mu_X^1, \dots, \mu_X^K, \mu_Y^1, \dots, \mu_Y^K) =
\mathrm{Cov}_w(X, Y) / \mathrm{Var}_w(X)$. -/
noncomputable def simpleSlopeGradVec {K : ℕ} (w μX μY : Fin K → ℝ) :
    EuclideanSpace ℝ ((Σ _ : Fin K, Fin 1) ⊕ Fin K) :=
  WithLp.toLp 2 (Sum.elim
    (fun p : Σ _ : Fin K, Fin 1 ↦
      w p.1 * (μY p.1 - weightedMean1D w μY) / weightedVar1D w μX -
        2 * w p.1 * (μX p.1 - weightedMean1D w μX) * weightedCov1D w μX μY /
          (weightedVar1D w μX) ^ 2)
    (fun k : Fin K ↦ w k * (μX k - weightedMean1D w μX) / weightedVar1D w μX))

/-- Defining formula for `simpleSlopeGradVec`. -/
lemma simpleSlopeGradVec_def {K : ℕ} (w μX μY : Fin K → ℝ) :
    simpleSlopeGradVec w μX μY =
      WithLp.toLp 2 (Sum.elim
        (fun p : Σ _ : Fin K, Fin 1 ↦
          w p.1 * (μY p.1 - weightedMean1D w μY) / weightedVar1D w μX -
            2 * w p.1 * (μX p.1 - weightedMean1D w μX) * weightedCov1D w μX μY /
              (weightedVar1D w μX) ^ 2)
        (fun k : Fin K ↦ w k * (μX k - weightedMean1D w μX) / weightedVar1D w μX)) := by
  rfl

/-- Coordinate evaluation of `simpleSlopeGradVec` on the $\mu_X$ block. -/
@[simp]
lemma simpleSlopeGradVec_inl {K : ℕ} (w μX μY : Fin K → ℝ) (p : Σ _ : Fin K, Fin 1) :
    simpleSlopeGradVec w μX μY (Sum.inl p) =
      w p.1 * (μY p.1 - weightedMean1D w μY) / weightedVar1D w μX -
        2 * w p.1 * (μX p.1 - weightedMean1D w μX) * weightedCov1D w μX μY /
          (weightedVar1D w μX) ^ 2 := by
  rfl

/-- Coordinate evaluation of `simpleSlopeGradVec` on the $\mu_Y$ block. -/
@[simp]
lemma simpleSlopeGradVec_inr {K : ℕ} (w μX μY : Fin K → ℝ) (k : Fin K) :
    simpleSlopeGradVec w μX μY (Sum.inr k) =
      w k * (μX k - weightedMean1D w μX) / weightedVar1D w μX := by
  rfl

/-- Explicit Fréchet differentiability of the packed simple-slope functional
`z ↦ simpleSlopeEst w (fun k ↦ z (Sum.inl ⟨k, 0⟩)) (fun k ↦ z (Sum.inr k))` with gradient
`simpleSlopeGradVec w μX μY` at any point satisfying `∑ k, w k = 1` and
`0 < weightedVar1D w μX`. -/
theorem hasFDerivAt_simpleSlopeEst {K : ℕ} {w μX μY : Fin K → ℝ}
    (hw_sum : ∑ k : Fin K, w k = 1) (hVar : 0 < weightedVar1D w μX) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ ((Σ _ : Fin K, Fin 1) ⊕ Fin K) ↦
        simpleSlopeEst w (fun k ↦ z (Sum.inl ⟨k, 0⟩)) (fun k ↦ z (Sum.inr k)))
      (innerSL ℝ (simpleSlopeGradVec w μX μY))
      (WithLp.toLp 2 (Sum.elim (fun p : Σ _ : Fin K, Fin 1 ↦ μX p.1) μY)) := by
  let E := EuclideanSpace ℝ ((Σ _ : Fin K, Fin 1) ⊕ Fin K)
  let z₀ : E := WithLp.toLp 2 (Sum.elim (fun p : Σ _ : Fin K, Fin 1 ↦ μX p.1) μY)
  let px (k : Fin K) : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, (0 : Fin 1)⟩)
  let py (k : Fin K) : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k)
  have hpx_val (k : Fin K) : px k z₀ = μX k := rfl
  have hpy_val (k : Fin K) : py k z₀ = μY k := rfl
  let dmX : E →L[ℝ] ℝ := ∑ k : Fin K, w k • px k
  let dmY : E →L[ℝ] ℝ := ∑ k : Fin K, w k • py k
  have hmeanX : HasFDerivAt (fun z : E ↦ weightedMean1D w fun k ↦ px k z) dmX z₀ := by
    simp_rw [weightedMean1D_apply]
    exact HasFDerivAt.fun_sum fun k _ ↦ (px k).hasFDerivAt.const_mul (w k)
  have hmeanY : HasFDerivAt (fun z : E ↦ weightedMean1D w fun k ↦ py k z) dmY z₀ := by
    simp_rw [weightedMean1D_apply]
    exact HasFDerivAt.fun_sum fun k _ ↦ (py k).hasFDerivAt.const_mul (w k)
  have hmeanX_val : (weightedMean1D w fun k ↦ px k z₀) = weightedMean1D w μX := by
    simp [weightedMean1D_apply, hpx_val]
  have hmeanY_val : (weightedMean1D w fun k ↦ py k z₀) = weightedMean1D w μY := by
    simp [weightedMean1D_apply, hpy_val]
  let dnum : E →L[ℝ] ℝ :=
    (∑ k : Fin K, ((w k * μX k) • py k + (w k * μY k) • px k)) -
      (weightedMean1D w μX • dmY + weightedMean1D w μY • dmX)
  have hnum : HasFDerivAt
      (fun z : E ↦ weightedCov1D w (fun k ↦ px k z) (fun k ↦ py k z)) dnum z₀ := by
    simp_rw [weightedCov1D_apply]
    refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).sub (hmeanX.mul hmeanY |>.congr_fderiv ?_)
    · have hprod := (((px k).hasFDerivAt (x := z₀)).const_mul (w k)).mul
        ((py k).hasFDerivAt (x := z₀))
      refine hprod.congr_fderiv ?_
      ext h
      simp [hpx_val k, hpy_val k]
      ring
    · ext h
      simp [hpx_val, hpy_val]
  let dden : E →L[ℝ] ℝ :=
    ∑ k : Fin K, (w k * (2 * (μX k - weightedMean1D w μX))) • (px k - dmX)
  have hden : HasFDerivAt (fun z : E ↦ weightedVar1D w fun k ↦ px k z) dden z₀ := by
    simp_rw [weightedVar1D_apply]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hsq := ((px k).hasFDerivAt.sub hmeanX).pow 2
    have hmul := hsq.const_mul (w k)
    refine hmul.congr_fderiv ?_
    ext h
    simp [hpx_val]
    ring
  have hden_val : (weightedVar1D w fun k ↦ px k z₀) = weightedVar1D w μX := by
    simp [weightedVar1D_apply, weightedMean1D_apply, hpx_val]
  have hnum_val : (weightedCov1D w (fun k ↦ px k z₀) (fun k ↦ py k z₀)) =
      weightedCov1D w μX μY := by
    simp [weightedCov1D_apply, weightedMean1D_apply, hpx_val, hpy_val]
  have hden_ne : (weightedVar1D w fun k ↦ px k z₀) ≠ 0 := hden_val ▸ hVar.ne'
  have hquot := hnum.mul ((hasFDerivAt_inv hden_ne).comp z₀ hden)
  have hsimp_fun : (fun z : E ↦
      simpleSlopeEst w (fun k ↦ z (Sum.inl ⟨k, 0⟩)) (fun k ↦ z (Sum.inr k))) =
      fun z : E ↦ weightedCov1D w (fun k ↦ px k z) (fun k ↦ py k z) *
        (weightedVar1D w fun k ↦ px k z)⁻¹ := by
    ext z
    rw [simpleSlopeEst_apply, div_eq_mul_inv]
    rfl
  rw [hsimp_fun]
  refine hquot.congr_fderiv ?_
  ext h
  have hpx_h (k : Fin K) : px k h = h (Sum.inl ⟨k, 0⟩) := rfl
  have hpy_h (k : Fin K) : py k h = h (Sum.inr k) := rfl
  have hdmX_sum : ∑ k : Fin K, w k * (μX k - weightedMean1D w μX) * dmX h = 0 := by
    have hzero : ∑ k : Fin K, w k * (μX k - weightedMean1D w μX) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      rw [← weightedMean1D_apply, sub_self]
    rw [← Finset.sum_mul, hzero, zero_mul]
  have hdnum_eval : dnum h =
      (∑ k : Fin K, w k * (μY k - weightedMean1D w μY) * h (Sum.inl ⟨k, 0⟩)) +
        ∑ k : Fin K, w k * (μX k - weightedMean1D w μX) * h (Sum.inr k) := by
    simp only [dnum, dmX, dmY, sub_apply, add_apply, sum_apply, smul_apply, smul_eq_mul,
      hpx_h, hpy_h, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdden_eval : dden h =
      2 * ∑ k : Fin K, w k * (μX k - weightedMean1D w μX) * h (Sum.inl ⟨k, 0⟩) := by
    simp only [dden, sum_apply, smul_apply, sub_apply, smul_eq_mul, hpx_h]
    simp_rw [show ∀ k : Fin K,
        w k * (2 * (μX k - weightedMean1D w μX)) * (h (Sum.inl ⟨k, 0⟩) - dmX h) =
          2 * (w k * (μX k - weightedMean1D w μX) * h (Sum.inl ⟨k, 0⟩)) -
            2 * (w k * (μX k - weightedMean1D w μX) * dmX h) from fun k ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hdmX_sum, mul_zero, sub_zero]
  have hinner_eval :
      (innerSL ℝ (simpleSlopeGradVec w μX μY)) h =
        (weightedVar1D w μX)⁻¹ *
            (∑ k : Fin K, w k * (μY k - weightedMean1D w μY) * h (Sum.inl ⟨k, 0⟩)) -
          2 * weightedCov1D w μX μY * ((weightedVar1D w μX) ^ 2)⁻¹ *
            (∑ k : Fin K, w k * (μX k - weightedMean1D w μX) * h (Sum.inl ⟨k, 0⟩)) +
          (weightedVar1D w μX)⁻¹ *
            (∑ k : Fin K, w k * (μX k - weightedMean1D w μX) * h (Sum.inr k)) := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, simpleSlopeGradVec_inl,
      simpleSlopeGradVec_inr, div_eq_mul_inv, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hnum_val, hden_val, hdnum_eval,
    hdden_eval]
  rw [hinner_eval]
  ring

private lemma momentMatrix_fin_one_row_one {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k : Fin K, w k = 1) (hRank : HasFullDesignRank μX) (k : Fin K) :
    ((weightedGram w μX)⁻¹ * (augDesignMatrix μX)ᵀ * Matrix.diagonal w) 1 k =
      w k * (μX k 0 - weightedMean1D w fun j ↦ μX j 0) /
        weightedVar1D w fun j ↦ μX j 0 := by
  have hsingle := momentMap_fin_one_one_eq hw hw_sum hRank (Pi.single k (1 : ℝ))
  have hlhs : momentMap w μX (Pi.single k (1 : ℝ)) 1 =
      ((weightedGram w μX)⁻¹ * (augDesignMatrix μX)ᵀ * Matrix.diagonal w) 1 k := by
    rw [momentMap_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single]
    simp
  rw [← hlhs, hsingle, simpleSlopeEst_apply]
  congr 1
  rw [weightedCov1D_apply]
  have h1 : ∑ j : Fin K, w j * μX j 0 * (Pi.single k (1 : ℝ) : Fin K → ℝ) j = w k * μX k 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have h2 : weightedMean1D w (Pi.single k (1 : ℝ)) = w k := by
    rw [weightedMean1D_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [h1, h2]
  ring

/-- Explicit entrywise formula for row `1` (the slope component) of `momentMapJacobian` in simple
linear regression ($d = 1$) under strictly positive weights summing to $1$ and $\mathbf{H}_1$. -/
theorem momentMapJacobian_fin_one_row_one_eq {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} (β : EuclideanSpace ℝ (Fin 2))
    (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1) (hRank : HasFullDesignRank μX)
    (s : (Σ _ : Fin K, Fin 1) ⊕ Fin K) :
    momentMapJacobian w μX β 1 s =
      Sum.elim
        (fun p : Σ _ : Fin K, Fin 1 ↦
          -(w p.1 * (μX p.1 0 - weightedMean1D w fun j ↦ μX j 0) /
              weightedVar1D w fun j ↦ μX j 0) * β 1)
        (fun k : Fin K ↦
          w k * (μX k 0 - weightedMean1D w fun j ↦ μX j 0) /
            weightedVar1D w fun j ↦ μX j 0) s := by
  rcases s with p | k
  · rw [momentMapJacobian_apply, Sum.elim_inl, Sum.elim_inl,
      momentMatrix_fin_one_row_one hw hw_sum hRank p.1]
    have hp2 : p.2 = 0 := Subsingleton.elim p.2 0
    simp [hp2, slopeVec_apply]
  · rw [momentMapJacobian_apply, Sum.elim_inr, Sum.elim_inr,
      momentMatrix_fin_one_row_one hw hw_sum hRank k]

/-- Row `1` of `momentMapJacobian w μX β` coincides entrywise with `simpleSlopeGradVec` whenever
`augDesignMatrix μX *ᵥ β.ofLp = μY` and `∑ k, w k = 1`. -/
theorem momentMapJacobian_fin_one_row_one {K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin 1)} {μY : Fin K → ℝ}
    {β : EuclideanSpace ℝ (Fin 2)} (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1)
    (hRank : HasFullDesignRank μX) (hβ : augDesignMatrix μX *ᵥ β.ofLp = μY)
    (s : (Σ _ : Fin K, Fin 1) ⊕ Fin K) :
    momentMapJacobian w μX β 1 s = simpleSlopeGradVec w (fun k ↦ μX k 0) μY s := by
  let μX₁ : Fin K → ℝ := fun k ↦ μX k 0
  have hvar_pos : 0 < weightedVar1D w μX₁ :=
    weightedVar1D_pos_of_ne hw (hasFullDesignRank_fin_one_iff.mp hRank)
  have hμY_k (k : Fin K) : μY k = β 0 + β 1 * μX₁ k := by
    rw [← hβ, augDesignMatrix_mulVec_ofLp_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [μX₁, RCLike.inner_apply, conj_trivial, slopeVec_apply, mul_comm]
  have hmeanY : weightedMean1D w μY = β 0 + β 1 * weightedMean1D w μX₁ := by
    rw [weightedMean1D_apply]
    simp_rw [hμY_k, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have hs : ∑ k : Fin K, w k * (β 1 * μX₁ k) = β 1 * weightedMean1D w μX₁ := by
      rw [weightedMean1D_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs]
  have hcov : weightedCov1D w μX₁ μY = β 1 * weightedVar1D w μX₁ := by
    rw [weightedCov1D_eq_sum_centered hw_sum]
    simp_rw [show ∀ k : Fin K, μY k - weightedMean1D w μY = β 1 * (μX₁ k - weightedMean1D w μX₁)
        from fun k ↦ by rw [hμY_k k, hmeanY]; ring]
    rw [weightedVar1D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [momentMapJacobian_fin_one_row_one_eq β hw hw_sum hRank s]
  rcases s with p | k
  · simp only [Sum.elim_inl, simpleSlopeGradVec_inl]
    change -(w p.1 * (μX₁ p.1 - weightedMean1D w μX₁) / weightedVar1D w μX₁) * β 1 =
      w p.1 * (μY p.1 - weightedMean1D w μY) / weightedVar1D w μX₁ -
        2 * w p.1 * (μX₁ p.1 - weightedMean1D w μX₁) * weightedCov1D w μX₁ μY /
          (weightedVar1D w μX₁) ^ 2
    rw [hμY_k p.1, hmeanY, hcov]
    field_simp [hvar_pos.ne']
    ring
  · simp only [Sum.elim_inr, simpleSlopeGradVec_inr]

/-- Exact equality between the `(1, 1)` entry of `momentAsympCov` and the explicit univariate
asymptotic variance `simpleSlopeAsympVar` in simple linear regression ($d = 1$). -/
theorem momentAsympCov_fin_one_one_eq_simpleSlopeAsympVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin 1)}
    {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hne : ∃ j k : Fin K, condMeanX P X G j 0 ≠ condMeanX P X G k 0)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1) :
    momentAsympCov P X Y G w β 1 1 =
      simpleSlopeAsympVar w (β 1) (fun k ↦ condMeanX P X G k 0)
        (fun k ↦ condCovX P X G k 0 0) (condVarY P Y G) := by
  have hRank : HasFullDesignRank (condMeanX P X G) := hasFullDesignRank_fin_one_iff.mpr hne
  have hμY : augDesignMatrix (condMeanX P X G) *ᵥ β.ofLp = condMeanY P Y G :=
    augDesignMatrix_mulVec_beta h (hX.integrable one_le_two)
  let J := momentMapJacobian w (condMeanX P X G) β
  let μX₁ : Fin K → ℝ := fun k ↦ condMeanX P X G k 0
  have hJ_grad (s : (Σ _ : Fin K, Fin 1) ⊕ Fin K) :
      J 1 s = simpleSlopeGradVec w μX₁ (condMeanY P Y G) s :=
    momentMapJacobian_fin_one_row_one hw hw_sum hRank hμY s
  have hJ (s : (Σ _ : Fin K, Fin 1) ⊕ Fin K) :
      J 1 s = Sum.elim
        (fun p : Σ _ : Fin K, Fin 1 ↦
          -(w p.1 * (μX₁ p.1 - weightedMean1D w μX₁) / weightedVar1D w μX₁) * β 1)
        (fun k : Fin K ↦
          w k * (μX₁ k - weightedMean1D w μX₁) / weightedVar1D w μX₁) s := by
    rw [hJ_grad s, ← momentMapJacobian_fin_one_row_one hw hw_sum hRank hμY s]
    exact momentMapJacobian_fin_one_row_one_eq β hw hw_sum hRank s
  rw [momentAsympCov_def]
  change (J * jointMeanCovMatrix P X Y G * Jᵀ) 1 1 = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hleft (t : (Σ _ : Fin K, Fin 1) ⊕ Fin K) :
      (∑ s : (Σ _ : Fin K, Fin 1) ⊕ Fin K, J 1 s * jointMeanCovMatrix P X Y G s t) =
        Sum.elim
          (fun p : Σ _ : Fin K, Fin 1 ↦
            -(w p.1 * (μX₁ p.1 - weightedMean1D w μX₁) / weightedVar1D w μX₁) * β 1 *
              condCovX P X G p.1 0 0)
          (fun k : Fin K ↦
            (w k * (μX₁ k - weightedMean1D w μX₁) / weightedVar1D w μX₁) * condVarY P Y G k) t := by
    rcases t with ⟨k₂, j₂⟩ | k₂
    · rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      have hj₂ : j₂ = 0 := Subsingleton.elim j₂ 0
      subst hj₂
      have h1 : ∑ k₁ : Fin K, ∑ j₁ : Fin 1,
          J 1 (Sum.inl ⟨k₁, j₁⟩) * jointMeanCovMatrix P X Y G (Sum.inl ⟨k₁, j₁⟩) (Sum.inl ⟨k₂, 0⟩) =
          -(w k₂ * (μX₁ k₂ - weightedMean1D w μX₁) / weightedVar1D w μX₁) * β 1 *
            condCovX P X G k₂ 0 0 := by
        rw [Finset.sum_eq_single k₂]
        · rw [Fin.sum_univ_one]
          simp [hJ]
        · intro k₁ _ hk₁
          rw [Fin.sum_univ_one]
          simp [hk₁]
        · intro hk₂
          exact absurd (Finset.mem_univ k₂) hk₂
      have h2 : ∑ k₁ : Fin K,
          J 1 (Sum.inr k₁) * jointMeanCovMatrix P X Y G (Sum.inr k₁) (Sum.inl ⟨k₂, 0⟩) = 0 := by
        simp
      rw [h1, h2, add_zero, Sum.elim_inl]
    · rw [Fintype.sum_sum_type]
      have h1 : ∑ p : Σ _ : Fin K, Fin 1,
          J 1 (Sum.inl p) * jointMeanCovMatrix P X Y G (Sum.inl p) (Sum.inr k₂) = 0 := by
        simp
      have h2 : ∑ k₁ : Fin K,
          J 1 (Sum.inr k₁) * jointMeanCovMatrix P X Y G (Sum.inr k₁) (Sum.inr k₂) =
          (w k₂ * (μX₁ k₂ - weightedMean1D w μX₁) / weightedVar1D w μX₁) * condVarY P Y G k₂ := by
        rw [Finset.sum_eq_single k₂]
        · simp [hJ]
        · intro k₁ _ hk₁
          simp [hk₁]
        · intro hk₂
          exact absurd (Finset.mem_univ k₂) hk₂
      rw [h1, h2, zero_add, Sum.elim_inr]
  simp_rw [hleft, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one, hJ, Sum.elim_inl,
    Sum.elim_inr]
  rw [← Finset.sum_add_distrib, simpleSlopeAsympVar_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Nonnegativity of `simpleSlopeAsympVar` whenever all within-group variance inputs are
nonnegative. -/
theorem simpleSlopeAsympVar_nonneg {K : ℕ} (w : Fin K → ℝ) (β₁ : ℝ) (μX : Fin K → ℝ)
    {σXSq σYSq : Fin K → ℝ} (hX : ∀ k, 0 ≤ σXSq k) (hY : ∀ k, 0 ≤ σYSq k) :
    0 ≤ simpleSlopeAsympVar w β₁ μX σXSq σYSq := by
  rw [simpleSlopeAsympVar_def]
  refine div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) ?_)
    (sq_nonneg _)) (sq_nonneg _)
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hX k)) (hY k)

/-- Every diagonal entry `condCovX P X G k i i` of the conditional covariate covariance matrix is
nonnegative. -/
theorem condCovX_diag_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) (i : Fin d) :
    0 ≤ condCovX P X G k i i := by
  have := isProbabilityMeasure_cond_group h k
  rw [condCovX_apply, covMatrix_map_apply (memLp_X_cond h hX k) i i, covariance_self]
  · exact variance_nonneg _ _
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (isGroupedLinearModel_iff.mp h).1).aemeasurable

/-- Nonnegativity of the population `simpleSlopeAsympVar` under a grouped linear regression model
with square-integrable covariates `X`. -/
theorem simpleSlopeAsympVar_cond_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin 1)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (1 + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (w : Fin K → ℝ) (β₁ : ℝ) :
    0 ≤ simpleSlopeAsympVar w β₁ (fun k ↦ condMeanX P X G k 0)
      (fun k ↦ condCovX P X G k 0 0) (condVarY P Y G) :=
  simpleSlopeAsympVar_nonneg w β₁ _ (fun k ↦ condCovX_diag_nonneg h hX k 0)
    (fun k ↦ condVarY_apply P Y G k ▸ variance_nonneg _ _)

/-- Strict positivity of the asymptotic slope variance `simpleSlopeAsympVar` under
`IsGroupedLinearModel`, `MemLp X 2 P`, distinct group covariate means, strictly positive weights
summing to $1$, and non-degenerate noise variance `0 < Var[ε; P]`. -/
theorem simpleSlopeAsympVar_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin 1)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hne : ∃ j k : Fin K, condMeanX P X G j 0 ≠ condMeanX P X G k 0)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1)
    (hVar : 0 < Var[ε; P]) :
    0 < simpleSlopeAsympVar w (β 1) (fun k ↦ condMeanX P X G k 0)
      (fun k ↦ condCovX P X G k 0 0) (condVarY P Y G) := by
  rw [← momentAsympCov_fin_one_one_eq_simpleSlopeAsympVar h hX hne hw hw_sum]
  have hRank : HasFullDesignRank (condMeanX P X G) := hasFullDesignRank_fin_one_iff.mpr hne
  have hpd := (posDef_momentAsympCov h hX hRank hw hVar).dotProduct_mulVec_pos
    (x := Pi.single (1 : Fin 2) (1 : ℝ)) fun h0 ↦
      one_ne_zero (by
        rw [← Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ), h0]
        rfl)
  have hdiag : (Pi.single (1 : Fin 2) (1 : ℝ)) ⬝ᵥ
      (momentAsympCov P X Y G w β *ᵥ Pi.single (1 : Fin 2) (1 : ℝ)) =
      momentAsympCov P X Y G w β 1 1 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_two]
    simp
  simpa only [Pi.star_def, star_trivial, hdiag] using hpd

end GradientAndAsymptoticVariance

section SimpleSlopeAsymptoticNormality

private lemma measurable_simpleSlopeEst_prefix {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hX_meas : ∀ k i, Measurable (Xs k i)) (hY_meas : ∀ k i, Measurable (Ys k i))
    (w : Fin K → ℝ) (n : ℕ) :
    Measurable (fun ω ↦ simpleSlopeEst w
      (fun k ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))) := by
  have hmX (k : Fin K) :
      Measurable (fun ω ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
      ((measurable_pi_apply k).comp (measurable_sampleGroupMeanX_prefix hX_meas (fun _ ↦ n + 1)))
  have hmY (k : Fin K) :
      Measurable (fun ω ↦ sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) k) :=
    (measurable_pi_apply k).comp (measurable_sampleGroupMeanY_prefix hY_meas (fun _ ↦ n + 1))
  have hmXw : Measurable (fun ω ↦ weightedMean1D w fun k ↦
      sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0) := by
    simp_rw [weightedMean1D_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hmX k).const_mul (w k)
  have hmYw : Measurable (fun ω ↦ weightedMean1D w
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))) := by
    simp_rw [weightedMean1D_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hmY k).const_mul (w k)
  have hcov : Measurable (fun ω ↦ weightedCov1D w
      (fun k ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))) := by
    simp_rw [weightedCov1D_apply]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦
      ((hmX k).const_mul (w k)).mul (hmY k)).sub (hmXw.mul hmYw)
  have hvar : Measurable (fun ω ↦ weightedVar1D w
      (fun k ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)) := by
    simp_rw [weightedVar1D_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (((hmX k).sub hmXw).pow_const 2).const_mul (w k)
  simp_rw [simpleSlopeEst_apply]
  exact hcov.div hvar

/-- **Simple linear regression identifiability and slope asymptotic normality**:
under a grouped linear regression model with $d = 1$, $K \ge 2$, square-integrable covariates $X$,
two groups with distinct covariate means $\mu_X^j \neq \mu_X^k$, and strictly positive group
weights summing to $1$:
1. the design matrix has full column rank `HasFullDesignRank (condMeanX P X G)` (uniquely
   identifying $\boldsymbol{\beta}$), and
2. under balanced two-cohort sampling, $\sqrt{n + 1}(\widehat{\beta}_1 - \beta_1)$ converges in
   distribution to $\mathcal{N}(0, \sigma_{\beta_1}^2)$ where
   $\sigma_{\beta_1}^2 = \mathrm{simpleSlopeAsympVar}$. -/
theorem lem_d_eq_one
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin 1)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (hK : 2 ≤ K)
    (hne : ∃ j k : Fin K, condMeanX P X G j 0 ≠ condMeanX P X G k 0)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k = 1)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨simpleSlopeAsympVar w (β 1)
      (fun k ↦ condMeanX P X G k 0) (fun k ↦ condCovX P X G k 0 0) (condVarY P Y G),
      simpleSlopeAsympVar_cond_nonneg h hX w (β 1)⟩) P') :
    HasFullDesignRank (condMeanX P X G) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
          (simpleSlopeEst w
            (fun k ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)
            (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω)) - β 1))
        atTop Z (fun _ ↦ Ps) P' := by
  have hRank : HasFullDesignRank (condMeanX P X G) := hasFullDesignRank_fin_one_iff.mpr hne
  refine ⟨hRank, ?_⟩
  have : NeZero K := ⟨by omega⟩
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let S := momentAsympCov P X Y G w β
  have hS : S.PosSemidef := posSemidef_momentAsympCov h hX w
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hcoord : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) 1 - β 1))
      atTop (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫_ℝ) (fun _ ↦ Ps)
      (multivariateGaussian 0 S) := by
    have hclt := (prop_mm_asympt_norm h hX hRank hw hsamp
      (HasLaw.id (μ := multivariateGaussian 0 S))).continuous_comp
      (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫_ℝ) (continuous_id.inner continuous_const)
    have hfun_eq : (fun (n : ℕ) ω ↦
        ⟪√(n + 1 : ℝ) • (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω)
            (prefixY Ys (fun _ ↦ n + 1) ω) - β), u⟫_ℝ) =
        fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
          (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω)
            (prefixY Ys (fun _ ↦ n + 1) ω) 1 - β 1) := by
      ext n ω
      rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u, RCLike.inner_apply, conj_trivial]
    simpa only [Function.comp_def, id_eq, hfun_eq] using hclt
  have hlaw_proj : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫_ℝ)
      (gaussianReal 0 ⟨simpleSlopeAsympVar w (β 1) (fun k ↦ condMeanX P X G k 0)
        (fun k ↦ condCovX P X G k 0 0) (condVarY P Y G),
        simpleSlopeAsympVar_cond_nonneg h hX w (β 1)⟩) (multivariateGaussian 0 S) := by
    have hproj := hasLaw_inner_right_multivariateGaussian hS
      (HasLaw.id (μ := multivariateGaussian 0 S)) u
    have hvar_eq : (⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
        ⟨simpleSlopeAsympVar w (β 1) (fun k ↦ condMeanX P X G k 0)
          (fun k ↦ condCovX P X G k 0 0) (condVarY P Y G),
          simpleSlopeAsympVar_cond_nonneg h hX w (β 1)⟩ := by
      apply NNReal.coe_injective
      have hu : u.ofLp = Pi.single (1 : Fin 2) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [u]
      change u.ofLp ⬝ᵥ S.mulVec u.ofLp = _
      rw [hu, dotProduct, Fin.sum_univ_two]
      simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul, zero_add,
        Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_add,
        Pi.single_eq_same, mul_one, S]
      exact momentAsympCov_fin_one_one_eq_simpleSlopeAsympVar h hX hne hw hw_sum
    rwa [inner_zero_left, hvar_eq] at hproj
  have hZ_proj : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) 1 - β 1))
      atTop Z (fun _ ↦ Ps) P' := by
    have hpm : (⟨(multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫_ℝ),
          (Measure.isProbabilityMeasure_map_iff hlaw_proj.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ :=
      Subtype.ext (hlaw_proj.map_eq.trans hZ.map_eq.symm)
    exact ⟨hcoord.forall_aemeasurable, hZ.aemeasurable, hpm ▸ hcoord.tendsto⟩
  let Xmom (n : ℕ) (ω : Ωs) : ℝ := √((n : ℝ) + 1) *
    (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) 1 - β 1)
  let Ysimp (n : ℕ) (ω : Ωs) : ℝ := √((n : ℝ) + 1) *
    (simpleSlopeEst w
      (fun k ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω)) - β 1)
  have hYsimp_meas (n : ℕ) : Measurable (Ysimp n) :=
    ((measurable_simpleSlopeEst_prefix hs.1 hs.2.1 w n).sub_const _).const_mul _
  have hmin : Tendsto (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1))
      atTop atTop := by
    simpa only [show (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1)) =
        fun m ↦ m + 1 from funext fun m ↦ by rw [minSampleSize_def, Finset.inf'_const, min_self]]
      using tendsto_add_atTop_nat 1
  have hae_diff : ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ Ysimp n ω - Xmom n ω) atTop (𝓝 0) := by
    obtain ⟨j, k, hjk⟩ := hne
    filter_upwards [ae_tendsto_sampleGroupMeanX h (hX.integrable one_le_two) hsamp hmin] with ω hω
    have hj : Tendsto (fun n ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) j 0)
        atTop (𝓝 (condMeanX P X G j 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto _).comp
        (tendsto_pi_nhds.mp hω j)
    have hk : Tendsto (fun n ↦ sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)
        atTop (𝓝 (condMeanX P X G k 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto _).comp
        (tendsto_pi_nhds.mp hω k)
    have hev_ne : ∀ᶠ n in atTop,
        sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) j 0 ≠
          sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0 := by
      have hsub : Tendsto (fun n ↦
          sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) j 0 -
            sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω) k 0)
          atTop (𝓝 (condMeanX P X G j 0 - condMeanX P X G k 0)) := hj.sub hk
      exact (hsub.eventually_ne (sub_ne_zero.mpr hjk)).mono fun n hn ↦ sub_ne_zero.mp hn
    exact tendsto_const_nhds.congr' (hev_ne.mono fun n hn ↦ by
      have hRank_n : HasFullDesignRank (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω)) :=
        hasFullDesignRank_fin_one_iff.mpr ⟨j, k, hn⟩
      dsimp only [Ysimp, Xmom]
      rw [momentBetaEst_fin_one_one_eq hw hw_sum hRank_n, sub_self])
  have hsub_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ Ysimp n ω - Xmom n ω) Ps :=
    ((hYsimp_meas n).sub (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp
      (measurable_momentBetaEst_prefix hs.1 hs.2.1 w (fun _ ↦ n + 1) (fun _ ↦ n + 1))
      |>.sub_const _).const_mul _)).aestronglyMeasurable
  exact tendstoInDistribution_of_tendstoInMeasure_sub Ysimp Z hZ_proj
    (tendstoInMeasure_of_tendsto_ae hsub_meas hae_diff)
    (fun n ↦ (hYsimp_meas n).aemeasurable)

end SimpleSlopeAsymptoticNormality

end Papers.arxiv_2403_00140
