module

public import PaperLib.Statistics.HighDimensional.SoftThresholdRisk
public import Papers.arxiv_2402_00382.Defs

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Soft-Thresholded Ordinary Least Squares Risk Bounds and Design Adaptivity

Non-asymptotic $\ell_2^2$ estimation risk bounds for the soft-thresholded ordinary least-squares
(STOLS) estimator $\hat{\theta}^{\mathsf{STOLS}}_\eta(X, y) =
S_\eta(\hat{\theta}^{\mathsf{OLS}}(X, y))$ over minimum-singular-value design classes
$\mathcal{X}_{n, d}(B)$, diagonal inverse-Gram design classes
$\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$, and weak- and hard-sparsity $\ell_p$ parameter balls
($p \in [0, 1]$), together with design-adaptive threshold selection.

## Main declarations

- **Risk envelope & truncated quadratic supremum**: `Papers.«arxiv-2402.00382».stolsRiskBound`,
  `Papers.«arxiv-2402.00382».stolsRiskBound_nonneg`, `Papers.«arxiv-2402.00382».truncatedQuadSup`,
  `Papers.«arxiv-2402.00382».bddAbove_truncatedQuadSup_image`,
  `Papers.«arxiv-2402.00382».le_truncatedQuadSup`,
  `Papers.«arxiv-2402.00382».truncatedQuadSup_nonneg`.
- **Design-class & envelope bounds**: `Papers.«arxiv-2402.00382».integrable_stolsEstimate_sub_sq`,
  `Papers.«arxiv-2402.00382».integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass`,
  `Papers.«arxiv-2402.00382».integral_stolsEstimate_le_stolsRiskBound`,
  `Papers.«arxiv-2402.00382».sSup_integral_stolsEstimate_diagDesignClass_le`,
  `Papers.«arxiv-2402.00382».sSup_integral_stolsEstimate_le`,
  `Papers.«arxiv-2402.00382».stols_uniform_bound_of_gamma_diagDesignClass`,
  `Papers.«arxiv-2402.00382».stols_uniform_bound_of_gamma`,
  `Papers.«arxiv-2402.00382».truncatedQuadSup_lpQuasiBall_le`,
  `Papers.«arxiv-2402.00382».truncatedQuadSup_lpQuasiBall_zero_eq`.
- **STOLS minimax-rate upper bounds**: `Papers.«arxiv-2402.00382».stols_weak_sparse_risk_le`,
  `Papers.«arxiv-2402.00382».stols_weak_sparse_risk_le_diagDesignClass`,
  `Papers.«arxiv-2402.00382».stols_hard_sparse_risk_le`,
  `Papers.«arxiv-2402.00382».stols_hard_sparse_risk_le_diagDesignClass` (and `integral_*` forms).
- **Design-adaptive STOLS**: `Papers.«arxiv-2402.00382».unnormalizedAdaptiveB`,
  `Papers.«arxiv-2402.00382».adaptiveB`,
  `Papers.«arxiv-2402.00382».adaptiveB_eq_mul_unnormalizedAdaptiveB`,
  `Papers.«arxiv-2402.00382».adaptiveB_pos`, `Papers.«arxiv-2402.00382».mem_designClass_adaptiveB`,
  `Papers.«arxiv-2402.00382».adaptive_stols_unnormalized_hatB_counterexample`,
  `Papers.«arxiv-2402.00382».adaptive_stols_hard_sparse_risk_le`,
  `Papers.«arxiv-2402.00382».adaptive_stols_weak_sparse_risk_le` (and `integral_*` forms).

## Source correspondence

Adapted from Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*
(`arXiv:2402.00382v1`, `https://arxiv.org/abs/2402.00382`, CC0 1.0 Universal public-domain
dedication `https://creativecommons.org/publicdomain/zero/1.0/`), file
`lasso_suboptimality.tex`:
- Section 1.3, Theorem 2(a)–(b): `stols_weak_sparse_risk_le`,
  `stols_weak_sparse_risk_le_diagDesignClass`, `stols_hard_sparse_risk_le`,
  `stols_hard_sparse_risk_le_diagDesignClass` (and pointwise counterparts).
- Section 1.3, Eq. (7): `unnormalizedAdaptiveB`, `adaptiveB`,
  `adaptiveB_eq_mul_unnormalizedAdaptiveB`, `adaptiveB_pos`, `mem_designClass_adaptiveB`,
  `adaptive_stols_unnormalized_hatB_counterexample`, `adaptive_stols_hard_sparse_risk_le`,
  `adaptive_stols_weak_sparse_risk_le` (and pointwise counterparts).
- Section 3.2, Lemma 1: `stolsRiskBound`, `integrable_stolsEstimate_sub_sq`,
  `integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass`,
  `integral_stolsEstimate_le_stolsRiskBound`, `sSup_integral_stolsEstimate_diagDesignClass_le`,
  `sSup_integral_stolsEstimate_le`.
- Section 3.2, Eqs. (11)–(12): `truncatedQuadSup`, `stols_uniform_bound_of_gamma_diagDesignClass`,
  `stols_uniform_bound_of_gamma` (and pointwise counterparts).
- Section 3.2, Lemma 2(a)–(b): `truncatedQuadSup_lpQuasiBall_le`,
  `truncatedQuadSup_lpQuasiBall_zero_eq`.

## Formalization notes

- **Section 1.3, Eq. (7) (lines 316–328) — missing sample normalization in adaptive $\hat{B}$**:
  Line 316 defines $\hat{B} \triangleq \|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}}$ without the
  $1 / n$ factor in $\mathcal{X}_{n, d}(B) = \{X : \frac{1}{n} X^{\mathsf{T}} X \succeq
  \frac{1}{B} I_d\}$, while dividing $\hat{B}$ by $n$ in both $\hat{\eta}$ and
  $6 \frac{\sigma^2 \hat{B}}{n} s \log(e d / s)$. At $n = 100$, $d = 1$, $s = 1$, $\sigma = 1$,
  $B = 100$, $X = e_1 e_1^{\mathsf{T}} \in \mathcal{X}_{100, 1}(100)$ has
  $\|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}} = 1$, yet $X \notin \mathcal{X}_{100, 1}(1)$ and the
  literal adaptive bound equals $6 / 100$ whereas the STOLS risk at $\theta^\star = 2$ is at least
  $48 / 100$ (`adaptive_stols_unnormalized_hatB_counterexample`). Sample normalization via
  $\hat{B} = \|(\frac{1}{n} X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}} =
  n \|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}}$ (`adaptiveB`) restores
  $X \in \mathcal{X}_{n, d}(\hat{B})$ (`mem_designClass_adaptiveB`) and the adaptive bounds
  (`adaptive_stols_hard_sparse_risk_le`, `adaptive_stols_weak_sparse_risk_le`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2402_00382

private lemma ofLp_toEuclideanLin_eq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma norm_toEuclideanLin_sq_eq_dot_gram {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) : ‖A.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← gramMatrix_def, dotProduct_gramMatrix_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (congrFun (ofLp_toEuclideanLin_eq A v) i)

private lemma sSup_image_le_of_forall_le {α : Type*} {s : Set α} {f : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ s, f x ≤ M) : sSup (f '' s) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hM
  · refine csSup_le (hne.image f) ?_; rintro _ ⟨x, hx, rfl⟩; exact hf x hx

private lemma inv_smul_matrix_of_ne_zero {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, Matrix.nonsing_inv_mul _ hA])
  · have hcA : ¬ IsUnit (c • A).det := fun hdet ↦ hA <| by
      rw [show A = c⁻¹ • (c • A) by rw [smul_smul, inv_mul_cancel₀ hc, one_smul], Matrix.det_smul]
      exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))).mul hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-! ### 1. STOLS Risk Envelope and Truncated Quadratic Supremum -/

/-- Non-asymptotic STOLS risk upper envelope $\rho_n(\theta, \eta)$ with
$(\nu_n^\star)^2 = \sigma^2 B / n$. -/
noncomputable def stolsRiskBound (n d : ℕ) (σ B η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-((η / Real.sqrt (σ ^ 2 * B / n)) ^ 2 / 2)) +
    (∑ i : Fin d, min (θ i ^ 2) (σ ^ 2 * B / n)) + (∑ i : Fin d, min (θ i ^ 2) (η ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».stolsRiskBound`. -/
lemma stolsRiskBound_def (n d : ℕ) (σ B η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    stolsRiskBound n d σ B η θ =
      (d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-((η / Real.sqrt (σ ^ 2 * B / n)) ^ 2 / 2)) +
        (∑ i : Fin d, min (θ i ^ 2) (σ ^ 2 * B / n)) + (∑ i : Fin d, min (θ i ^ 2) (η ^ 2)) := by
  rfl

/-- For $0 \le B$, `stolsRiskBound n d σ B η θ` is nonnegative. -/
theorem stolsRiskBound_nonneg (n d : ℕ) (σ : ℝ) {B : ℝ} (hB : 0 ≤ B) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ stolsRiskBound n d σ B η θ := by
  rw [stolsRiskBound_def]
  have hν : 0 ≤ σ ^ 2 * B / (n : ℝ) := div_nonneg (mul_nonneg (sq_nonneg σ) hB) (Nat.cast_nonneg n)
  have h1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hν)
    (Real.exp_pos (-((η / Real.sqrt (σ ^ 2 * B / n)) ^ 2 / 2))).le
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ le_min (sq_nonneg (θ i)) hν
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ le_min (sq_nonneg (θ i)) (sq_nonneg η)]

/-- Truncated quadratic supremum $T(\zeta, \Theta) = \sup_{\theta \in \Theta} \sum_i
\min(\theta_i^2, \zeta^2)$. -/
noncomputable def truncatedQuadSup {d : ℕ} (ζ : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun θ ↦ ∑ i : Fin d, min (θ i ^ 2) (ζ ^ 2)) '' Θ)

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».truncatedQuadSup`. -/
lemma truncatedQuadSup_def {d : ℕ} (ζ : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    truncatedQuadSup ζ Θ = sSup ((fun θ ↦ ∑ i : Fin d, min (θ i ^ 2) (ζ ^ 2)) '' Θ) := by rfl

/-- The image set defining `truncatedQuadSup ζ Θ` is bounded above by $d \zeta^2$. -/
theorem bddAbove_truncatedQuadSup_image {d : ℕ} (ζ : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove ((fun θ ↦ ∑ i : Fin d, min (θ i ^ 2) (ζ ^ 2)) '' Θ) := by
  refine ⟨(d : ℝ) * ζ ^ 2, ?_⟩; rintro _ ⟨θ, -, rfl⟩
  exact (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])

/-- Every $\theta \in \Theta$ satisfies $\sum_i \min(\theta_i^2, \zeta^2) \le T(\zeta, \Theta)$. -/
theorem le_truncatedQuadSup {d : ℕ} (ζ : ℝ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    (∑ i : Fin d, min (θ i ^ 2) (ζ ^ 2)) ≤ truncatedQuadSup ζ Θ :=
  le_csSup (bddAbove_truncatedQuadSup_image ζ Θ) ⟨θ, hθ, rfl⟩

/-- `Papers.«arxiv-2402.00382».truncatedQuadSup` is nonnegative for every $\zeta$ and $\Theta$. -/
theorem truncatedQuadSup_nonneg {d : ℕ} (ζ : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ truncatedQuadSup ζ Θ := by
  rw [truncatedQuadSup_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨θ, -, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ le_min (sq_nonneg _) (sq_nonneg _)

/-! ### 2. Integrability and Uniform Design-Class Risk Bounds for STOLS -/

private lemma abs_softThreshold_sub_self_le_abs (η u : ℝ) :
    |Real.softThreshold η u - u| ≤ |η| := by
  rw [Real.softThreshold_def]
  rcases le_total 0 (u - η) with h1 | h1 <;> rcases le_total 0 (-u - η) with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, show u - η - (-u - η) - u = u by ring]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (neg_le_abs η)
  · rw [max_eq_left h1, max_eq_right h2, show u - η - 0 - u = -η by ring, abs_neg]
  · rw [max_eq_right h1, max_eq_left h2, show 0 - (-u - η) - u = η by ring]
  · rw [max_eq_right h1, max_eq_right h2, show 0 - 0 - u = -u by ring, abs_neg]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self η)

/-- Squared error $\|\hat{\theta}^{\mathsf{STOLS}}_\eta(X, y) - \theta^\star\|_2^2$ is integrable
under `linearRegMeasure X θstar σ` for every $\eta \in \mathbb{R}$. -/
theorem integrable_stolsEstimate_sub_sq {n d : ℕ} (η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun y ↦ ‖stolsEstimate η X y - θstar‖ ^ 2) (linearRegMeasure X θstar σ) := by
  refine ((integrable_const (2 * ((d : ℝ) * η ^ 2))).add
    ((integrable_olsEstimate_sub_sq X θstar σ).const_mul 2)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hdiff : ‖stolsEstimate η X y - olsEstimate X y‖ ^ 2 ≤ (d : ℝ) * η ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    rw [WithLp.ofLp_sub, Pi.sub_apply, stolsEstimate_apply,
      ← sq_abs (Real.softThreshold η _ - _), ← sq_abs η]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_softThreshold_sub_self_le_abs η _)
  set u := ‖stolsEstimate η X y - olsEstimate X y‖; set v := ‖olsEstimate X y - θstar‖
  have htri : ‖stolsEstimate η X y - θstar‖ ≤ u + v := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (stolsEstimate η X y - olsEstimate X y) (olsEstimate X y - θstar)
  nlinarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri, sq_nonneg (u - v)]

private lemma posDef_diag_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (i : Fin d) :
    0 < M i i := by
  classical
  let e : Fin d → ℝ := fun j ↦ if j = i then 1 else 0
  have hne : e ≠ 0 := fun h0 ↦ by
    linarith [show e i = 1 by simp [e], show e i = 0 from congrFun h0 i]
  exact (show star e ⬝ᵥ (M *ᵥ e) = M i i by simp [e, dotProduct, Matrix.mulVec]) ▸
    hM.dotProduct_mulVec_pos hne

private lemma measurable_olsEstimate_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin d) :
    Measurable fun y ↦ (olsEstimate X y) i :=
  ((continuous_apply i).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_olsEstimate X))).measurable

/-- Sharp coordinatewise STOLS risk bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ for
$1 \le n$ and $0 < \sigma, B, \eta$. -/
theorem integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass {n d : ℕ} (hn : 1 ≤ n)
    {σ B η : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hη : 0 < η) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ diagDesignClass n d B) (θstar : EuclideanSpace ℝ (Fin d)) :
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      stolsRiskBound n d σ B η θstar := by
  obtain ⟨hpos, hdiag⟩ := mem_diagDesignClass_iff.mp hX
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (Xᵀ * X)⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hpos
  set νStarSq : ℝ := σ ^ 2 * B / (n : ℝ); have hνStarSq_pos : 0 < νStarSq := by positivity
  set νStar : ℝ := Real.sqrt νStarSq
  have hdecomp : (fun y ↦ ‖stolsEstimate η X y - θstar‖ ^ 2) =
      fun y ↦ ∑ i : Fin d, (Real.softThreshold η (olsEstimate X y i) - θstar i) ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [stolsEstimate_apply]
  have hint_coord : ∀ i : Fin d,
      Integrable (fun y ↦ (Real.softThreshold η (olsEstimate X y i) - θstar i) ^ 2)
        (linearRegMeasure X θstar σ) := fun i ↦ by
    have hmeas_i := measurable_olsEstimate_apply X i
    refine (integrable_stolsEstimate_sub_sq η X θstar σ).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), congrFun hdecomp y]
    exact Finset.single_le_sum
      (f := fun j : Fin d ↦ (Real.softThreshold η (olsEstimate X y j) - θstar j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hdecomp, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  have hcoord : ∀ i : Fin d,
      (∫ y, (Real.softThreshold η (olsEstimate X y i) - θstar i) ^ 2
        ∂linearRegMeasure X θstar σ) ≤ νStarSq * Real.exp (-((η / νStar) ^ 2 / 2)) +
          min (θstar i ^ 2) νStarSq + min (θstar i ^ 2) (η ^ 2) := fun i ↦ by
    have hii_le : (Xᵀ * X)⁻¹ i i ≤ B / (n : ℝ) := by
      have hd_i := hdiag i
      rw [inv_smul_matrix_of_ne_zero (one_div_ne_zero hn_pos.ne'), one_div, inv_inv,
        Matrix.smul_apply, smul_eq_mul] at hd_i
      exact (le_div_iff₀' hn_pos).mpr hd_i
    set viSq : ℝ := σ ^ 2 * (Xᵀ * X)⁻¹ i i
    have hviSq_pos : 0 < viSq := mul_pos (sq_pos_of_pos hσ) (posDef_diag_pos hinv_pos i)
    have hviSq_le : viSq ≤ νStarSq := (mul_le_mul_of_nonneg_left hii_le (sq_nonneg σ)).trans_eq
      (mul_div_assoc (σ ^ 2) B (n : ℝ)).symm
    let vi : ℝ≥0 := ⟨viSq, hviSq_pos.le⟩
    have hint_eq : (∫ y, (Real.softThreshold η (olsEstimate X y i) - θstar i) ^ 2
        ∂linearRegMeasure X θstar σ) =
        ∫ z, (Real.softThreshold η z - θstar i) ^ 2 ∂gaussianReal (θstar i) vi := by
      rw [← map_olsEstimate_apply_linearRegMeasure hpos θstar σ i,
        integral_map (measurable_olsEstimate_apply X i).aemeasurable (by fun_prop)]
    rw [hint_eq, integral_sq_softThreshold_sub_gaussianReal (v := vi) hviSq_pos η (θstar i)]
    set νi : ℝ := Real.sqrt viSq; have hνi_pos : 0 < νi := Real.sqrt_pos.mpr hviSq_pos
    have hνi_sq : νi ^ 2 = viSq := Real.sq_sqrt hviSq_pos.le
    have hjohn := mul_le_mul_of_nonneg_left (softThresholdGaussianRisk_le_exp_add_min_add_min
      (div_nonneg hη.le hνi_pos.le) (θstar i / νi)) hviSq_pos.le
    have hmin1 : viSq * min 1 ((θstar i / νi) ^ 2) = min (θstar i ^ 2) viSq := by
      rw [← hνi_sq, mul_min_of_nonneg _ _ (sq_nonneg νi), mul_one, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 hνi_pos.ne'), min_comm]
    have hmin2 : viSq * min ((η / νi) ^ 2) ((θstar i / νi) ^ 2) = min (θstar i ^ 2) (η ^ 2) := by
      rw [← hνi_sq, mul_min_of_nonneg _ _ (sq_nonneg νi), div_pow, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 hνi_pos.ne'),
        mul_div_cancel₀ _ (pow_ne_zero 2 hνi_pos.ne'), min_comm]
    have hexp_mono : viSq * Real.exp (-((η / νi) ^ 2 / 2)) ≤
        νStarSq * Real.exp (-((η / νStar) ^ 2 / 2)) := by
      refine mul_le_mul hviSq_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hνStarSq_pos.le
      have hdiv := div_le_div_of_nonneg_left hη.le hνi_pos (Real.sqrt_le_sqrt hviSq_le)
      linarith [(sq_le_sq₀ (by positivity) (by positivity)).mpr hdiv]
    have hmul' : viSq * softThresholdGaussianRisk (η / νi) (θstar i / νi) ≤
        viSq * Real.exp (-((η / νi) ^ 2 / 2)) + min (θstar i ^ 2) viSq +
          min (θstar i ^ 2) (η ^ 2) := by simpa only [mul_add, neg_div, hmin1, hmin2] using hjohn
    change viSq * softThresholdGaussianRisk (η / νi) (θstar i / νi) ≤ _
    linarith [min_le_min_left (θstar i ^ 2) hviSq_le]
  refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, stolsRiskBound_def]; ring

/-- Pointwise STOLS risk bound over $\mathcal{X}_{n, d}(B)$ for $1 \le n$ and
$0 < \sigma, B, \eta$. -/
theorem integral_stolsEstimate_le_stolsRiskBound {n d : ℕ} (hn : 1 ≤ n) {σ B η : ℝ} (hσ : 0 < σ)
    (hB : 0 < B) (hη : 0 < η) {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B)
    (θstar : EuclideanSpace ℝ (Fin d)) :
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      stolsRiskBound n d σ B η θstar :=
  integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass hn hσ hB hη
    (designClass_subset_diagDesignClass hn hB hX) θstar

/-- Uniform STOLS risk bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ in supremum form. -/
theorem sSup_integral_stolsEstimate_diagDesignClass_le {n d : ℕ} (hn : 1 ≤ n)
    {σ B η : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hη : 0 < η) (θstar : EuclideanSpace ℝ (Fin d)) :
    sSup ((fun X ↦ ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
      diagDesignClass n d B) ≤ stolsRiskBound n d σ B η θstar :=
  sSup_image_le_of_forall_le (stolsRiskBound_nonneg n d σ hB.le η θstar) fun _ hX ↦
    integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass hn hσ hB hη hX θstar

/-- Uniform STOLS risk bound over $\mathcal{X}_{n, d}(B)$ in supremum form. -/
theorem sSup_integral_stolsEstimate_le {n d : ℕ} (hn : 1 ≤ n)
    {σ B η : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hη : 0 < η) (θstar : EuclideanSpace ℝ (Fin d)) :
    sSup ((fun X ↦ ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
      designClass n d B) ≤ stolsRiskBound n d σ B η θstar :=
  sSup_image_le_of_forall_le (stolsRiskBound_nonneg n d σ hB.le η θstar) fun _ hX ↦
    integral_stolsEstimate_le_stolsRiskBound hn hσ hB hη hX θstar

/-! ### 3. Uniform Parameter-and-Design Envelope and $\ell_p$ Truncated Quadratic Bounds -/

/-- Pointwise parameter-and-design STOLS bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ for
$\eta = \gamma \sqrt{\sigma^2 B / n}$ with $1 \le \gamma$. -/
theorem integral_stols_uniform_bound_of_gamma_diagDesignClass {n d : ℕ} (hn : 1 ≤ n)
    {σ B γ : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hγ : 1 ≤ γ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θstar : EuclideanSpace ℝ (Fin d)} (hθ : θstar ∈ Θ) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ diagDesignClass n d B) :
    let η : ℝ := γ * Real.sqrt (σ ^ 2 * B / n)
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      3 * max ((d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2)) (truncatedQuadSup η Θ) := by
  intro η; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set νStarSq : ℝ := σ ^ 2 * B / (n : ℝ); have hνStarSq_pos : 0 < νStarSq := by positivity
  set νStar : ℝ := Real.sqrt νStarSq; have hνStar_pos : 0 < νStar := Real.sqrt_pos.mpr hνStarSq_pos
  have hη_pos : 0 < η := mul_pos (zero_lt_one.trans_le hγ) hνStar_pos
  have hbase :=
    integral_stolsEstimate_le_stolsRiskBound_of_mem_diagDesignClass hn hσ hB hη_pos hX θstar
  rw [stolsRiskBound_def] at hbase
  set M : ℝ := max ((d : ℝ) * νStarSq * Real.exp (-γ ^ 2 / 2)) (truncatedQuadSup η Θ)
  have ht1 : (d : ℝ) * νStarSq * Real.exp (-((η / νStar) ^ 2 / 2)) ≤ M := by
    rw [mul_div_cancel_right₀ γ hνStar_pos.ne', ← neg_div]; exact le_max_left _ _
  have hν_le_η : νStarSq ≤ η ^ 2 := (Real.sq_sqrt hνStarSq_pos.le).symm.trans_le
    ((sq_le_sq₀ hνStar_pos.le hη_pos.le).mpr (le_mul_of_one_le_left hνStar_pos.le hγ))
  have ht2 : (∑ i : Fin d, min (θstar i ^ 2) νStarSq) ≤ M :=
    (Finset.sum_le_sum fun i _ ↦ min_le_min_left (θstar i ^ 2) hν_le_η).trans
      ((le_truncatedQuadSup η hθ).trans (le_max_right _ _))
  linarith [(le_truncatedQuadSup η hθ).trans
    (le_max_right ((d : ℝ) * νStarSq * Real.exp (-γ ^ 2 / 2)) _)]

/-- Pointwise parameter-and-design STOLS bound over $\mathcal{X}_{n, d}(B)$ for
$\eta = \gamma \sqrt{\sigma^2 B / n}$ with $1 \le \gamma$. -/
theorem integral_stols_uniform_bound_of_gamma {n d : ℕ} (hn : 1 ≤ n) {σ B γ : ℝ} (hσ : 0 < σ)
    (hB : 0 < B) (hγ : 1 ≤ γ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θstar : EuclideanSpace ℝ (Fin d)} (hθ : θstar ∈ Θ) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ designClass n d B) :
    let η : ℝ := γ * Real.sqrt (σ ^ 2 * B / n)
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      3 * max ((d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2)) (truncatedQuadSup η Θ) :=
  integral_stols_uniform_bound_of_gamma_diagDesignClass hn hσ hB hγ hθ
    (designClass_subset_diagDesignClass hn hB hX)

/-- Double-supremum STOLS risk bound over $\Theta$ and $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ for
$\eta = \gamma \sqrt{\sigma^2 B / n}$ with $1 \le \gamma$. -/
theorem stols_uniform_bound_of_gamma_diagDesignClass {n d : ℕ} (hn : 1 ≤ n)
    {σ B γ : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hγ : 1 ≤ γ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    let η : ℝ := γ * Real.sqrt (σ ^ 2 * B / n)
    sSup ((fun θstar ↦ sSup ((fun X ↦
      ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
        diagDesignClass n d B)) '' Θ) ≤
      3 * max ((d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2)) (truncatedQuadSup η Θ) := by
  intro η
  have hM : 0 ≤ 3 * max ((d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2))
      (truncatedQuadSup η Θ) :=
    mul_nonneg (by norm_num) (le_max_of_le_right (truncatedQuadSup_nonneg η Θ))
  exact sSup_image_le_of_forall_le hM fun _ hθ ↦ sSup_image_le_of_forall_le hM fun _ hX ↦
    integral_stols_uniform_bound_of_gamma_diagDesignClass hn hσ hB hγ hθ hX

/-- Double-supremum STOLS risk bound over $\Theta$ and $\mathcal{X}_{n, d}(B)$ for
$\eta = \gamma \sqrt{\sigma^2 B / n}$ with $1 \le \gamma$. -/
theorem stols_uniform_bound_of_gamma {n d : ℕ} (hn : 1 ≤ n)
    {σ B γ : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hγ : 1 ≤ γ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    let η : ℝ := γ * Real.sqrt (σ ^ 2 * B / n)
    sSup ((fun θstar ↦ sSup ((fun X ↦
      ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
        designClass n d B)) '' Θ) ≤
      3 * max ((d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2)) (truncatedQuadSup η Θ) := by
  intro η
  have hM : 0 ≤ 3 * max ((d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2))
      (truncatedQuadSup η Θ) :=
    mul_nonneg (by norm_num) (le_max_of_le_right (truncatedQuadSup_nonneg η Θ))
  exact sSup_image_le_of_forall_le hM fun _ hθ ↦ sSup_image_le_of_forall_le hM fun _ hX ↦
    integral_stols_uniform_bound_of_gamma hn hσ hB hγ hθ hX

/-- Weak-sparsity truncated quadratic upper bound: for $p \in (0, 1]$, $0 < R$, and $0 < \zeta$,
$T(\zeta, B_p(R)) \le R^2 \min((\zeta / R)^2 d, \min((\zeta / R)^{2 - p}, 1))$. -/
theorem truncatedQuadSup_lpQuasiBall_le {d : ℕ} {p R ζ : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hR : 0 < R) (hζ : 0 < ζ) :
    truncatedQuadSup (d := d) ζ (EuclideanSpace.lpQuasiBall p R) ≤
      R ^ 2 * min ((ζ / R) ^ 2 * d) (min ((ζ / R) ^ (2 - p)) 1) := by
  rw [truncatedQuadSup_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, EuclideanSpace.zero_mem_lpQuasiBall hp.1.le hR.le⟩) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  simpa only [Fintype.card_fin] using EuclideanSpace.sum_min_sq_le_of_mem_lpQuasiBall hp hR hζ hθ

/-- Exact hard-sparsity truncated quadratic supremum: for $s \in \{1, \dots, d\}$ and every
$\zeta \in \mathbb{R}$, $T(\zeta, B_0(s)) = \zeta^2 s$. -/
theorem truncatedQuadSup_lpQuasiBall_zero_eq {d s : ℕ} (hs : s ∈ Finset.Icc 1 d) (ζ : ℝ) :
    truncatedQuadSup (d := d) ζ (EuclideanSpace.lpQuasiBall 0 s) = ζ ^ 2 * s := by
  rw [truncatedQuadSup_def]
  obtain ⟨x₀, hx₀, heq⟩ := EuclideanSpace.exists_mem_lpQuasiBall_zero_sum_min_sq_eq
    (ι := Fin d) (by simpa only [Fintype.card_fin] using (Finset.mem_Icc.mp hs).2) ζ
  exact IsGreatest.csSup_eq ⟨⟨x₀, hx₀, heq⟩, fun _ ⟨x, hx, h⟩ ↦
    h ▸ EuclideanSpace.sum_min_sq_le_of_mem_lpQuasiBall_zero ζ hx⟩

/-! ### 4. STOLS Minimax-Rate Upper Bounds under Weak and Hard Sparsity -/

private lemma one_le_log_exp_mul_rpow {d : ℕ} (hd : 1 ≤ d) {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ τ ^ 2) : 1 ≤ Real.log (Real.exp 1 * d * τ ^ p) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (d : ℝ) ^ (-(2 / p)) ≤ τ ^ 2 := by
    simpa only [one_div, Real.rpow_neg hd_pos.le] using hlo
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) h1 (by positivity : 0 ≤ p / 2)
  rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp.ne'],
    Real.rpow_neg_one, ← Real.rpow_two τ, ← Real.rpow_mul hτ.le,
    show (2 : ℝ) * (p / 2) = p by ring] at hpow
  have hdtp : 1 ≤ (d : ℝ) * τ ^ p :=
    (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hpow hd_pos.le)
  rw [mul_assoc]
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le hdtp))

/-- Pointwise weak-sparsity STOLS risk bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ for
$1 \le n, d$, $p \in (0, 1]$, $0 < \sigma, R, B$, and $d^{-2 / p} \le \tau_n^2 \le
(\log(e d))^{-1}$. -/
theorem integral_stols_weak_sparse_risk_le_diagDesignClass {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ diagDesignClass n d B)
    {θstar : EuclideanSpace ℝ (Fin d)} (hθ : θstar ∈ EuclideanSpace.lpQuasiBall p R) :
    let τn : ℝ := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    let η : ℝ := Real.sqrt (2 * R ^ 2 * τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p))
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) := by
  intro τn η; obtain ⟨hp0, hp1⟩ := hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hτn_sq_pos : 0 < σ ^ 2 * B / (R ^ 2 * n) := by positivity
  have hτn_pos : 0 < τn := Real.sqrt_pos.mpr hτn_sq_pos
  have hRτ_sq : R ^ 2 * τn ^ 2 = σ ^ 2 * B / (n : ℝ) := by
    rw [Real.sq_sqrt hτn_sq_pos.le]; field_simp [hR.ne', hn_pos.ne']
  have hlog_ge1 := one_le_log_exp_mul_rpow hd hp0 hτn_pos hlo
  set γ : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 * d * τn ^ p))
  have hγ_ge1 : 1 ≤ γ := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
  have hγ_sq : γ ^ 2 = 2 * Real.log (Real.exp 1 * d * τn ^ p) := Real.sq_sqrt (by linarith)
  have hη_eq : η = γ * Real.sqrt (σ ^ 2 * B / n) := by
    dsimp only [η, γ]; rw [← Real.sqrt_mul (by linarith)]; congr 1
    rw [show 2 * R ^ 2 * τn ^ 2 = 2 * (R ^ 2 * τn ^ 2) by ring, hRτ_sq]; ring
  have hη_pos : 0 < η :=
    hη_eq ▸ mul_pos (zero_lt_one.trans_le hγ_ge1) (Real.sqrt_pos.mpr (by positivity))
  set L : ℝ := τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)
  have hL_ge_tau : τn ^ 2 ≤ L := le_mul_of_one_le_right (sq_nonneg τn) hlog_ge1
  have hL_pos : 0 < L := (sq_pos_of_pos hτn_pos).trans_le hL_ge_tau
  have hlog_ed_ge1 : 1 ≤ Real.log (Real.exp 1 * d) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (le_mul_of_one_le_right (Real.exp_pos 1).le (Nat.one_le_cast.mpr hd)))
  have hτn_le1 : τn ≤ 1 :=
    (sq_le_one_iff₀ hτn_pos.le).mp (hhi.trans (inv_le_one_of_one_le₀ hlog_ed_ge1))
  have hL_le1 : L ≤ 1 := by
    have hlog_le : Real.log (Real.exp 1 * d * τn ^ p) ≤ Real.log (Real.exp 1 * d) := by
      refine Real.log_le_log (by positivity) ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hτn_pos.le hτn_le1 hp0.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg τn)).trans
      ((mul_le_mul_of_nonneg_right hhi (by linarith)).trans_eq (inv_mul_cancel₀ (by linarith)))
  have hexp_nn : 0 ≤ 1 - p / 2 := by linarith
  have hL_rpow_le1 : L ^ (1 - p / 2) ≤ 1 := Real.rpow_le_one hL_pos.le hL_le1 hexp_nn
  have hstep := integral_stols_uniform_bound_of_gamma_diagDesignClass hn hσ hB hγ_ge1 hθ hX
  dsimp only at hstep; rw [← hη_eq] at hstep
  have hterm1 : (d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2) ≤
      2 * R ^ 2 * L ^ (1 - p / 2) := by
    have hexp_γ : Real.exp (-γ ^ 2 / 2) = (Real.exp 1 * d * τn ^ p)⁻¹ := by
      rw [hγ_sq, show -(2 * Real.log (Real.exp 1 * d * τn ^ p)) / 2 =
          Real.log ((Real.exp 1 * d * τn ^ p)⁻¹) by rw [Real.log_inv]; ring,
        Real.exp_log (by positivity)]
    have htau_rpow : τn ^ 2 / τn ^ p = (τn ^ 2) ^ (1 - p / 2) := by
      rw [← Real.rpow_two τn, ← Real.rpow_sub hτn_pos, ← Real.rpow_mul hτn_pos.le]; congr 1; ring
    have halg : (d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2) =
        R ^ 2 * (τn ^ 2) ^ (1 - p / 2) / Real.exp 1 := by
      rw [hexp_γ, ← hRτ_sq, ← htau_rpow]
      field_simp [hd_pos.ne', (Real.exp_pos 1).ne', (Real.rpow_pos_of_pos hτn_pos p).ne']
    rw [halg]
    have hdiv_e := div_le_self (by positivity : 0 ≤ R ^ 2 * (τn ^ 2) ^ (1 - p / 2))
      (Real.one_le_exp zero_le_one)
    have hmul_mono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg τn) hL_ge_tau hexp_nn) (sq_nonneg R)
    nlinarith [Real.rpow_nonneg hL_pos.le (1 - p / 2), sq_nonneg R]
  have hterm2 : truncatedQuadSup (d := d) η (EuclideanSpace.lpQuasiBall p R) ≤
      2 * R ^ 2 * L ^ (1 - p / 2) := by
    have ht := (truncatedQuadSup_lpQuasiBall_le (d := d) ⟨hp0, hp1⟩ hR hη_pos).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg R))
    have hηR : (η / R) ^ (2 - p) = (2 * L) ^ (1 - p / 2) := by
      have hsq_eq : (η / R) ^ 2 = 2 * L := by
        rw [div_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
        dsimp only [L]; field_simp [hR.ne']
      rw [← hsq_eq, ← Real.rpow_two (η / R), ← Real.rpow_mul (by positivity)]; congr 1; ring
    have h2_rpow : (2 * L) ^ (1 - p / 2) ≤ 2 * L ^ (1 - p / 2) := by
      rw [Real.mul_rpow (by norm_num) hL_pos.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2))
        (Real.rpow_nonneg hL_pos.le _)
    have hmin_le : min ((η / R) ^ (2 - p)) 1 ≤ 2 * min (L ^ (1 - p / 2)) 1 := by
      rw [hηR, mul_min_of_nonneg _ _ (by norm_num)]; exact min_le_min h2_rpow (by norm_num)
    exact ht.trans ((mul_le_mul_of_nonneg_left hmin_le (sq_nonneg R)).trans_eq
      (by rw [min_eq_left hL_rpow_le1]; ring))
  linarith [max_le hterm1 hterm2]

/-- Pointwise weak-sparsity STOLS risk bound over $\mathcal{X}_{n, d}(B)$ for $p \in (0, 1]$. -/
theorem integral_stols_weak_sparse_risk_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B)
    {θstar : EuclideanSpace ℝ (Fin d)} (hθ : θstar ∈ EuclideanSpace.lpQuasiBall p R) :
    let τn := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    let η := Real.sqrt (2 * R ^ 2 * τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p))
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) :=
  integral_stols_weak_sparse_risk_le_diagDesignClass hn hd hp hσ hR hB hlo hhi
    (designClass_subset_diagDesignClass hn hB hX) hθ

private lemma weak_sparse_rate_nonneg {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2) :
    let τn := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    0 ≤ 6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) := by
  intro τn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog := zero_le_one.trans
    (one_le_log_exp_mul_rpow hd hp.1 (Real.sqrt_pos.mpr (by positivity)) hlo)
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (sq_nonneg τn) hlog) _)

/-- Uniform weak-sparsity STOLS risk bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$. -/
theorem stols_weak_sparse_risk_le_diagDesignClass {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹) :
    let τn := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    let η := Real.sqrt (2 * R ^ 2 * τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p))
    sSup ((fun X ↦ sSup ((fun θstar ↦
      ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
        EuclideanSpace.lpQuasiBall (ι := Fin d) p R)) '' diagDesignClass n d B) ≤
      6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) := by
  intro τn η; have hM := weak_sparse_rate_nonneg hn hd hp hσ hR hB hlo
  exact sSup_image_le_of_forall_le hM fun _ hX ↦ sSup_image_le_of_forall_le hM fun _ hθ ↦
    integral_stols_weak_sparse_risk_le_diagDesignClass hn hd hp hσ hR hB hlo hhi hX hθ

/-- Uniform weak-sparsity STOLS risk bound over $\mathcal{X}_{n, d}(B)$ and $B_p(R)$. -/
theorem stols_weak_sparse_risk_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R B : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R) (hB : 0 < B)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹) :
    let τn := Real.sqrt (σ ^ 2 * B / (R ^ 2 * n))
    let η := Real.sqrt (2 * R ^ 2 * τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p))
    sSup ((fun X ↦ sSup ((fun θstar ↦
      ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
        EuclideanSpace.lpQuasiBall (ι := Fin d) p R)) '' designClass n d B) ≤
      6 * R ^ 2 * (τn ^ 2 * Real.log (Real.exp 1 * d * τn ^ p)) ^ (1 - p / 2) := by
  intro τn η; have hM := weak_sparse_rate_nonneg hn hd hp hσ hR hB hlo
  exact sSup_image_le_of_forall_le hM fun _ hX ↦ sSup_image_le_of_forall_le hM fun _ hθ ↦
    integral_stols_weak_sparse_risk_le hn hd hp hσ hR hB hlo hhi hX hθ

private lemma hard_sparse_rate_nonneg (n : ℕ) {d s : ℕ} (hs : s ∈ Finset.Icc 1 d)
    (σ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ 6 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * d / s) := by
    rw [mul_div_assoc]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp zero_le_one) ((one_le_div hs_pos).mpr (Nat.cast_le.mpr hsd)))
  positivity

/-- Pointwise hard-sparsity STOLS risk bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$. -/
theorem integral_stols_hard_sparse_risk_le_diagDesignClass {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ diagDesignClass n d B) {θstar : EuclideanSpace ℝ (Fin d)}
    (hθ : θstar ∈ EuclideanSpace.lpQuasiBall 0 s) :
    let η := Real.sqrt (2 * (σ ^ 2 * B / n) * Real.log (Real.exp 1 * d / s))
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      6 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
  intro η; obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d / s) := by
    rw [mul_div_assoc]; exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (le_mul_of_one_le_right (Real.exp_pos 1).le ((one_le_div hs_pos).mpr (Nat.cast_le.mpr hsd))))
  set γ : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 * d / s))
  have hγ_ge1 : 1 ≤ γ := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
  have hγ_sq : γ ^ 2 = 2 * Real.log (Real.exp 1 * d / s) := Real.sq_sqrt (by linarith)
  have hη_eq : η = γ * Real.sqrt (σ ^ 2 * B / n) := by
    dsimp only [η, γ]; rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have hstep := integral_stols_uniform_bound_of_gamma_diagDesignClass hn hσ hB hγ_ge1 hθ hX
  dsimp only at hstep; rw [← hη_eq] at hstep
  have hterm1 : (d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2) ≤
      2 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
    have hexp_γ : Real.exp (-γ ^ 2 / 2) = (s : ℝ) / (Real.exp 1 * d) := by
      rw [hγ_sq, show -(2 * Real.log (Real.exp 1 * d / s)) / 2 =
          Real.log ((Real.exp 1 * d / s)⁻¹) by rw [Real.log_inv]; ring,
        Real.exp_log (by positivity), inv_div]
    have halg : (d : ℝ) * (σ ^ 2 * B / n) * Real.exp (-γ ^ 2 / 2) =
        (σ ^ 2 * B / n) * s / Real.exp 1 := by
      rw [hexp_γ]; field_simp [hd_pos.ne', (Real.exp_pos 1).ne']
    rw [halg]
    have hdiv_e := div_le_self (by positivity : 0 ≤ (σ ^ 2 * B / n) * s)
      (Real.one_le_exp zero_le_one)
    nlinarith [show 0 ≤ (σ ^ 2 * B / n) * (s : ℝ) by positivity]
  have hterm2 : truncatedQuadSup (d := d) η (EuclideanSpace.lpQuasiBall 0 s) =
      2 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
    rw [truncatedQuadSup_lpQuasiBall_zero_eq hs η,
      Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]; ring
  linarith [max_le hterm1 hterm2.le]

/-- Pointwise hard-sparsity ($p = 0$) STOLS risk bound over $\mathcal{X}_{n, d}(B)$. -/
theorem integral_stols_hard_sparse_risk_le {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ designClass n d B) {θstar : EuclideanSpace ℝ (Fin d)}
    (hθ : θstar ∈ EuclideanSpace.lpQuasiBall 0 s) :
    let η := Real.sqrt (2 * (σ ^ 2 * B / n) * Real.log (Real.exp 1 * d / s))
    (∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      6 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) :=
  integral_stols_hard_sparse_risk_le_diagDesignClass hn hd hs hσ hB
    (designClass_subset_diagDesignClass hn hB hX) hθ

/-- Uniform hard-sparsity ($p = 0$) STOLS risk bound over $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$
and $B_0(s)$. -/
theorem stols_hard_sparse_risk_le_diagDesignClass {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    let η := Real.sqrt (2 * (σ ^ 2 * B / n) * Real.log (Real.exp 1 * d / s))
    sSup ((fun X ↦ sSup ((fun θstar ↦
      ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
        EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s)) '' diagDesignClass n d B) ≤
      6 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
  intro η; have hM := hard_sparse_rate_nonneg n hs σ hB.le
  exact sSup_image_le_of_forall_le hM fun _ hX ↦ sSup_image_le_of_forall_le hM fun _ hθ ↦
    integral_stols_hard_sparse_risk_le_diagDesignClass hn hd hs hσ hB hX hθ

/-- Uniform hard-sparsity ($p = 0$) STOLS risk bound over $\mathcal{X}_{n, d}(B)$ and $B_0(s)$. -/
theorem stols_hard_sparse_risk_le {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    let η := Real.sqrt (2 * (σ ^ 2 * B / n) * Real.log (Real.exp 1 * d / s))
    sSup ((fun X ↦ sSup ((fun θstar ↦
      ∫ y, ‖stolsEstimate η X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
        EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s)) '' designClass n d B) ≤
      6 * (σ ^ 2 * B / n) * s * Real.log (Real.exp 1 * d / s) := by
  intro η; have hM := hard_sparse_rate_nonneg n hs σ hB.le
  exact sSup_image_le_of_forall_le hM fun _ hX ↦ sSup_image_le_of_forall_le hM fun _ hθ ↦
    integral_stols_hard_sparse_risk_le hn hd hs hσ hB hX hθ

/-! ### 5. Design-Adaptive STOLS: Unnormalized Counterexample and Repaired Guarantees -/

/-- Literal unnormalized inverse-Gram operator norm $\|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}}$. -/
noncomputable def unnormalizedAdaptiveB {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ‖((Xᵀ * X)⁻¹).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».unnormalizedAdaptiveB`. -/
lemma unnormalizedAdaptiveB_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    unnormalizedAdaptiveB X = ‖((Xᵀ * X)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- `Papers.«arxiv-2402.00382».unnormalizedAdaptiveB` is nonnegative. -/
theorem unnormalizedAdaptiveB_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    0 ≤ unnormalizedAdaptiveB X := norm_nonneg _

/-- Sample-normalized inverse-Gram operator norm
$\hat{B}(X) = \|(\frac{1}{n} X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}}$. -/
noncomputable def adaptiveB {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ‖(((1 / (n : ℝ)) • (Xᵀ * X))⁻¹).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».adaptiveB`. -/
lemma adaptiveB_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    adaptiveB X = ‖(((1 / (n : ℝ)) • (Xᵀ * X))⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- `Papers.«arxiv-2402.00382».adaptiveB` is nonnegative. -/
theorem adaptiveB_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    0 ≤ adaptiveB X := norm_nonneg _

/-- Exact scaling relation `adaptiveB X = n * unnormalizedAdaptiveB X`. -/
theorem adaptiveB_eq_mul_unnormalizedAdaptiveB {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    adaptiveB X = (n : ℝ) * unnormalizedAdaptiveB X := by
  rw [adaptiveB_def, unnormalizedAdaptiveB_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [inv_smul_matrix_of_ne_zero (one_div_ne_zero hn_pos.ne'), one_div, inv_inv]
    have hsmul : (((n : ℝ) • (Xᵀ * X)⁻¹).toEuclideanLin).toContinuousLinearMap =
        (n : ℝ) • (((Xᵀ * X)⁻¹).toEuclideanLin).toContinuousLinearMap := by ext v i; simp
    rw [hsmul, norm_smul, Real.norm_of_nonneg hn_pos.le]

/-- For $1 \le n$, $1 \le d$, and $X^{\mathsf{T}} X \succ 0$, `adaptiveB X` is strictly positive. -/
theorem adaptiveB_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) : 0 < adaptiveB X := by
  rw [adaptiveB_eq_mul_unnormalizedAdaptiveB]; refine mul_pos (Nat.cast_pos.mpr hn) ?_
  rw [unnormalizedAdaptiveB_def]; let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let T := (((Xᵀ * X)⁻¹).toEuclideanLin).toContinuousLinearMap
  have hunit : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hX.isUnit
  have hTe_ne : T e₀ ≠ 0 := fun h0 ↦ by
    have hmul : (Xᵀ * X).toEuclideanLin (T e₀) = e₀ := by
      apply WithLp.ofLp_injective; change (Xᵀ * X) *ᵥ (((Xᵀ * X)⁻¹) *ᵥ e₀.ofLp) = e₀.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    rw [h0, map_zero] at hmul; have hi₀ := congrFun (congrArg WithLp.ofLp hmul) i₀; simp [e₀] at hi₀
  exact (norm_pos_iff.mpr hTe_ne).trans_le (by simpa [e₀] using T.le_opNorm e₀)

/-- Every $X$ with $1 \le n$ and $X^{\mathsf{T}} X \succ 0$ lies in `designClass n d (adaptiveB X)`.
-/
theorem mem_designClass_adaptiveB {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) : X ∈ designClass n d (adaptiveB X) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : Matrix (Fin d) (Fin d) ℝ := (1 / (n : ℝ)) • (Xᵀ * X)
  have hM : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.isHermitian.eq]
    · simpa only [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_pos (one_div_pos.mpr hn_pos) (hX.dotProduct_mulVec_pos hx)
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  let b := hM.isHermitian.eigenvectorBasis; let lam := hM.isHermitian.eigenvalues
  let T := ((M⁻¹).toEuclideanLin).toContinuousLinearMap
  have hMb : ∀ j : Fin d, M.toEuclideanLin (b j) = lam j • b j := fun j ↦ by
    apply WithLp.ofLp_injective; rw [WithLp.ofLp_smul]
    simpa only [Matrix.toLin'_apply, Matrix.ofLp_toLpLin, b, lam] using
      hM.isHermitian.mulVec_eigenvectorBasis j
  have hlam_bound : ∀ j : Fin d, (1 / adaptiveB X) ≤ lam j := fun j ↦ by
    have hlam_pos : 0 < lam j := hM.eigenvalues_pos j
    have hTMb : T (M.toEuclideanLin (b j)) = b j := by
      apply WithLp.ofLp_injective; change M⁻¹ *ᵥ (M *ᵥ (b j).ofLp) = (b j).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec]
    have hTb : (lam j)⁻¹ • b j = T (b j) := by
      rw [hMb j, map_smul] at hTMb; conv_lhs => rw [← hTMb]
      rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
    have hbj_norm : ‖b j‖ = 1 := b.orthonormal.1 j
    have hinv_le : (lam j)⁻¹ ≤ adaptiveB X := calc
      (lam j)⁻¹ = ‖(lam j)⁻¹ • b j‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), hbj_norm, mul_one]
      _ = ‖T (b j)‖ := congrArg norm hTb
      _ ≤ ‖T‖ * ‖b j‖ := T.le_opNorm (b j)
      _ = adaptiveB X := by rw [hbj_norm, mul_one]; rfl
    rwa [one_div, inv_le_comm₀ ((inv_pos.mpr hlam_pos).trans_le hinv_le) hlam_pos]
  rw [mem_designClass_iff_norm_sq_le]; intro v
  have hnorm_v : ‖v‖ ^ 2 = ∑ j : Fin d, ⟪b j, v⟫ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right v).symm
  have hMv : M.toEuclideanLin v = ∑ j : Fin d, (lam j * ⟪b j, v⟫) • b j := by
    conv_lhs => rw [(b.sum_repr' v).symm, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hMb j, smul_smul, mul_comm]
  have hlhs : (1 / (n : ℝ)) * ‖X.toEuclideanLin v‖ ^ 2 = ⟪v, M.toEuclideanLin v⟫ := by
    rw [norm_toEuclideanLin_sq_eq_dot_gram, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (1 / (n : ℝ)) * (v.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ v.ofLp)) = (M.toEuclideanLin v).ofLp ⬝ᵥ v.ofLp
    rw [ofLp_toEuclideanLin_eq M v, dotProduct_comm]; simp [M, Matrix.smul_mulVec, smul_eq_mul]
  rw [hnorm_v, Finset.mul_sum, hlhs, hMv, inner_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_smul_right, real_inner_comm v (b j), mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (hlam_bound j) (sq_nonneg _)

/-- Concrete counterexample showing that `unnormalizedAdaptiveB` fails both
$X \in \mathcal{X}_{n, d}(\hat{B}_{\mathrm{unnorm}})$ and the unnormalized adaptive STOLS risk
bound at $n = 100, d = 1, s = 1, \sigma = 1, B = 100$. -/
theorem adaptive_stols_unnormalized_hatB_counterexample :
    let X : Matrix (Fin 100) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let ηHat :=
      Real.sqrt (2 * (1 ^ 2 * unnormalizedAdaptiveB X / 100) * Real.log (Real.exp 1 * 1 / 1))
    X ∈ designClass 100 1 100 ∧ (Xᵀ * X).PosDef ∧ unnormalizedAdaptiveB X = 1 ∧
      X ∉ designClass 100 1 (unnormalizedAdaptiveB X) ∧
      ∃ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin 1) 0 1,
        6 * (1 ^ 2 * unnormalizedAdaptiveB X / 100) * 1 * Real.log (Real.exp 1 * 1 / 1) <
          ∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar 1 := by
  intro X ηHat
  have hX_eq : X = scaledIdentityDesign 100 1 100 := by
    ext i j; simp [X, scaledIdentityDesign_apply]
  have hX_mem := hX_eq ▸ scaledIdentityDesign_mem_designClass (n := 100) (d := 1) (B := 100)
    (by norm_num) (by norm_num)
  have hX_pos := posDef_gram_of_mem_designClass (by norm_num) (by norm_num) hX_mem
  have hgram_one : Xᵀ * X = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hX_eq, scaledIdentityDesign_transpose_mul_self (by norm_num) (by norm_num)]; norm_num
  have hinv_one : (Xᵀ * X)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hgram_one]; exact Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hB_one : unnormalizedAdaptiveB X = 1 := by
    rw [unnormalizedAdaptiveB_def, hinv_one]
    have hid : (((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin).toContinuousLinearMap) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext v i; simp
    have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0⟩
    rw [hid, ContinuousLinearMap.norm_id]
  have hnot_mem : X ∉ designClass 100 1 (unnormalizedAdaptiveB X) := by
    rw [hB_one, mem_designClass_iff_norm_sq_le]; intro hall
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hv := hall v
    have hXv : ‖X.toEuclideanLin v‖ ^ 2 = 1 := by
      rw [norm_toEuclideanLin_sq_eq_dot_gram, hgram_one, Matrix.one_mulVec]; simp [v]
    rw [show ‖v‖ ^ 2 = 1 by simp [v], hXv] at hv; norm_num at hv
  refine ⟨hX_mem, hX_pos, hB_one, hnot_mem, WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), ?_, ?_⟩
  · classical
    rw [EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.lpQuasiNorm_zero_eq_card_filter]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 1)
  · let θstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    have hlog_eq : Real.log (Real.exp 1 * 1 / 1) = 1 := by rw [mul_one, div_one, Real.log_exp]
    have hη_nn : 0 ≤ ηHat := Real.sqrt_nonneg _
    have hη_sq : ηHat ^ 2 = 2 / 100 := by
      dsimp only [ηHat]; rw [hB_one, hlog_eq]; norm_num [Real.sq_sqrt]
    have hint_eq : (∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar 1) =
        ∫ z, (Real.softThreshold ηHat z - 2) ^ 2 ∂gaussianReal 2 1 := by
      have hnorm1 : (fun y ↦ ‖stolsEstimate ηHat X y - θstar‖ ^ 2) =
          fun y ↦ (Real.softThreshold ηHat (olsEstimate X y 0) - 2) ^ 2 := by
        ext y; rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]; simp [stolsEstimate_apply, θstar]
      rw [hnorm1]
      have hpush := (integral_map (measurable_olsEstimate_apply X 0).aemeasurable
        (f := fun z : ℝ ↦ (Real.softThreshold ηHat z - 2) ^ 2) (by fun_prop)
        (μ := linearRegMeasure X θstar 1)).symm
      rw [map_olsEstimate_apply_linearRegMeasure hX_pos θstar 1 0] at hpush
      exact hpush.trans (by congr 2; exact Subtype.ext (by simp [hinv_one]))
    have hpt : ∀ z : ℝ, (1 / 2 : ℝ) * (z - 2) ^ 2 - 2 / 100 ≤
        (Real.softThreshold ηHat z - 2) ^ 2 := fun z ↦ by
      have herr := sq_le_sq.mpr
        ((Real.abs_softThreshold_sub_self_le hη_nn z).trans_eq (abs_of_nonneg hη_nn).symm)
      nlinarith [sq_nonneg (2 * Real.softThreshold ηHat z - z - 2)]
    have hmap_shift : (gaussianReal 0 1).map (fun u : ℝ ↦ 2 + u) = gaussianReal 2 1 := by
      simpa using gaussianReal_map_const_add (μ := 0) (v := 1) 2
    have hint_z : Integrable (fun z : ℝ ↦ (z - 2) ^ 2) (gaussianReal 2 1) := by
      rw [← hmap_shift, integrable_map_measure (by fun_prop) (by fun_prop),
        show ((fun z : ℝ ↦ (z - 2) ^ 2) ∘ fun u : ℝ ↦ 2 + u) = fun u : ℝ ↦ u ^ 2 by ext u; simp]
      exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    have hval_z : (∫ z, (z - 2) ^ 2 ∂gaussianReal 2 1) = 1 := by
      rw [← hmap_shift, integral_map (by fun_prop) (by fun_prop),
        show (fun u : ℝ ↦ (2 + u - 2) ^ 2) = fun u : ℝ ↦ u ^ 2 by ext u; ring,
        TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
    have hmono := integral_mono ((hint_z.const_mul (1 / 2)).sub (integrable_const (2 / 100)))
      (integrable_sq_softThreshold_sub_gaussianReal ηHat 2 2 1) hpt
    change (∫ z, (1 / 2 : ℝ) * (z - 2) ^ 2 - 2 / 100 ∂gaussianReal 2 1) ≤ _ at hmono
    rw [integral_sub (hint_z.const_mul (1 / 2)) (integrable_const (2 / 100)), integral_const_mul,
      hval_z, integral_const, probReal_univ, one_smul] at hmono
    rw [hB_one, hlog_eq]; change (6 * (1 ^ 2 * 1 / 100) * 1 * 1 : ℝ) <
      ∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar 1
    rw [hint_eq]; linarith

/-- Pointwise repaired design-adaptive hard-sparsity STOLS risk bound over $B_0(s)$. -/
theorem integral_adaptive_stols_hard_sparse_risk_le {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {σ : ℝ} (hσ : 0 < σ) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) {θstar : EuclideanSpace ℝ (Fin d)}
    (hθ : θstar ∈ EuclideanSpace.lpQuasiBall 0 s) :
    let BHat := adaptiveB X
    let ηHat := Real.sqrt (2 * (σ ^ 2 * BHat / n) * Real.log (Real.exp 1 * d / s))
    (∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      6 * (σ ^ 2 * BHat / n) * s * Real.log (Real.exp 1 * d / s) :=
  integral_stols_hard_sparse_risk_le hn hd hs hσ (adaptiveB_pos hn hd hX)
    (mem_designClass_adaptiveB hn hX) hθ

/-- Repaired design-adaptive hard-sparsity STOLS risk bound in supremum form over $B_0(s)$. -/
theorem adaptive_stols_hard_sparse_risk_le {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {σ : ℝ} (hσ : 0 < σ) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) :
    let BHat := adaptiveB X
    let ηHat := Real.sqrt (2 * (σ ^ 2 * BHat / n) * Real.log (Real.exp 1 * d / s))
    sSup ((fun θstar ↦ ∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
      EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s) ≤
      6 * (σ ^ 2 * BHat / n) * s * Real.log (Real.exp 1 * d / s) := by
  intro BHat ηHat; have hM := hard_sparse_rate_nonneg n hs σ (adaptiveB_pos hn hd hX).le
  exact sSup_image_le_of_forall_le hM fun _ hθ ↦
    integral_adaptive_stols_hard_sparse_risk_le hn hd hs hσ hX hθ

/-- Pointwise repaired design-adaptive weak-sparsity STOLS risk bound over $B_p(R)$. -/
theorem integral_adaptive_stols_weak_sparse_risk_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * adaptiveB X / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * adaptiveB X / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹)
    {θstar : EuclideanSpace ℝ (Fin d)} (hθ : θstar ∈ EuclideanSpace.lpQuasiBall p R) :
    let τHat := Real.sqrt (σ ^ 2 * adaptiveB X / (R ^ 2 * n))
    let ηHat := Real.sqrt (2 * R ^ 2 * τHat ^ 2 * Real.log (Real.exp 1 * d * τHat ^ p))
    (∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ≤
      6 * R ^ 2 * (τHat ^ 2 * Real.log (Real.exp 1 * d * τHat ^ p)) ^ (1 - p / 2) :=
  integral_stols_weak_sparse_risk_le hn hd hp hσ hR (adaptiveB_pos hn hd hX) hlo hhi
    (mem_designClass_adaptiveB hn hX) hθ

/-- Repaired design-adaptive weak-sparsity STOLS risk bound in supremum form over $B_p(R)$. -/
theorem adaptive_stols_weak_sparse_risk_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p σ R : ℝ} (hp : p ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hR : 0 < R)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (Real.sqrt (σ ^ 2 * adaptiveB X / (R ^ 2 * n))) ^ 2)
    (hhi : (Real.sqrt (σ ^ 2 * adaptiveB X / (R ^ 2 * n))) ^ 2 ≤ (Real.log (Real.exp 1 * d))⁻¹) :
    let τHat := Real.sqrt (σ ^ 2 * adaptiveB X / (R ^ 2 * n))
    let ηHat := Real.sqrt (2 * R ^ 2 * τHat ^ 2 * Real.log (Real.exp 1 * d * τHat ^ p))
    sSup ((fun θstar ↦ ∫ y, ‖stolsEstimate ηHat X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ) ''
      EuclideanSpace.lpQuasiBall (ι := Fin d) p R) ≤
      6 * R ^ 2 * (τHat ^ 2 * Real.log (Real.exp 1 * d * τHat ^ p)) ^ (1 - p / 2) := by
  intro τHat ηHat
  refine csSup_le (Set.Nonempty.image _ ⟨0, EuclideanSpace.zero_mem_lpQuasiBall hp.1.le hR.le⟩) ?_
  rintro _ ⟨θstar, hθ, rfl⟩
  exact integral_adaptive_stols_weak_sparse_risk_le hn hd hp hσ hR hX hlo hhi hθ

end Papers.arxiv_2402_00382
