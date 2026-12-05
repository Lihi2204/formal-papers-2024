module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2404_03534.DiscrepancyBound
public import Papers.arxiv_2404_03534.SmoothedSetup

/-!
# Smoothed Second-Moment Comparison for the Gram-Schmidt Random Walk

This module formalizes the augmented GSW sub-Gaussian and variance properties `(property1)`–
`(property3)` from Section 5, the large-overlap ($|\langle X, Y \rangle| > n / 2$) second-moment
upper bounds from Section 8, and the small-overlap ($|\langle X, Y \rangle| \le n / 2$) pairwise
comparison and finite-$d$ Paley–Zygmund lower bound from Section 9 of Bednorz and Godlewski
(`arXiv:2404.03534v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_03534.integral_exp_mul_inner_augmentedMatrix_sub_activeProxy_le`,
  `Papers.arxiv_2404_03534.integral_exp_mul_inner_augmentedMatrix_sub_proxy_le`,
  `Papers.arxiv_2404_03534.integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_activeProxy_le`,
  `Papers.arxiv_2404_03534.integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_proxy_le`,
  `Papers.arxiv_2404_03534.integral_exp_mul_inner_mulVec_augmentedGSWOutput_le`,
  `Papers.arxiv_2404_03534.integral_exp_mul_dot_augmentedGSWOutput_le`,
  `Papers.arxiv_2404_03534.integral_exp_mul_sum_augmentedGSWOutput_le`: sub-Gaussian Laplace
  transform bounds `(property1)` and `(property2)` for the augmented GSW output $\bar{X}$.
* `Papers.arxiv_2404_03534.integral_inner_mulVec_augmentedGSWOutput_eq_zero`,
  `Papers.arxiv_2404_03534.integral_sq_inner_mulVec_augmentedGSWOutput_le`,
  `Papers.arxiv_2404_03534.two_mul_gswHalfVariance_eq_sum_variance`,
  `Papers.arxiv_2404_03534.two_mul_gswHalfVariance_le_two_mul_nontrivialSteps`,
  `Papers.arxiv_2404_03534.two_mul_gswHalfVariance_le_two_mul_runningTime`,
  `Papers.arxiv_2404_03534.gswHalfVariance_le_dim`: variance decomposition and the linear
  dimension bound `(property3)` $V \le d$ for Komlós matrices.
* `Papers.arxiv_2404_03534.augmentedGSWMeasure_abs_dot_gt_le`,
  `Papers.arxiv_2404_03534.augmentedGSWMeasure_abs_dot_gt_half_le`,
  `Papers.arxiv_2404_03534.large_overlap_double_sum_le_sq_firstMoment`,
  `Papers.arxiv_2404_03534.large_overlap_double_sum_le_exp_neg_div_sixty_four`: large-overlap
  ($|\langle X, Y \rangle| > n / 2$) second-moment upper bounds.
* `Papers.arxiv_2404_03534.augmentedGSWMeasure_abs_mulVec_dot_gt_le`,
  `Papers.arxiv_2404_03534.integral_small_overlap_gswPairComparisonFactor_le`,
  `Papers.arxiv_2404_03534.gaussianMatrixMeasure_pos_gswTiltedMeasure_ge`: small-overlap
  ($|\langle X, Y \rangle| \le n / 2$) comparison bound and explicit finite-$d$ Paley–Zygmund
  positive-probability bound.

## Source correspondence

* Section 5 (`main.tex:531–564`, `(property1)`–`(property3)`):
  `integral_exp_mul_inner_augmentedMatrix_sub_proxy_le`,
  `integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_proxy_le`,
  `integral_exp_mul_inner_mulVec_augmentedGSWOutput_le`,
  `integral_exp_mul_dot_augmentedGSWOutput_le`, `integral_exp_mul_sum_augmentedGSWOutput_le`,
  `integral_inner_mulVec_augmentedGSWOutput_eq_zero`,
  `integral_sq_inner_mulVec_augmentedGSWOutput_le`, `two_mul_gswHalfVariance_eq_sum_variance`,
  `two_mul_gswHalfVariance_le_two_mul_nontrivialSteps`,
  `two_mul_gswHalfVariance_le_two_mul_runningTime`, `gswHalfVariance_le_dim`.
* Section 8 (`main.tex:800–876`, `(eq:4.4)`, `(eq:4.5)`): `augmentedGSWMeasure_abs_dot_gt_le`,
  `augmentedGSWMeasure_abs_dot_gt_half_le`, `large_overlap_double_sum_le_sq_firstMoment`,
  `large_overlap_double_sum_le_exp_neg_div_sixty_four`.
* Section 9 (`main.tex:878–1034`, `(eq:4.6)`): `augmentedGSWMeasure_abs_mulVec_dot_gt_le`,
  `integral_small_overlap_gswPairComparisonFactor_le`,
  `gaussianMatrixMeasure_pos_gswTiltedMeasure_ge`.

## Formalization Notes

* In `main.tex:540` (`arXiv:2404.03534v1`), $\mathbb{E}\lVert M\bar{X} \rVert_2^2 = 2V \le
  2\mathbb{E}T$ uses the running time $T$ of the augmented walk on $\bar{M}$, and in
  `main.tex:562` (`(property3)`) $\mathbb{E}\hat{T}$ is at most $d$ for the top $d$-dimensional
  block (`embedTop`) since $\bar{M}$ itself has $d + n$ rows while the top block projection has
  rank at most $d$; both $2 V \le 2 d$ and the running-time bound are proved explicitly below.
* In `main.tex:951–952`, `979`, and `987–988`, Cauchy–Schwarz for $\mathbb{E}[\exp(\frac{2d}
  {\sigma^2 n^2} |\langle X, \bar{Y}\rangle| |\langle \hat{X}, \bar{Y}\rangle|)]$ leaves $b =
  \frac{2d}{\sigma^2 n^2}$ in both factors, yielding $(1 + \frac{64 d C V}{\sigma^2 n^2})^{1/4}$
  under $32 d C V \le \sigma^2 n^2$ (matching `988` up to the missing factor of $2$ in `987`).
-/

@[expose] public section

namespace Papers.arxiv_2404_03534

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal Topology

variable {d n : ℕ}

/-! ### Section 1: Augmented GSW Sub-Gaussian and Variance Properties (`main.tex:531–564`) -/

/-- Scaled Laplace transform bound for the augmented Komlós matrix $\bar{M}$ with `gswActiveProxy`:
$\mathbb{E}[\exp(\lambda \langle \bar{M} \bar{X}, z \rangle -
\frac{1}{2} \lambda^2 \tilde{Z}_z(\bar{M}))] \le 1$. -/
theorem integral_exp_mul_inner_augmentedMatrix_sub_activeProxy_le (M : Matrix (Fin d) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (d + n))) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 ((augmentedMatrix M).mulVec (augmentedGSWOutput M ω)),
        z⟫_ℝ - lam ^ 2 * gswActiveProxy (augmentedMatrix M) ω z / 2)
      ∂(augmentedGSWMeasure M) ≤ 1 := by
  simpa [augmentedGSWMeasure_def, augmentedGSWOutput_def] using
    integral_exp_mul_inner_mulVec_gswOutput_sub_activeProxy_le (augmentedMatrix M) z lam

/-- Scaled Laplace transform bound for the augmented Komlós matrix $\bar{M}$:
$\mathbb{E}[\exp(\lambda \langle \bar{M} \bar{X}, z \rangle -
\frac{1}{2} \lambda^2 Z_z(\bar{M}))] \le 1$. -/
theorem integral_exp_mul_inner_augmentedMatrix_sub_proxy_le (M : Matrix (Fin d) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (d + n))) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 ((augmentedMatrix M).mulVec (augmentedGSWOutput M ω)),
        z⟫_ℝ - lam ^ 2 * gswProxy (augmentedMatrix M) ω z / 2) ∂(augmentedGSWMeasure M) ≤ 1 := by
  simpa [augmentedGSWMeasure_def, augmentedGSWOutput_def] using
    integral_exp_mul_inner_mulVec_gswOutput_sub_proxy_le (augmentedMatrix M) z lam

/-- Active-proxy directional Laplace transform bound for $M \bar{X}$ against $w \in \mathbb{R}^d$:
$\mathbb{E}[\exp(\lambda \langle M \bar{X}, w \rangle -
\lambda^2 \tilde{Z}_{(w, 0)}(\bar{M}))] \le 1$. -/
theorem integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_activeProxy_le
    (M : Matrix (Fin d) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ -
        lam ^ 2 * gswActiveProxy (augmentedMatrix M) ω (embedTop w))
      ∂(augmentedGSWMeasure M) ≤ 1 := by
  have h := integral_exp_mul_inner_augmentedMatrix_sub_activeProxy_le M (embedTop w) (√2 * lam)
  refine (le_of_eq ?_).trans h
  congr 1; ext ω; congr 1
  rw [inner_augmentedMatrix_mulVec_embedTop, mul_pow, Real.sq_sqrt zero_le_two]
  have h2 : √(2 : ℝ) * (1 / √(2 : ℝ)) = 1 := by field_simp
  calc
    lam * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ -
        lam ^ 2 * gswActiveProxy (augmentedMatrix M) ω (embedTop w)
      = lam * (√2 * (1 / √2)) * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ -
          lam ^ 2 * gswActiveProxy (augmentedMatrix M) ω (embedTop w) := by rw [h2, mul_one]
    _ = √2 * lam * ((1 / √2) * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ) -
          2 * lam ^ 2 * gswActiveProxy (augmentedMatrix M) ω (embedTop w) / 2 := by ring

/-- Directional Laplace transform bound `(property1)` for $M \bar{X}$ against
$w \in \mathbb{R}^d$:
$\mathbb{E}[\exp(\lambda \langle M \bar{X}, w \rangle - \lambda^2 Z_{(w, 0)}(\bar{M}))] \le 1$. -/
theorem integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_proxy_le
    (M : Matrix (Fin d) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ -
        lam ^ 2 * gswProxy (augmentedMatrix M) ω (embedTop w)) ∂(augmentedGSWMeasure M) ≤ 1 := by
  refine (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
    Real.exp_le_exp.mpr ?_).trans
    (integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_activeProxy_le M w lam)
  nlinarith [gswActiveProxy_le_gswProxy (augmentedMatrix M) ω (embedTop (n := n) w), sq_nonneg lam]

/-- Sub-Gaussian Laplace transform bound for $M \bar{X}$ when $M$ is a Komlós matrix:
$\mathbb{E}[\exp(\lambda \langle M \bar{X}, w \rangle)] \le \exp(\lambda^2 \lVert w \rVert_2^2)$. -/
theorem integral_exp_mul_inner_mulVec_augmentedGSWOutput_le {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) (w : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ)
      ∂(augmentedGSWMeasure M) ≤ Real.exp (lam ^ 2 * ‖w‖ ^ 2) := by
  have haug := isKomlosMatrix_augmentedMatrix hM
  have hsub := integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_proxy_le M w lam
  have hle : ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ -
      lam ^ 2 * ‖w‖ ^ 2) ∂(augmentedGSWMeasure M) ≤ 1 := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_).trans hsub
    refine Real.exp_le_exp.mpr ?_
    have hp := gswProxy_le_norm_sq haug ω (embedTop (n := n) w)
    rw [norm_embedTop] at hp
    nlinarith [sq_nonneg lam]
  have hsplit : (fun ω : GSWOutcome n ↦ Real.exp (lam *
      ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ - lam ^ 2 * ‖w‖ ^ 2)) =
      fun ω ↦ Real.exp (-(lam ^ 2 * ‖w‖ ^ 2)) *
        Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (lam ^ 2 * ‖w‖ ^ 2))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul

/-- Sub-Gaussian Laplace transform bound `(property2)` for the augmented output $\bar{X}$:
$\mathbb{E}[\exp(\lambda \langle \bar{X}, v \rangle)] \le \exp(\lambda^2 \lVert v \rVert_2^2)$. -/
theorem integral_exp_mul_dot_augmentedGSWOutput_le {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j)
      ∂(augmentedGSWMeasure M) ≤ Real.exp (lam ^ 2 * ‖v‖ ^ 2) := by
  have haug := isKomlosMatrix_augmentedMatrix hM
  have hsub := integral_exp_mul_inner_augmentedMatrix_sub_proxy_le M (embedBot v) (√2 * lam)
  have hle : ∫ ω, Real.exp (lam * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j -
      lam ^ 2 * ‖v‖ ^ 2) ∂(augmentedGSWMeasure M) ≤ 1 := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_).trans hsub
    refine Real.exp_le_exp.mpr ?_
    rw [inner_augmentedMatrix_mulVec_embedBot, mul_pow, Real.sq_sqrt zero_le_two]
    have h2 : √(2 : ℝ) * (1 / √(2 : ℝ)) = 1 := by field_simp
    have hinner : √2 * lam * ((1 / √2) * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j) =
        lam * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j := by
      calc
        √2 * lam * ((1 / √2) * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j)
          = lam * (√2 * (1 / √2)) * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j := by ring
        _ = lam * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j := by rw [h2, mul_one]
    have hp := gswProxy_le_norm_sq haug ω (embedBot (d := d) v)
    rw [norm_embedBot] at hp
    rw [hinner]
    nlinarith [sq_nonneg lam]
  have hsplit : (fun ω : GSWOutcome n ↦ Real.exp
      (lam * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j - lam ^ 2 * ‖v‖ ^ 2)) =
      fun ω ↦ Real.exp (-(lam ^ 2 * ‖v‖ ^ 2)) *
        Real.exp (lam * ∑ j : Fin n, augmentedGSWOutput M ω j * v.ofLp j) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (lam ^ 2 * ‖v‖ ^ 2))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul

/-- Coordinate-vector variant of `(property2)`: for any $v : \mathrm{Fin}\,n \to \mathbb{R}$ and
Komlós matrix $M$,
$\mathbb{E}[\exp(\lambda \sum_j v_j \bar{X}_j)] \le \exp(\lambda^2 \sum_j v_j^2)$. -/
theorem integral_exp_mul_sum_augmentedGSWOutput_le {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) (v : Fin n → ℝ) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ∑ j : Fin n, v j * augmentedGSWOutput M ω j)
      ∂(augmentedGSWMeasure M) ≤ Real.exp (lam ^ 2 * ∑ j : Fin n, (v j) ^ 2) := by
  let vLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have h := integral_exp_mul_dot_augmentedGSWOutput_le hM vLp lam
  have hdot : ∀ ω, ∑ j : Fin n, augmentedGSWOutput M ω j * vLp.ofLp j =
      ∑ j : Fin n, v j * augmentedGSWOutput M ω j := fun ω ↦
    Finset.sum_congr rfl fun j _ ↦ by simp [vLp, mul_comm]
  have hnorm : ‖vLp‖ ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vLp, Real.norm_eq_abs, sq_abs]
  simpa [hdot, hnorm] using h

/-- Zero expectation of directional discrepancies $\langle M \bar{X}, w \rangle$. -/
theorem integral_inner_mulVec_augmentedGSWOutput_eq_zero (M : Matrix (Fin d) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ ∂(augmentedGSWMeasure M) = 0 := by
  have htop : ∀ ω : GSWOutcome n,
      ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ =
        √2 * ⟪WithLp.toLp 2 ((augmentedMatrix M).mulVec (gswOutput (augmentedMatrix M) ω)),
          embedTop w⟫_ℝ := fun ω ↦ by
    rw [← augmentedGSWOutput_def, inner_augmentedMatrix_mulVec_embedTop]
    field_simp
  have hzero : ∫ ω, ⟪WithLp.toLp 2 ((augmentedMatrix M).mulVec (gswOutput (augmentedMatrix M) ω)),
      embedTop w⟫_ℝ ∂(augmentedGSWMeasure M) = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, augmentedGSWMeasure_def, integral_mulVec_gswOutput_eq_zero, mul_zero]
  simp_rw [htop]
  rw [integral_const_mul, hzero, mul_zero]

private lemma integral_sq_inner_mulVec_augmentedGSWOutput_le_active {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ ^ 2
        ∂(augmentedGSWMeasure M) ≤
      2 * ∫ ω, gswActiveProxy (augmentedMatrix M) ω (embedTop (n := n) w)
        ∂(augmentedGSWMeasure M) := by
  have haug := isKomlosMatrix_augmentedMatrix hM
  let Y : GSWOutcome n → ℝ := fun ω ↦ ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ
  let Z : GSWOutcome n → ℝ :=
    fun ω ↦ 2 * gswActiveProxy (augmentedMatrix M) ω (embedTop (n := n) w)
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω ↦ mul_nonneg zero_le_two (gswActiveProxy_nonneg _ _ _)
  have hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2))
        (augmentedGSWMeasure M) ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂(augmentedGSWMeasure M) ≤ 1 := fun t ↦ by
    refine ⟨Integrable.of_finite, ?_⟩
    have heq : (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) =
        fun ω ↦ Real.exp (t * Y ω - t ^ 2 * gswActiveProxy (augmentedMatrix M) ω (embedTop w)) :=
      by ext ω; dsimp [Z]; congr 1; ring
    rw [heq]
    exact integral_exp_mul_inner_mulVec_augmentedGSWOutput_sub_activeProxy_le M w t
  have hZbnd : ∃ K : ℝ, ∀ ω, Z ω ≤ K := ⟨2 * ‖w‖ ^ 2, fun ω ↦ by
    dsimp [Z]
    have hp := gswActiveProxy_le_norm_sq haug ω (embedTop (n := n) w)
    rw [norm_embedTop] at hp
    linarith⟩
  have hsq := integral_sq_le_integral_proxy (augmentedGSWMeasure M) hZ0 Integrable.of_finite hmgf
    Integrable.of_finite hZbnd
  dsimp [Z] at hsq
  rwa [integral_const_mul] at hsq

/-- Second-moment upper bound by the doubled top-block variance proxy: for a Komlós matrix $M$,
$\mathbb{E}[\langle M \bar{X}, w \rangle^2] \le 2\, \mathbb{E}[Z_{(w, 0)}(\bar{M})]$. -/
theorem integral_sq_inner_mulVec_augmentedGSWOutput_le {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ ^ 2
        ∂(augmentedGSWMeasure M) ≤
      2 * ∫ ω, gswProxy (augmentedMatrix M) ω (embedTop (n := n) w)
        ∂(augmentedGSWMeasure M) := by
  refine (integral_sq_inner_mulVec_augmentedGSWOutput_le_active hM w).trans ?_
  refine mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite
    fun ω ↦ gswActiveProxy_le_gswProxy (augmentedMatrix M) ω (embedTop (n := n) w)) zero_le_two

/-- Identity expressing $2 V = \mathbb{E}[\lVert M \bar{X} \rVert_2^2]$ as the sum of coordinate
variances $\sum_{i=1}^d \mathrm{Var}((M \bar{X})_i)$ under `augmentedGSWMeasure M`. -/
theorem two_mul_gswHalfVariance_eq_sum_variance (M : Matrix (Fin d) (Fin n) ℝ) :
    2 * gswHalfVariance M =
      ∑ i : Fin d, Var[fun ω ↦ M.mulVec (augmentedGSWOutput M ω) i; augmentedGSWMeasure M] := by
  rw [two_mul_gswHalfVariance, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : ∫ ω, M.mulVec (augmentedGSWOutput M ω) i ∂(augmentedGSWMeasure M) = 0 := by
    have h := integral_inner_mulVec_augmentedGSWOutput_eq_zero M (EuclideanSpace.single i 1)
    simpa [EuclideanSpace.inner_single_right] using h
  rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hzero]

private lemma sum_gswActiveProxy_embedTop_le (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (hM : IsKomlosMatrix M) :
    ∑ i : Fin d,
        gswActiveProxy (augmentedMatrix M) ω (embedTop (n := n) (EuclideanSpace.single i 1)) ≤
      (gswActiveNontrivialSteps (augmentedMatrix M) ω : ℝ) := by
  have haug := isKomlosMatrix_augmentedMatrix hM
  have hsingle : ∀ i : Fin d, embedTop (n := n) (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ) := fun i ↦ by
    ext k; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
    · by_cases hi : i' = i <;> simp [hi]
    · simp [show (Fin.natAdd d j' : Fin (d + n)) ≠ Fin.castAdd n i from by
        intro h; have := congr_arg Fin.val h; simp at this; omega]
  have hsub : ∑ i : Fin d,
        gswActiveProxy (augmentedMatrix M) ω (EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ)) ≤
      ∑ k : Fin (d + n),
        gswActiveProxy (augmentedMatrix M) ω (EuclideanSpace.single k (1 : ℝ)) := by
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ gswActiveProxy_nonneg _ _ _)
  refine (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)).trans
    (hsub.trans (sum_gswActiveProxy_single_le haug ω))
  rw [hsingle i]

private lemma two_mul_gswHalfVariance_le_two_mul_activeNontrivialSteps
    {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M) :
    2 * gswHalfVariance M ≤
      2 * ∫ ω, (gswActiveNontrivialSteps (augmentedMatrix M) ω : ℝ)
        ∂(augmentedGSWMeasure M) := by
  rw [two_mul_gswHalfVariance, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hcoord : ∀ i : Fin d,
      ∫ ω, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2 ∂(augmentedGSWMeasure M) ≤
        2 * ∫ ω, gswActiveProxy (augmentedMatrix M) ω
          (embedTop (n := n) (EuclideanSpace.single i 1)) ∂(augmentedGSWMeasure M) := fun i ↦ by
    have h := integral_sq_inner_mulVec_augmentedGSWOutput_le_active hM (EuclideanSpace.single i 1)
    simpa [EuclideanSpace.inner_single_right] using h
  calc
    ∑ i : Fin d, ∫ ω, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2 ∂(augmentedGSWMeasure M)
      ≤ ∑ i : Fin d, 2 * ∫ ω, gswActiveProxy (augmentedMatrix M) ω
          (embedTop (n := n) (EuclideanSpace.single i 1)) ∂(augmentedGSWMeasure M) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 2 * ∫ ω, ∑ i : Fin d, gswActiveProxy (augmentedMatrix M) ω
          (embedTop (n := n) (EuclideanSpace.single i 1)) ∂(augmentedGSWMeasure M) := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    _ ≤ 2 * ∫ ω, (gswActiveNontrivialSteps (augmentedMatrix M) ω : ℝ)
          ∂(augmentedGSWMeasure M) :=
        mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite
          fun ω ↦ sum_gswActiveProxy_embedTop_le M ω hM) zero_le_two

/-- Running-time-style nontrivial-steps upper bound $2 V \le 2 \mathbb{E}[\hat{T}(\bar{M})]$
for any Komlós matrix $M$. -/
theorem two_mul_gswHalfVariance_le_two_mul_nontrivialSteps {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) :
    2 * gswHalfVariance M ≤
      2 * ∫ ω, (gswNontrivialSteps (augmentedMatrix M) ω : ℝ) ∂(augmentedGSWMeasure M) :=
  (two_mul_gswHalfVariance_le_two_mul_activeNontrivialSteps hM).trans <|
    mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      Nat.cast_le.mpr (gswActiveNontrivialSteps_le_gswNontrivialSteps _ ω)) zero_le_two

/-- Running-time upper bound $2 V \le 2 \mathbb{E}[T(\bar{M})]$ for any Komlós matrix $M$. -/
theorem two_mul_gswHalfVariance_le_two_mul_runningTime {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) :
    2 * gswHalfVariance M ≤
      2 * ∫ ω, (gswRunningTime (augmentedMatrix M) ω : ℝ) ∂(augmentedGSWMeasure M) :=
  (two_mul_gswHalfVariance_le_two_mul_activeNontrivialSteps hM).trans <|
    mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      Nat.cast_le.mpr (gswActiveNontrivialSteps_le_gswRunningTime _ ω)) zero_le_two

/-- Linear dimension upper bound `(property3)` $V \le d$ on the half-variance for any Komlós
matrix $M$. -/
theorem gswHalfVariance_le_dim {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M) :
    gswHalfVariance M ≤ (d : ℝ) := by
  have haug := isKomlosMatrix_augmentedMatrix hM
  have h2V : 2 * gswHalfVariance M ≤ 2 * (d : ℝ) := by
    rw [two_mul_gswHalfVariance, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    calc
      ∑ i : Fin d, ∫ ω, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2 ∂(augmentedGSWMeasure M)
        ≤ ∑ i : Fin d, 2 * ∫ ω, gswProxy (augmentedMatrix M) ω
            (embedTop (n := n) (EuclideanSpace.single i 1)) ∂(augmentedGSWMeasure M) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [EuclideanSpace.inner_single_right] using
            integral_sq_inner_mulVec_augmentedGSWOutput_le hM (EuclideanSpace.single i 1)
      _ ≤ ∑ _i : Fin d, (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hint : ∫ ω, gswProxy (augmentedMatrix M) ω
              (embedTop (n := n) (EuclideanSpace.single i 1)) ∂(augmentedGSWMeasure M) ≤ 1 := by
            refine (integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦ ?_).trans
              (by simp)
            have hp := gswProxy_le_norm_sq haug ω
              (embedTop (n := n) (EuclideanSpace.single i 1))
            rwa [norm_embedTop, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i,
              one_pow] at hp
          linarith
      _ = 2 * (d : ℝ) := by simp [mul_comm]
  linarith

/-! ### Section 2: Large-Overlap Regime ($|\langle X, Y \rangle| > n / 2$, `main.tex:800–876`) -/

private lemma augmentedGSWMeasure_abs_gt_le_of_mgf (M : Matrix (Fin d) (Fin n) ℝ)
    (f : GSWOutcome n → ℝ) {K u : ℝ} (hK : 0 < K) (hu : 0 ≤ u)
    (hmgf : ∀ s : ℝ, ∫ ω, Real.exp (s * f ω) ∂(augmentedGSWMeasure M) ≤ Real.exp (s ^ 2 * K)) :
    (augmentedGSWMeasure M).real {ω | u < |f ω|} ≤ 2 * Real.exp (-u ^ 2 / (4 * K)) := by
  classical
  let μ := augmentedGSWMeasure M
  let lam : ℝ := u / (2 * K)
  have hlam : 0 ≤ lam := div_nonneg hu (by positivity)
  have hhalf : ∀ g : GSWOutcome n → ℝ,
      (∀ s : ℝ, ∫ ω, Real.exp (s * g ω) ∂μ ≤ Real.exp (s ^ 2 * K)) →
      μ.real {ω | u < g ω} ≤ Real.exp (-u ^ 2 / (4 * K)) := fun g hg ↦ by
    let S : Set (GSWOutcome n) := {ω | u < g ω}
    have hmul : Real.exp (lam * u) * μ.real S ≤ Real.exp (lam ^ 2 * K) := by
      calc
        Real.exp (lam * u) * μ.real S
          = ∑ ω : GSWOutcome n, gswWeight (augmentedMatrix M) ω *
              (if ω ∈ S then Real.exp (lam * u) else 0) := by
            rw [augmentedGSWMeasure_real_eq_sum, mul_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            split_ifs with hω <;> simp [mul_comm]
        _ ≤ ∑ ω : GSWOutcome n, gswWeight (augmentedMatrix M) ω * Real.exp (lam * g ω) := by
            refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_
              (gswWeight_nonneg _ _)
            split_ifs with hω
            · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hlam)
            · exact (Real.exp_pos _).le
        _ = ∫ ω, Real.exp (lam * g ω) ∂μ := (integral_augmentedGSWMeasure_eq_sum M _).symm
        _ ≤ Real.exp (lam ^ 2 * K) := hg lam
    have hdiv := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-(lam * u)))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add]
      at hdiv
    refine hdiv.trans_eq (congrArg Real.exp ?_)
    dsimp [lam]; field_simp [hK.ne']; ring
  have hpos := hhalf f hmgf
  have hneg := hhalf (fun ω ↦ -f ω) fun s ↦ by
    simpa [mul_comm, neg_mul, mul_neg, neg_sq] using hmgf (-s)
  have hsub : {ω | u < |f ω|} ⊆ {ω | u < f ω} ∪ {ω | u < -f ω} := fun ω hω ↦ by
    rcases lt_or_ge (f ω) 0 with hf | hf
    · exact Or.inr (by simpa [abs_of_neg hf] using hω)
    · exact Or.inl (by simpa [abs_of_nonneg hf] using hω)
  calc
    μ.real {ω | u < |f ω|} ≤ μ.real ({ω | u < f ω} ∪ {ω | u < -f ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | u < f ω} + μ.real {ω | u < -f ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (4 * K)) + Real.exp (-u ^ 2 / (4 * K)) := add_le_add hpos hneg
    _ = 2 * Real.exp (-u ^ 2 / (4 * K)) := by ring

/-- Sub-Gaussian Chernoff tail bound on $|\langle x, \bar{X} \rangle|$ for any sign vector
$x \in \{\pm 1\}^n$ and $u \ge 0$ (`main.tex:909–912`). -/
theorem augmentedGSWMeasure_abs_dot_gt_le {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) {u : ℝ} (hu : 0 ≤ u) :
    (augmentedGSWMeasure M).real {ω | u < |∑ j : Fin n, x j * augmentedGSWOutput M ω j|} ≤
      2 * Real.exp (-u ^ 2 / (4 * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {ω : GSWOutcome 0 | u < |∑ j : Fin 0, x j * augmentedGSWOutput M ω j|} = ∅ := by
      ext ω; simp [hu]
    rw [hemp, measureReal_empty]; positivity
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ j : Fin n, (x j) ^ 2 = (n : ℝ) := by simp [hx.sq_eq_one]
    exact augmentedGSWMeasure_abs_gt_le_of_mgf M
      (fun ω ↦ ∑ j : Fin n, x j * augmentedGSWOutput M ω j)
      hnR hu fun s ↦ by simpa [hsum] using integral_exp_mul_sum_augmentedGSWOutput_le hM x s

/-- Large-overlap tail bound at threshold $u = n / 2$:
$\mathbb{P}_{\bar{X}}(|\langle x, \bar{X} \rangle| > n / 2) \le 2 e^{-n / 16}$ (`main.tex:810–812`).
-/
theorem augmentedGSWMeasure_abs_dot_gt_half_le {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    (augmentedGSWMeasure M).real
        {ω | (n : ℝ) / 2 < |∑ j : Fin n, x j * augmentedGSWOutput M ω j|} ≤
      2 * Real.exp (-(n : ℝ) / 16) := by
  have h := augmentedGSWMeasure_abs_dot_gt_le hM hx (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  refine h.trans_eq (congrArg (2 * Real.exp ·) ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hnR.ne']; ring

private lemma large_overlap_double_sum_le_sq_firstMoment_tight {d n : ℕ} {σ ε C : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hσ : 0 < σ) (hε : 0 < ε) (hC : 1 < C)
    {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M) :
    ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        (if (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
                ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      2 * (1 - C⁻¹)⁻¹ * Real.exp (-(n : ℝ) / 16) *
        Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
        (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ *
        (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
          ∂(gaussianMatrixMeasure d n σ)) ^ 2 := by
  let r : ℝ := √(d : ℝ) * ε / (√(n : ℝ) * σ)
  let M₁ : ℝ := ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
    ∂(gaussianMatrixMeasure d n σ)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h1C_pos : 0 < 1 - C⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hcube_pos : 0 < stdGaussianCubeProb d r := stdGaussianCubeProb_pos hr_pos
  have hW_pos : 0 < gswTiltNorm M σ C := gswTiltNorm_pos M σ hC
  have hM1_ge := integral_tilted_slab_ge hd hn hσ hε.le hC M
  have hM1_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ measureReal_nonneg
  have htail : ∀ ω₁ : GSWOutcome n,
      (augmentedGSWMeasure M).real {ω₂ | (n : ℝ) / 2 <
        |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j|} ≤
        2 * Real.exp (-(n : ℝ) / 16) := fun ω₁ ↦
    augmentedGSWMeasure_abs_dot_gt_half_le hM (isSignVector_augmentedGSWOutput M ω₁)
  have hsum_step := large_overlap_double_sum_le M σ C ε
  have hsum_M1 : ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
        (augmentedGSWMeasure M).real {ω₂ | (n : ℝ) / 2 <
          |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j|} ≤
      (2 * Real.exp (-(n : ℝ) / 16)) * M₁ := by
    calc
      ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
          (augmentedGSWMeasure M).real {ω₂ | (n : ℝ) / 2 <
            |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j|}
        ≤ ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
            (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
            (2 * Real.exp (-(n : ℝ) / 16)) :=
          Finset.sum_le_sum fun ω₁ _ ↦ mul_le_mul_of_nonneg_left (htail ω₁)
            (mul_nonneg (gswOutcomeTiltedWeight_nonneg _ _ _ _) measureReal_nonneg)
      _ = (2 * Real.exp (-(n : ℝ) / 16)) * M₁ := by
          rw [← Finset.sum_mul, ← integral_tilted_slab_eq_sum]; ring
  have hW_inv_le : (gswTiltNorm M σ C)⁻¹ * M₁ ≤
      (1 - C⁻¹)⁻¹ * (stdGaussianCubeProb d r)⁻¹ * M₁ ^ 2 := by
    have h1 : (gswTiltNorm M σ C)⁻¹ ≤ (1 - C⁻¹)⁻¹ * (stdGaussianCubeProb d r)⁻¹ * M₁ := by
      have hmul := mul_le_mul_of_nonneg_left hM1_ge
        (mul_nonneg (inv_nonneg.mpr h1C_pos.le) (inv_nonneg.mpr hcube_pos.le))
      have hid : (1 - C⁻¹)⁻¹ * (stdGaussianCubeProb d r)⁻¹ *
          ((gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) * stdGaussianCubeProb d r) =
          (gswTiltNorm M σ C)⁻¹ := by
        field_simp [h1C_pos.ne', hcube_pos.ne', hW_pos.ne']
      rwa [hid, show (1 - C⁻¹)⁻¹ * (stdGaussianCubeProb d r)⁻¹ * M₁ =
        (1 - C⁻¹)⁻¹ * (stdGaussianCubeProb d r)⁻¹ * M₁ from rfl] at hmul
    exact (mul_le_mul_of_nonneg_right h1 hM1_nn).trans_eq (by ring)
  refine hsum_step.trans ?_
  calc
    (gswTiltNorm M σ C)⁻¹ * Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
        ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
          (augmentedGSWMeasure M).real {ω₂ | (n : ℝ) / 2 <
            |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j|}
      ≤ (gswTiltNorm M σ C)⁻¹ * Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
          ((2 * Real.exp (-(n : ℝ) / 16)) * M₁) :=
        mul_le_mul_of_nonneg_left hsum_M1
          (mul_nonneg (inv_nonneg.mpr hW_pos.le) (Real.exp_nonneg _))
    _ = 2 * Real.exp (-(n : ℝ) / 16) *
          Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
          ((gswTiltNorm M σ C)⁻¹ * M₁) := by ring
    _ ≤ 2 * Real.exp (-(n : ℝ) / 16) *
          Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
          ((1 - C⁻¹)⁻¹ * (stdGaussianCubeProb d r)⁻¹ * M₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hW_inv_le (by positivity)
    _ = 2 * (1 - C⁻¹)⁻¹ * Real.exp (-(n : ℝ) / 16) *
          Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
          (stdGaussianCubeProb d r)⁻¹ * M₁ ^ 2 := by ring

/-- Large-overlap second-moment upper bound in terms of the squared first moment $M_1^2$
(`main.tex:815–832`). -/
theorem large_overlap_double_sum_le_sq_firstMoment {d n : ℕ} {σ ε C : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hσ : 0 < σ) (hε : 0 < ε) (hC : 1 < C)
    {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M) :
    ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        (if (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
                ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      2 * (1 - C⁻¹)⁻¹ * Real.exp (-(n : ℝ) / 16) *
        Real.exp (2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
        (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ *
        (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
          ∂(gaussianMatrixMeasure d n σ)) ^ 2 := by
  refine (large_overlap_double_sum_le_sq_firstMoment_tight hd hn hσ hε hC hM).trans ?_
  have h1C : 0 ≤ (1 - C⁻¹)⁻¹ := (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hC))).le
  have hexp_le : Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) ≤
      Real.exp (2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (zero_le_one.trans hC.le))
        (gswHalfVariance_nonneg M)) (by positivity)
    linarith [show 2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ)) =
      2 * ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) by ring]
  have hcube : 0 ≤ (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ :=
    inv_nonneg.mpr (stdGaussianCubeProb_nonneg _ _)
  gcongr

/-- Large-overlap exponential bound $2 (1 - C^{-1})^{-1} e^{-n / 64} M_1^2$ under conditions
`(eq:4.4)` and `(eq:4.5)` (`main.tex:838–875`). -/
theorem large_overlap_double_sum_le_exp_neg_div_sixty_four {d n : ℕ} {σ ε C : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hσ : 0 < σ) (hε : 0 < ε) (hC : 1 < C)
    {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    (heq44 : Real.exp (-(n : ℝ) / 32) ≤ stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))
    (heq45 : 2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ)) ≤ (n : ℝ) / 64) :
    ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        (if (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
                ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      2 * (1 - C⁻¹)⁻¹ * Real.exp (-(n : ℝ) / 64) *
        (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
          ∂(gaussianMatrixMeasure d n σ)) ^ 2 := by
  refine (large_overlap_double_sum_le_sq_firstMoment hd hn hσ hε hC hM).trans ?_
  have h1C : 0 ≤ (1 - C⁻¹)⁻¹ := (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hC))).le
  have hcube_nn : 0 ≤ (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ :=
    inv_nonneg.mpr (stdGaussianCubeProb_nonneg _ _)
  have hinv_le : (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ ≤
      Real.exp ((n : ℝ) / 32) := by
    refine (inv_anti₀ (Real.exp_pos _) heq44).trans_eq ?_
    rw [← Real.exp_neg]; congr 1; ring
  have hexp_prod : Real.exp (-(n : ℝ) / 16) *
      Real.exp (2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
      (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ ≤ Real.exp (-(n : ℝ) / 64) := by
    calc
      Real.exp (-(n : ℝ) / 16) *
          Real.exp (2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
          (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹
        ≤ Real.exp (-(n : ℝ) / 16) * Real.exp ((n : ℝ) / 64) * Real.exp ((n : ℝ) / 32) := by
          gcongr
      _ = Real.exp (-(n : ℝ) / 64) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    2 * (1 - C⁻¹)⁻¹ * Real.exp (-(n : ℝ) / 16) *
        Real.exp (2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
        (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹ *
        (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
          ∂(gaussianMatrixMeasure d n σ)) ^ 2
      = 2 * (1 - C⁻¹)⁻¹ * (Real.exp (-(n : ℝ) / 16) *
          Real.exp (2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ))) *
          (stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))⁻¹) *
          (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
            ∂(gaussianMatrixMeasure d n σ)) ^ 2 := by ring
    _ ≤ 2 * (1 - C⁻¹)⁻¹ * Real.exp (-(n : ℝ) / 64) *
          (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
            ∂(gaussianMatrixMeasure d n σ)) ^ 2 := by gcongr

/-! ### Section 3: Small-Overlap Regime ($|\langle X, Y \rangle| \le n / 2$, `main.tex:878–1034`) -/

/-- Directional sub-Gaussian tail bound for $\langle M x, M \bar{Y} \rangle$ when
$x \in gswGoodSet\,M\,C$ (`main.tex:971–975`). -/
theorem augmentedGSWMeasure_abs_mulVec_dot_gt_le {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) {C u : ℝ} (hC : 0 < C) (hV : 0 < gswHalfVariance M)
    {x : Fin n → ℝ} (hx : x ∈ gswGoodSet M C) (hu : 0 ≤ u) :
    (augmentedGSWMeasure M).real
        {ω | u < |∑ i : Fin d, M.mulVec x i * M.mulVec (augmentedGSWOutput M ω) i|} ≤
      2 * Real.exp (-u ^ 2 / (8 * C * gswHalfVariance M)) := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M.mulVec x)
  have hK : 0 < 2 * C * gswHalfVariance M := by positivity
  have hdot : ∀ ω : GSWOutcome n,
      ∑ i : Fin d, M.mulVec x i * M.mulVec (augmentedGSWOutput M ω) i =
        ⟪WithLp.toLp 2 (M.mulVec (augmentedGSWOutput M ω)), w⟫_ℝ := fun ω ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w]
  have hnorm_w : ‖w‖ ^ 2 ≤ 2 * C * gswHalfVariance M := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simpa [w, Real.norm_eq_abs, sq_abs] using hx.2
  have hmgf : ∀ s : ℝ, ∫ ω, Real.exp (s * ∑ i : Fin d, M.mulVec x i *
      M.mulVec (augmentedGSWOutput M ω) i) ∂(augmentedGSWMeasure M) ≤
      Real.exp (s ^ 2 * (2 * C * gswHalfVariance M)) := fun s ↦ by
    simp_rw [hdot]
    exact (integral_exp_mul_inner_mulVec_augmentedGSWOutput_le hM w s).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_w (sq_nonneg s)))
  refine (augmentedGSWMeasure_abs_gt_le_of_mgf M
    (fun ω ↦ ∑ i : Fin d, M.mulVec x i * M.mulVec (augmentedGSWOutput M ω) i) hK hu hmgf).trans_eq
    ?_
  congr 2; ring

private lemma sum_mul_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (f i * g i) ≤
      √(∑ i ∈ s, w i * (f i) ^ 2) * √(∑ i ∈ s, w i * (g i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(w i) * f i) (fun i ↦ √(w i) * g i)
  have h1 : ∑ i ∈ s, (√(w i) * f i) * (√(w i) * g i) = ∑ i ∈ s, w i * (f i * g i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      calc
        (√(w i) * f i) * (√(w i) * g i) = (√(w i) * √(w i)) * (f i * g i) := by ring
        _ = w i * (f i * g i) := by rw [Real.mul_self_sqrt (hw i hi)]
  have h2 : ∑ i ∈ s, (√(w i) * f i) ^ 2 = ∑ i ∈ s, w i * (f i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have h3 : ∑ i ∈ s, (√(w i) * g i) ^ 2 = ∑ i ∈ s, w i * (g i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h1, h2, h3] at hcs
  have hnn2 : 0 ≤ ∑ i ∈ s, w i * (f i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hnn3 : 0 ≤ ∑ i ∈ s, w i * (g i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.sqrt_mul hnn2]
  exact le_of_sq_le_sq (by
    rw [Real.sq_sqrt (mul_nonneg hnn2 hnn3)]; exact hcs) (by positivity)

private lemma integral_mul_le_sqrt_mul_sqrt_augmentedGSWMeasure (M : Matrix (Fin d) (Fin n) ℝ)
    (f g : GSWOutcome n → ℝ) :
    ∫ ω, f ω * g ω ∂(augmentedGSWMeasure M) ≤
      √(∫ ω, (f ω) ^ 2 ∂(augmentedGSWMeasure M)) *
        √(∫ ω, (g ω) ^ 2 ∂(augmentedGSWMeasure M)) := by
  simp_rw [integral_augmentedGSWMeasure_eq_sum]
  exact sum_mul_mul_le_sqrt_mul_sqrt Finset.univ fun ω _ ↦ gswWeight_nonneg _ ω

/-- Small-overlap integral bound on `gswPairComparisonFactor` (`main.tex:894–999`): for
$x \in gswGoodSet\,M\,C$ under $0 < d$, $10 d \le n$, $16 d \le \sigma^2 n$,
$32 d C V \le \sigma^2 n^2$, and the linear-term bound
$\sqrt{8 n} \cdot \frac{2 d}{\sigma^2 n^2} (\varepsilon^2 d + \varepsilon \sqrt{d} \sqrt{8 C V})
\le \delta$,
the truncated expectation $\mathbb{E}[\mathbf{1}_{|\langle x, \bar{Y}\rangle| \le n / 2}\,
C(x, \bar{Y})]$ is at most
$(1 + 20 \frac{d}{n} + 4 \sqrt{\pi} \delta e^{\delta^2 / 4})^{1/2}
(1 + \frac{32 d}{\sigma^2 n})^{1/4} (1 + \frac{64 d C V}{\sigma^2 n^2})^{1/4}$. -/
theorem integral_small_overlap_gswPairComparisonFactor_le {d n : ℕ} {σ ε C δ : ℝ}
    {M : Matrix (Fin d) (Fin n) ℝ} (hd : 0 < d) (h10 : 10 * d ≤ n) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hC : 1 < C) (hδ : 0 ≤ δ) (hsig : 16 * (d : ℝ) ≤ σ ^ 2 * (n : ℝ))
    (hV : 32 * (d : ℝ) * C * gswHalfVariance M ≤ σ ^ 2 * (n : ℝ) ^ 2)
    (hδbnd : √(8 * (n : ℝ)) * (2 * (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2) *
        (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ))) ≤ δ)
    (hM : IsKomlosMatrix M) {x : Fin n → ℝ} (hx : x ∈ gswGoodSet M C) :
    ∫ ω, (if |∑ j : Fin n, x j * augmentedGSWOutput M ω j| ≤ (n : ℝ) / 2 then
          gswPairComparisonFactor M σ ε C x (augmentedGSWOutput M ω) else 0)
        ∂(augmentedGSWMeasure M) ≤
      (1 + 20 * (d : ℝ) / (n : ℝ) + 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
        (1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ))) ^ ((1 : ℝ) / 4) *
        (1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) := by
  have hn : 0 < n := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC0 : 0 < C := zero_lt_one.trans hC
  let μ := augmentedGSWMeasure M
  let Z : GSWOutcome n → ℝ := fun ω ↦ ∑ j : Fin n, x j * augmentedGSWOutput M ω j
  let W : GSWOutcome n → ℝ :=
    fun ω ↦ ∑ i : Fin d, M.mulVec x i * M.mulVec (augmentedGSWOutput M ω) i
  let a : ℝ := 2 * (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2) *
    (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ))
  let b₁ : ℝ := 5 * (d : ℝ) / (4 * (n : ℝ) ^ 2)
  let c₁ : ℝ := 1 / (4 * (n : ℝ))
  have ha_nn : 0 ≤ a := by
    have := gswHalfVariance_nonneg M; dsimp [a]; positivity
  have hb₁_nn : 0 ≤ b₁ := by dsimp [b₁]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hb₁_half : b₁ ≤ c₁ / 2 := by
    have h10R : 10 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10
    dsimp [b₁, c₁]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb₁_lt : b₁ < c₁ := lt_of_le_of_lt hb₁_half (half_lt_self hc₁_pos)
  have hZ_tail : ∀ u, 0 ≤ u → μ.real {ω | u < |Z ω|} ≤ 2 * Real.exp (-c₁ * u ^ 2) := fun u hu ↦ by
    refine (augmentedGSWMeasure_abs_dot_gt_le hM hx.1 hu).trans_eq (congrArg (2 * Real.exp ·) ?_)
    dsimp [c₁]; ring
  let f : GSWOutcome n → ℝ := fun ω ↦ Real.exp (5 * (d : ℝ) / 8 * ((Z ω) ^ 2 / (n : ℝ) ^ 2) +
    (d : ℝ) * |Z ω| / ((n : ℝ) ^ 2 * σ ^ 2) *
      (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ)))
  let g : GSWOutcome n → ℝ := fun ω ↦
    Real.exp ((d : ℝ) * |Z ω| * |W ω| / ((n : ℝ) ^ 2 * σ ^ 2))
  have hpwise : ∀ ω,
      (if |Z ω| ≤ (n : ℝ) / 2 then
        gswPairComparisonFactor M σ ε C x (augmentedGSWOutput M ω) else 0) ≤ f ω * g ω := by
    intro ω; split_ifs with hle
    · rw [gswPairComparisonFactor_def]
      have hdiv_le : |Z ω / (n : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
        linarith
      have hpow := inv_sqrt_one_sub_sq_pow_le_exp hdiv_le d
      rw [div_pow (Z ω) (n : ℝ)] at hpow
      have hsplit : (d : ℝ) * |Z ω| / ((n : ℝ) ^ 2 * σ ^ 2) *
            (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ) + |W ω|) =
          ((d : ℝ) * |Z ω| / ((n : ℝ) ^ 2 * σ ^ 2) *
            (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ))) +
            ((d : ℝ) * |Z ω| * |W ω| / ((n : ℝ) ^ 2 * σ ^ 2)) := by ring
      calc
        (1 / √(1 - (Z ω) ^ 2 / (n : ℝ) ^ 2)) ^ d *
            Real.exp ((d : ℝ) * |Z ω| / ((n : ℝ) ^ 2 * σ ^ 2) *
              (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ) + |W ω|))
          ≤ Real.exp (5 * (d : ℝ) / 8 * ((Z ω) ^ 2 / (n : ℝ) ^ 2)) *
              (Real.exp ((d : ℝ) * |Z ω| / ((n : ℝ) ^ 2 * σ ^ 2) *
                (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ))) *
                Real.exp ((d : ℝ) * |Z ω| * |W ω| / ((n : ℝ) ^ 2 * σ ^ 2))) := by
            rw [hsplit, Real.exp_add]
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = f ω * g ω := by simp only [f, g, ← Real.exp_add]; congr 1; ring
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hmono := (integral_mono Integrable.of_finite Integrable.of_finite hpwise).trans
    (integral_mul_le_sqrt_mul_sqrt_augmentedGSWMeasure M f g)
  have hpart1 : ∫ ω, (f ω) ^ 2 ∂μ ≤
      1 + 20 * (d : ℝ) / (n : ℝ) + 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4) := by
    have hfun : (fun ω ↦ (f ω) ^ 2) = fun ω ↦ Real.exp (a * |Z ω| + b₁ * (Z ω) ^ 2) := by
      ext ω; dsimp [f, a, b₁]
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hfun]
    have hm := integral_exp_linear_add_sq_le_of_subgaussian_tail μ Measurable.of_discrete
      ha_nn hb₁_nn hb₁_lt hZ_tail
    have hcb : 0 < c₁ - b₁ := sub_pos.mpr hb₁_lt
    have hcb_ge : c₁ / 2 ≤ c₁ - b₁ := by linarith
    have h1 : 2 * b₁ / (c₁ - b₁) ≤ 20 * (d : ℝ) / (n : ℝ) := by
      calc
        2 * b₁ / (c₁ - b₁) ≤ 2 * b₁ / (c₁ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hc₁_pos) hcb_ge
        _ = 20 * (d : ℝ) / (n : ℝ) := by dsimp [b₁, c₁]; field_simp [hnR.ne']; ring
    have hinv_cb : c₁ / (c₁ - b₁) ≤ 2 := by
      rw [div_le_iff₀ hcb]; linarith
    have hinv_sqrt : 1 / √(c₁ - b₁) ≤ √(8 * (n : ℝ)) := by
      calc
        1 / √(c₁ - b₁) = √(c₁ - b₁)⁻¹ := by rw [Real.sqrt_inv, one_div]
        _ ≤ √(8 * (n : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [inv_le_comm₀ hcb (by positivity)]
          exact (show (8 * (n : ℝ))⁻¹ = c₁ / 2 by dsimp [c₁]; ring).symm ▸ hcb_ge
    have ha_div : a / √(c₁ - b₁) ≤ δ := by
      calc
        a / √(c₁ - b₁) = a * (1 / √(c₁ - b₁)) := by ring
        _ ≤ a * √(8 * (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_sqrt ha_nn
        _ = √(8 * (n : ℝ)) * a := by ring
        _ ≤ δ := hδbnd
    have hexp_δ : Real.exp (a ^ 2 / (4 * (c₁ - b₁))) ≤ Real.exp (δ ^ 2 / 4) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : a ^ 2 / (c₁ - b₁) ≤ δ ^ 2 := by
        rw [show a ^ 2 / (c₁ - b₁) = (a / √(c₁ - b₁)) ^ 2 by
          rw [div_pow, Real.sq_sqrt hcb.le]]
        exact pow_le_pow_left₀ (div_nonneg ha_nn (Real.sqrt_nonneg _)) ha_div 2
      have hdiv4 : a ^ 2 / (4 * (c₁ - b₁)) = (a ^ 2 / (c₁ - b₁)) / 4 := by field_simp
      rw [hdiv4]
      exact div_le_div_of_nonneg_right hsq (by norm_num)
    have h2 : 2 * c₁ * a / (c₁ - b₁) * (√Real.pi / √(c₁ - b₁)) *
        Real.exp (a ^ 2 / (4 * (c₁ - b₁))) ≤ 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4) := by
      calc
        2 * c₁ * a / (c₁ - b₁) * (√Real.pi / √(c₁ - b₁)) * Real.exp (a ^ 2 / (4 * (c₁ - b₁)))
          = 2 * (c₁ / (c₁ - b₁)) * √Real.pi * (a / √(c₁ - b₁)) *
              Real.exp (a ^ 2 / (4 * (c₁ - b₁))) := by ring
        _ ≤ 2 * 2 * √Real.pi * δ * Real.exp (δ ^ 2 / 4) := by
            have ha_sqrt_nn : 0 ≤ a / √(c₁ - b₁) := div_nonneg ha_nn (Real.sqrt_nonneg _)
            have hc_div_nn : 0 ≤ c₁ / (c₁ - b₁) := div_nonneg hc₁_pos.le hcb.le
            gcongr
        _ = 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4) := by ring
    linarith
  have hpart2 : ∫ ω, (g ω) ^ 2 ∂μ ≤
      (1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ))) ^ ((1 : ℝ) / 2) *
        (1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 2) := by
    let b₂ : ℝ := 2 * (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2)
    have hb₂_nn : 0 ≤ b₂ := by dsimp [b₂]; positivity
    have hb₂_half : b₂ ≤ c₁ / 2 := by
      dsimp [b₂, c₁]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        2 * (d : ℝ) * (4 * (n : ℝ) * 2) = (16 * (d : ℝ)) * (n : ℝ) := by ring
        _ ≤ (σ ^ 2 * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hsig hnR.le
        _ = 1 * (σ ^ 2 * (n : ℝ) ^ 2) := by ring
    have hb₂_lt : b₂ < c₁ := lt_of_le_of_lt hb₂_half (half_lt_self hc₁_pos)
    have hfac : ∀ ω, (g ω) ^ 2 ≤
        Real.exp (b₂ * (Z ω) ^ 2 / 2) * Real.exp (b₂ * (W ω) ^ 2 / 2) := fun ω ↦ by
      rw [← Real.exp_add]; dsimp [g, b₂]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      push_cast
      have h2zw : 2 * (|Z ω| * |W ω|) ≤ (Z ω) ^ 2 + (W ω) ^ 2 := by
        have hsq : 0 ≤ (|Z ω| - |W ω|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Z ω), sq_abs (W ω)]
      have hdiv_nonneg : 0 ≤ (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2) := by positivity
      calc
        (2 : ℝ) * ((d : ℝ) * |Z ω| * |W ω| / ((n : ℝ) ^ 2 * σ ^ 2))
          = ((d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2)) * (2 * (|Z ω| * |W ω|)) := by ring
        _ ≤ ((d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2)) * ((Z ω) ^ 2 + (W ω) ^ 2) :=
            mul_le_mul_of_nonneg_left h2zw hdiv_nonneg
        _ = 2 * (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2) * (Z ω) ^ 2 / 2 +
              2 * (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2) * (W ω) ^ 2 / 2 := by ring
    have hcs_g : ∫ ω, (g ω) ^ 2 ∂μ ≤
        √(∫ ω, Real.exp (b₂ * (Z ω) ^ 2) ∂μ) * √(∫ ω, Real.exp (b₂ * (W ω) ^ 2) ∂μ) := by
      refine (integral_mono Integrable.of_finite Integrable.of_finite hfac).trans ?_
      have hc := integral_mul_le_sqrt_mul_sqrt_augmentedGSWMeasure M
        (fun ω ↦ Real.exp (b₂ * (Z ω) ^ 2 / 2)) (fun ω ↦ Real.exp (b₂ * (W ω) ^ 2 / 2))
      refine hc.trans_eq ?_
      have hZsq : (fun ω ↦ Real.exp (b₂ * (Z ω) ^ 2 / 2) ^ 2) =
          fun ω ↦ Real.exp (b₂ * (Z ω) ^ 2) := by
        ext ω; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hWsq : (fun ω ↦ Real.exp (b₂ * (W ω) ^ 2 / 2) ^ 2) =
          fun ω ↦ Real.exp (b₂ * (W ω) ^ 2) := by
        ext ω; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hZsq, hWsq]
    have hZ_int : ∫ ω, Real.exp (b₂ * (Z ω) ^ 2) ∂μ ≤ 1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ)) := by
      refine (integral_exp_sq_le_of_subgaussian_tail μ Measurable.of_discrete hb₂_nn hb₂_lt
        hZ_tail).trans ?_
      have hcb_ge : c₁ / 2 ≤ c₁ - b₂ := by linarith
      calc
        1 + 2 * b₂ / (c₁ - b₂) ≤ 1 + 2 * b₂ / (c₁ / 2) :=
          add_le_add_right (div_le_div_of_nonneg_left (by positivity) (half_pos hc₁_pos) hcb_ge) 1
        _ = 1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ)) := by
          dsimp [b₂, c₁]; field_simp [hnR.ne', hσ.ne']; ring
    have hW_int : ∫ ω, Real.exp (b₂ * (W ω) ^ 2) ∂μ ≤
        1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2) := by
      rcases eq_or_lt_of_le (gswHalfVariance_nonneg M) with hV0 | hVpos
      · have hW0 : ∀ ω, W ω = 0 := fun ω ↦ by
          have hMx : ∑ i : Fin d, (M.mulVec x i) ^ 2 = 0 := by
            have := hx.2; rw [← hV0, mul_zero] at this
            exact le_antisymm this (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hMi : ∀ i : Fin d, M.mulVec x i = 0 := fun i ↦ by
            have hsq : (M.mulVec x i) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
              fun _ _ ↦ sq_nonneg _).mp hMx i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp hsq
          simp [W, hMi]
        have hconst : (fun ω ↦ Real.exp (b₂ * (W ω) ^ 2)) = fun _ ↦ (1 : ℝ) := by
          ext ω; simp [hW0 ω]
        rw [hconst]
        simp [μ, ← hV0]
      · let c₂ : ℝ := 1 / (8 * C * gswHalfVariance M)
        have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
        have hb₂_c₂_half : b₂ ≤ c₂ / 2 := by
          dsimp [b₂, c₂]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            2 * (d : ℝ) * (8 * C * gswHalfVariance M * 2)
              = 32 * (d : ℝ) * C * gswHalfVariance M := by ring
            _ ≤ σ ^ 2 * (n : ℝ) ^ 2 := hV
            _ = 1 * (σ ^ 2 * (n : ℝ) ^ 2) := by ring
        have hb₂_c₂_lt : b₂ < c₂ := lt_of_le_of_lt hb₂_c₂_half (half_lt_self hc₂_pos)
        have hW_tail : ∀ u, 0 ≤ u → μ.real {ω | u < |W ω|} ≤ 2 * Real.exp (-c₂ * u ^ 2) :=
          fun u hu ↦ (augmentedGSWMeasure_abs_mulVec_dot_gt_le hM hC0 hVpos hx hu).trans_eq
            (congrArg (2 * Real.exp ·) (by dsimp [c₂]; ring))
        refine (integral_exp_sq_le_of_subgaussian_tail μ Measurable.of_discrete hb₂_nn hb₂_c₂_lt
          hW_tail).trans ?_
        have hcb_ge : c₂ / 2 ≤ c₂ - b₂ := by linarith
        calc
          1 + 2 * b₂ / (c₂ - b₂) ≤ 1 + 2 * b₂ / (c₂ / 2) :=
            add_le_add_right (div_le_div_of_nonneg_left (by positivity) (half_pos hc₂_pos) hcb_ge) 1
          _ = 1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2) := by
            dsimp [b₂, c₂]; field_simp [hnR.ne', hσ.ne', hC0.ne', hVpos.ne']; ring
    have hsqrt_Z : √(∫ ω, Real.exp (b₂ * (Z ω) ^ 2) ∂μ) ≤
        (1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ))) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hZ_int (by positivity)
    have hsqrt_W : √(∫ ω, Real.exp (b₂ * (W ω) ^ 2) ∂μ) ≤
        (1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hW_int (by positivity)
    exact hcs_g.trans (mul_le_mul hsqrt_Z hsqrt_W (Real.sqrt_nonneg _) (by positivity))
  have hsqrt1 : √(∫ ω, (f ω) ^ 2 ∂μ) ≤
      (1 + 20 * (d : ℝ) / (n : ℝ) + 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4)) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hpart1 (by positivity)
  have hsqrt2 : √(∫ ω, (g ω) ^ 2 ∂μ) ≤
      (1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ))) ^ ((1 : ℝ) / 4) *
        (1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) := by
    have hnnA : 0 ≤ 1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ)) := by positivity
    have hnnB : 0 ≤ 1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2) := by
      have := gswHalfVariance_nonneg M; positivity
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hpart2 (by positivity)).trans_eq
      ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hnnA _) (Real.rpow_nonneg hnnB _),
      ← Real.rpow_mul hnnA, ← Real.rpow_mul hnnB]
    norm_num
  exact hmono.trans ((mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (by positivity)).trans_eq
    (by ring))

/-- Finite-$d$ Paley–Zygmund lower bound on
$\mathbb{P}_R(\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le \varepsilon) > 0)$
(`main.tex:1028–1034`). -/
theorem gaussianMatrixMeasure_pos_gswTiltedMeasure_ge {d n : ℕ} {σ ε C δ : ℝ}
    {M : Matrix (Fin d) (Fin n) ℝ} (hd : 0 < d) (h10 : 10 * d ≤ n) (hσ : 0 < σ) (hε : 0 < ε)
    (hC : 1 < C) (hδ : 0 ≤ δ) (hsig : 16 * (d : ℝ) ≤ σ ^ 2 * (n : ℝ))
    (hV : 32 * (d : ℝ) * C * gswHalfVariance M ≤ σ ^ 2 * (n : ℝ) ^ 2)
    (hδbnd : √(8 * (n : ℝ)) * (2 * (d : ℝ) / (σ ^ 2 * (n : ℝ) ^ 2) *
        (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * (d : ℝ))) ≤ δ)
    (heq44 : Real.exp (-(n : ℝ) / 32) ≤ stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)))
    (heq45 : 2 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ)) ≤ (n : ℝ) / 64)
    (hM : IsKomlosMatrix M) :
    let K : ℝ := (1 - C⁻¹)⁻¹ *
      (Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        ((1 + 20 * (d : ℝ) / (n : ℝ) + 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
          (1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ))) ^ ((1 : ℝ) / 4) *
          (1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) +
        2 * Real.exp (-(n : ℝ) / 64))
    K⁻¹ ≤ (gaussianMatrixMeasure d n σ).real
      {R | 0 < (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}} := by
  intro K
  have hn : 0 < n := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1C_pos : 0 < 1 - C⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hW_pos : 0 < gswTiltNorm M σ C := gswTiltNorm_pos M σ hC
  let r : ℝ := √(d : ℝ) * ε / (√(n : ℝ) * σ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hcube_pos : 0 < stdGaussianCubeProb d r := stdGaussianCubeProb_pos hr_pos
  let M₁ : ℝ := ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
    ∂(gaussianMatrixMeasure d n σ)
  have hM1_pos : 0 < M₁ := integral_tilted_slab_pos hd hn hσ hε hC M
  have hM1_ge := integral_tilted_slab_ge hd hn hσ hε.le hC M
  let S_factor : ℝ :=
    (1 + 20 * (d : ℝ) / (n : ℝ) + 4 * √Real.pi * δ * Real.exp (δ ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
      (1 + 32 * (d : ℝ) / (σ ^ 2 * (n : ℝ))) ^ ((1 : ℝ) / 4) *
      (1 + 64 * (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)
  have hS_nn : 0 ≤ S_factor := by
    have := gswHalfVariance_nonneg M; dsimp [S_factor]; positivity
  have hsmall_term : ∀ ω₁ : GSWOutcome n,
      gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real
            {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
          ∫ ω₂, (if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤
              (n : ℝ) / 2 then
            gswPairComparisonFactor M σ ε C (augmentedGSWOutput M ω₁) (augmentedGSWOutput M ω₂)
          else 0) ∂(augmentedGSWMeasure M) ≤
        gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real
            {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} * S_factor := by
    intro ω₁
    by_cases hω₁ : augmentedGSWOutput M ω₁ ∈ gswGoodSet M C
    · exact mul_le_mul_of_nonneg_left
        (integral_small_overlap_gswPairComparisonFactor_le hd h10 hσ hε.le hC hδ hsig hV hδbnd
          hM hω₁)
        (mul_nonneg (gswOutcomeTiltedWeight_nonneg _ _ _ _) measureReal_nonneg)
    · simp [gswOutcomeTiltedWeight_eq_zero_of_notMem hω₁]
  have hsmall_sum : ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        (if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤ (n : ℝ) / 2 then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
                ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      (1 - C⁻¹)⁻¹ * Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        S_factor * M₁ ^ 2 := by
    have h1 := @small_overlap_double_sum_le d n σ ε C hd hn hσ hε.le M
    have h2 : ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real
            {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
          ∫ ω₂, (if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤
              (n : ℝ) / 2 then
            gswPairComparisonFactor M σ ε C (augmentedGSWOutput M ω₁) (augmentedGSWOutput M ω₂)
          else 0) ∂(augmentedGSWMeasure M) ≤ S_factor * M₁ := by
      refine (Finset.sum_le_sum fun ω₁ _ ↦ hsmall_term ω₁).trans_eq ?_
      rw [← Finset.sum_mul, ← integral_tilted_slab_eq_sum]; ring
    have hW_inv : (gswTiltNorm M σ C)⁻¹ * stdGaussianCubeProb d r * M₁ ≤ (1 - C⁻¹)⁻¹ * M₁ ^ 2 := by
      have hsub : (gswTiltNorm M σ C)⁻¹ * stdGaussianCubeProb d r ≤ (1 - C⁻¹)⁻¹ * M₁ := by
        have hmul := mul_le_mul_of_nonneg_left hM1_ge (inv_nonneg.mpr h1C_pos.le)
        have hid : (1 - C⁻¹)⁻¹ * ((gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) * stdGaussianCubeProb d r) =
            (gswTiltNorm M σ C)⁻¹ * stdGaussianCubeProb d r := by
          field_simp [h1C_pos.ne', hW_pos.ne']
        rwa [hid] at hmul
      exact (mul_le_mul_of_nonneg_right hsub hM1_pos.le).trans_eq (by ring)
    refine h1.trans ?_
    calc
      (gswTiltNorm M σ C)⁻¹ *
          Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
          stdGaussianCubeProb d r *
          ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
            (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
            ∫ ω₂, (if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤
                (n : ℝ) / 2 then
              gswPairComparisonFactor M σ ε C (augmentedGSWOutput M ω₁) (augmentedGSWOutput M ω₂)
            else 0) ∂(augmentedGSWMeasure M)
        ≤ (gswTiltNorm M σ C)⁻¹ *
            Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
            stdGaussianCubeProb d r * (S_factor * M₁) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (inv_nonneg.mpr hW_pos.le)
            (Real.exp_nonneg _)) hcube_pos.le)
      _ = Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
            S_factor * ((gswTiltNorm M σ C)⁻¹ * stdGaussianCubeProb d r * M₁) := by ring
      _ ≤ Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
            S_factor * ((1 - C⁻¹)⁻¹ * M₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hW_inv (mul_nonneg (Real.exp_nonneg _) hS_nn)
      _ = (1 - C⁻¹)⁻¹ *
            Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
            S_factor * M₁ ^ 2 := by ring
  have hlarge := large_overlap_double_sum_le_exp_neg_div_sixty_four hd hn hσ hε hC hM heq44 heq45
  have hM2_le : ∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
      ∂(gaussianMatrixMeasure d n σ) ≤ K * M₁ ^ 2 := by
    rw [integral_sq_tilted_slab_eq_split]
    exact (add_le_add hsmall_sum hlarge).trans_eq (by dsimp [K, S_factor]; ring)
  exact gaussianMatrixMeasure_pos_tilted_slab_ge_inv_of_secondMoment_le M σ C ε hM1_pos hM2_le

end Papers.arxiv_2404_03534
