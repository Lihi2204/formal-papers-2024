module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Edmond Chow, Yuanzhe Xi,
   "Posterior Covariance Structures in Gaussian Processes", arXiv:2408.07379 (v2),
   https://arxiv.org/abs/2408.07379v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2408_07379.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Posterior Covariance Structures in Gaussian Processes: Large Bandwidth Regime

Formalization of the large-bandwidth posterior covariance analysis for Gaussian processes with
the unit-variance Gaussian covariance kernel $\kappa_\rho(u, v) = \exp(-\|u - v\|^2 / (2\rho^2))$.
This module establishes the Fréchet derivative and uniform gradient bound for
$t \mapsto R_{S,\rho}(t, y)$, the symmetric distance-to-$S$ upper bound, nodal vanishing
consistency, cumulative boundary-effect distance metrics and weighted local gradient estimates,
large- and small-bandwidth asymptotic consistency, and a two-dimensional multi-node non-vacuity
witness.

## Main declarations

- **Fréchet derivative and uniform gradient bound**:
  `Papers.arxiv_2408_07379.hasFDerivAt_posteriorCov_left`,
  `Papers.arxiv_2408_07379.differentiable_posteriorCov_left`,
  `Papers.arxiv_2408_07379.norm_fderiv_posteriorCov_le`,
  `Papers.arxiv_2408_07379.norm_gradient_posteriorCov_le`,
  `Papers.arxiv_2408_07379.bddAbove_range_norm_gradient_posteriorCov`,
  `Papers.arxiv_2408_07379.iSup_norm_gradient_posteriorCov_le`.
- **Large-bandwidth posterior covariance and variance bounds**:
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_iSup_gradient_mul_dist`,
  `Papers.arxiv_2408_07379.vecMul_inv_kernelMatrix_eq_krigingWeights`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_largeBandwidth_left`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_largeBandwidth_right`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_largeBandwidth`,
  `Papers.arxiv_2408_07379.posteriorVar_le_largeBandwidth`,
  `Papers.arxiv_2408_07379.largeBandwidthBound_eq_zero_iff`.
- **Cumulative boundary-effect metrics and weighted gradient estimate**:
  `Papers.arxiv_2408_07379.sumSqDist`,
  `Papers.arxiv_2408_07379.weightedDist`,
  `Papers.arxiv_2408_07379.pointSetDist_le_weightedDist`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_weighted_gradient`,
  `Papers.arxiv_2408_07379.weighted_gradient_recovers_nearest`.
- **Asymptotic consistency and non-vacuity**:
  `Papers.arxiv_2408_07379.tendsto_gaussianCov_atTop`,
  `Papers.arxiv_2408_07379.tendsto_largeBandwidthBound_atTop_single`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_le_one`,
  `Papers.arxiv_2408_07379.tendsto_largeBandwidthBound_blowup_zero`,
  `Papers.arxiv_2408_07379.nonvacuity_largeBandwidth_2d`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2408.07379v2`), Section 3.2:
- Theorem, `\eqref{eq:case2err1}`, and `\eqref{eq:kxyerror}`:
  `hasFDerivAt_posteriorCov_left`, `norm_gradient_posteriorCov_le`,
  `iSup_norm_gradient_posteriorCov_le`, `abs_posteriorCov_le_iSup_gradient_mul_dist`,
  `abs_posteriorCov_le_largeBandwidth_left`, `abs_posteriorCov_le_largeBandwidth_right`,
  `abs_posteriorCov_le_largeBandwidth`, `posteriorVar_le_largeBandwidth`,
  `largeBandwidthBound_eq_zero_iff`.
- Cumulative boundary-effect metrics `\eqref{eq:2metrics}` and weighted gradient estimate
  `\eqref{eq:case2errWeights}`: `sumSqDist`, `weightedDist`, `pointSetDist_le_weightedDist`,
  `abs_posteriorCov_le_weighted_gradient`, `weighted_gradient_recovers_nearest`.
- Asymptotic behavior as $\rho \to \infty$ (Section 3.2 and Section 4 single-node constant limit)
  and blowup as $\rho \to 0^+$: `tendsto_gaussianCov_atTop`,
  `tendsto_largeBandwidthBound_atTop_single`, `abs_posteriorCov_le_one`,
  `tendsto_largeBandwidthBound_blowup_zero`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Matrix Filter Function ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2408_07379

/-! ### 1. Fréchet Derivative and Uniform Gradient Bound for Posterior Covariance -/

section DerivativeAndGradient

/-- Explicit Fréchet derivative of $u \mapsto R_{S,\rho}(u, y)$ at $t \in \mathbb{R}^d$ for
$\rho \ne 0$, obtained by differentiating $R_{S,\rho}(u, y) = \kappa_\rho(u, y) -
\sum_{i \in \iota} (K_{SS}^{-1} K_{Sy})_i \kappa_\rho(u, s_i)$ term by term. -/
theorem hasFDerivAt_posteriorCov_left {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : ρ ≠ 0) (s : ι → EuclideanSpace ℝ (Fin d))
    (t y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ posteriorCov s ρ u y)
      ((-(gaussianCov ρ t y / ρ ^ 2)) • innerSL ℝ (t - y) -
        ∑ i : ι, krigingWeights s ρ y i •
          ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))) t := by
  have hfun : (fun u ↦ posteriorCov s ρ u y) =
      fun u ↦ gaussianCov ρ u y -
        ∑ i : ι, krigingWeights s ρ y i * gaussianCov ρ u (s i) := by
    ext u
    rw [posteriorCov_eq_sub_dotProduct_krigingWeights, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfun]
  have h0 := hasFDerivAt_gaussianCov_left hρ t y
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun u ↦ krigingWeights s ρ y i * gaussianCov ρ u (s i))
        (krigingWeights s ρ y i •
          ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))) t :=
    fun i _ ↦ (hasFDerivAt_gaussianCov_left hρ t (s i)).const_mul (krigingWeights s ρ y i)
  have hsum := HasFDerivAt.fun_sum hterm
  exact h0.sub hsum

/-- Global differentiability of $u \mapsto R_{S,\rho}(u, y)$ on $\mathbb{R}^d$ for
$\rho \ne 0$. -/
theorem differentiable_posteriorCov_left {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : ρ ≠ 0) (s : ι → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun u ↦ posteriorCov s ρ u y) :=
  fun t ↦ (hasFDerivAt_posteriorCov_left hρ s t y).differentiableAt

private lemma sum_abs_le_sqrt_card_mul_norm_toLp {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∑ i : ι, |w i| ≤ Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 w‖ := by
  have hcs : (∑ i : ι, (1 : ℝ) * |w i|) ^ 2 ≤
      (∑ _i : ι, (1 : ℝ) ^ 2) * (∑ i : ι, |w i| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ |w i|)
  have hcard : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by
    simp
  have hnorm : ‖WithLp.toLp 2 w‖ = Real.sqrt (∑ i : ι, |w i| ^ 2) := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_eq_of_L2 (WithLp.toLp 2 w)
  have hsq : (∑ i : ι, |w i|) ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnorm,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simpa [hcard] using hcs
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Uniform operator-norm bound on the Fréchet derivative of $u \mapsto R_{S,\rho}(u, y)$ for
$\rho > 0$:
$\|D_t R_{S,\rho}(t, y)\| \le
\frac{1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sy}\|_2}{\rho\sqrt{e}}$. -/
theorem norm_fderiv_posteriorCov_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (t y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun u ↦ posteriorCov s ρ u y) t‖ ≤
      (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
        (ρ * Real.sqrt (Real.exp 1)) := by
  have hfd := (hasFDerivAt_posteriorCov_left hρ.ne' s t y).fderiv
  have hfd0 := (hasFDerivAt_gaussianCov_left hρ.ne' t y).fderiv
  have hfd_s : ∀ i : ι,
      (-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i) =
        fderiv ℝ (fun u ↦ gaussianCov ρ u (s i)) t :=
    fun i ↦ ((hasFDerivAt_gaussianCov_left hρ.ne' t (s i)).fderiv).symm
  rw [hfd, ← hfd0]
  have hC_nonneg : 0 ≤ 1 / (ρ * Real.sqrt (Real.exp 1)) := by positivity
  have hsum_le :
      ‖∑ i : ι, krigingWeights s ρ y i •
          ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))‖ ≤
        (Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
          (1 / (ρ * Real.sqrt (Real.exp 1))) := by
    calc ‖∑ i : ι, krigingWeights s ρ y i •
            ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))‖
        ≤ ∑ i : ι, ‖krigingWeights s ρ y i •
            ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))‖ :=
          norm_sum_le _ _
      _ = ∑ i : ι, |krigingWeights s ρ y i| *
            ‖fderiv ℝ (fun u ↦ gaussianCov ρ u (s i)) t‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hfd_s i]
      _ ≤ ∑ i : ι, |krigingWeights s ρ y i| * (1 / (ρ * Real.sqrt (Real.exp 1))) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_fderiv_gaussianCov_le hρ t (s i)) (abs_nonneg _)
      _ = (∑ i : ι, |krigingWeights s ρ y i|) * (1 / (ρ * Real.sqrt (Real.exp 1))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
            (1 / (ρ * Real.sqrt (Real.exp 1))) :=
          mul_le_mul_of_nonneg_right
            (sum_abs_le_sqrt_card_mul_norm_toLp (krigingWeights s ρ y)) hC_nonneg
  calc ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) t -
          ∑ i : ι, krigingWeights s ρ y i •
            ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))‖
      ≤ ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) t‖ +
          ‖∑ i : ι, krigingWeights s ρ y i •
            ((-(gaussianCov ρ t (s i) / ρ ^ 2)) • innerSL ℝ (t - s i))‖ :=
        norm_sub_le _ _
    _ ≤ 1 / (ρ * Real.sqrt (Real.exp 1)) +
          (Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
            (1 / (ρ * Real.sqrt (Real.exp 1))) :=
        add_le_add (norm_fderiv_gaussianCov_le hρ t y) hsum_le
    _ = (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
          (ρ * Real.sqrt (Real.exp 1)) := by ring

/-- Uniform Euclidean norm bound on the gradient $\nabla_t R_{S,\rho}(t, y)$ for $\rho > 0$:
$\|\nabla_t R_{S,\rho}(t, y)\| \le
\frac{1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sy}\|_2}{\rho\sqrt{e}}$. -/
theorem norm_gradient_posteriorCov_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (t y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖ ≤
      (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
        (ρ * Real.sqrt (Real.exp 1)) := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_posteriorCov_le hρ s t y

/-- Boundedness above of the gradient norm $t \mapsto \|\nabla_t R_{S,\rho}(t, y)\|$ over
$\mathbb{R}^d$ for $\rho > 0$. -/
theorem bddAbove_range_norm_gradient_posteriorCov {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    BddAbove (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) :=
  ⟨(1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
      (ρ * Real.sqrt (Real.exp 1)),
    by rintro _ ⟨t, rfl⟩; exact norm_gradient_posteriorCov_le hρ s t y⟩

/-- Supremum gradient bound for $t \mapsto R_{S,\rho}(t, y)$ over $\mathbb{R}^d$ for $\rho > 0$:
$\sup_{t \in \mathbb{R}^d} \|\nabla_t R_{S,\rho}(t, y)\| \le
\frac{1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sy}\|_2}{\rho\sqrt{e}}$. -/
theorem iSup_norm_gradient_posteriorCov_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    (⨆ t : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) ≤
      (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
        (ρ * Real.sqrt (Real.exp 1)) :=
  ciSup_le fun t ↦ norm_gradient_posteriorCov_le hρ s t y

end DerivativeAndGradient

/-! ### 2. Large-Bandwidth Posterior Covariance and Variance Bounds -/

section LargeBandwidthBounds

/-- Distance-to-observation-set posterior covariance bound via the global gradient supremum:
$|R_{S,\rho}(x, y)| \le \left(\sup_{t \in \mathbb{R}^d} \|\nabla_t R_{S,\rho}(t, y)\|\right)
\mathrm{dist}(x, S)$. -/
theorem abs_posteriorCov_le_iSup_gradient_mul_dist {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (x y : EuclideanSpace ℝ (Fin d)) :
    |posteriorCov s ρ x y| ≤
      (⨆ t : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) *
        pointSetDist s x := by
  obtain ⟨m, hm⟩ := exists_mem_pointSetDist s x
  have hvanish : posteriorCov s ρ (s m) y = 0 := posteriorCov_eq_zero_left hρ hs m y
  have hbdd := bddAbove_range_norm_gradient_posteriorCov hρ s y
  have hdiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun u ↦ posteriorCov s ρ u y) z :=
    fun z _ ↦ differentiable_posteriorCov_left hρ.ne' s y z
  have hgrad : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖fderiv ℝ (fun u ↦ posteriorCov s ρ u y) z‖ ≤
        ⨆ t : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖ := by
    intro z _
    have heq : ‖fderiv ℝ (fun u ↦ posteriorCov s ρ u y) z‖ =
        ‖gradient (fun u ↦ posteriorCov s ρ u y) z‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [heq]
    exact le_ciSup hbdd z
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hgrad
    (Set.mem_univ (s m)) (Set.mem_univ x)
  rw [hvanish, sub_zero, Real.norm_eq_abs, hm] at hmvt
  exact hmvt

/-- Transpose symmetry between row and column Kriging weights:
$K_{xS} K_{SS}^{-1} = K_{SS}^{-1} K_{Sx}$ for the symmetric Gaussian kernel. -/
theorem vecMul_inv_kernelMatrix_eq_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun i ↦ gaussianCov ρ x (s i)) ᵥ* (kernelMatrix (gaussianCov ρ) s s)⁻¹ =
      krigingWeights s ρ x := by
  rw [krigingWeights_def, ← Matrix.mulVec_transpose,
    Matrix.transpose_nonsing_inv (kernelMatrix (gaussianCov ρ) s s),
    (isSymm_kernelMatrix (gaussianCov_symm ρ) s).eq]
  congr 1
  ext i
  exact gaussianCov_symm ρ x (s i)

/-- Left-variable large-bandwidth upper bound on $|R_{S,\rho}(x, y)|$:
$|R_{S,\rho}(x, y)| \le \left(1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sy}\|_2\right)
\frac{\mathrm{dist}(x, S)}{\rho\sqrt{e}}$. -/
theorem abs_posteriorCov_le_largeBandwidth_left {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (x y : EuclideanSpace ℝ (Fin d)) :
    |posteriorCov s ρ x y| ≤
      (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
        (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))) := by
  calc |posteriorCov s ρ x y|
      ≤ (⨆ t : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) *
          pointSetDist s x :=
        abs_posteriorCov_le_iSup_gradient_mul_dist hρ hs x y
    _ ≤ ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
          (ρ * Real.sqrt (Real.exp 1))) * pointSetDist s x :=
        mul_le_mul_of_nonneg_right (iSup_norm_gradient_posteriorCov_le hρ s y)
          (pointSetDist_nonneg s x)
    _ = (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
          (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))) := by ring

/-- Right-variable large-bandwidth upper bound on $|R_{S,\rho}(x, y)|$, obtained from the
left-variable bound by symmetry of $R_{S,\rho}$:
$|R_{S,\rho}(x, y)| \le \left(1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sx}\|_2\right)
\frac{\mathrm{dist}(y, S)}{\rho\sqrt{e}}$. -/
theorem abs_posteriorCov_le_largeBandwidth_right {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (x y : EuclideanSpace ℝ (Fin d)) :
    |posteriorCov s ρ x y| ≤
      (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖) *
        (pointSetDist s y / (ρ * Real.sqrt (Real.exp 1))) := by
  rw [posteriorCov_symm]
  exact abs_posteriorCov_le_largeBandwidth_left hρ hs y x

/-- Symmetric large-bandwidth upper bound on $|R_{S,\rho}(x, y)|$:
$|R_{S,\rho}(x, y)| \le \min\left\{
\left(1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sy}\|_2\right)
\frac{\mathrm{dist}(x, S)}{\rho\sqrt{e}},\;
\left(1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sx}\|_2\right)
\frac{\mathrm{dist}(y, S)}{\rho\sqrt{e}}
\right\}$. -/
theorem abs_posteriorCov_le_largeBandwidth {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (x y : EuclideanSpace ℝ (Fin d)) :
    |posteriorCov s ρ x y| ≤
      min
        ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
          (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))))
        ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖) *
          (pointSetDist s y / (ρ * Real.sqrt (Real.exp 1)))) :=
  le_min (abs_posteriorCov_le_largeBandwidth_left hρ hs x y)
    (abs_posteriorCov_le_largeBandwidth_right hρ hs x y)

/-- Large-bandwidth upper bound on the posterior variance $\mathrm{Var}(x) = R_{S,\rho}(x, x)$:
$\mathrm{Var}(x) \le \left(1 + \sqrt{|\iota|}\,\|K_{SS}^{-1} K_{Sx}\|_2\right)
\frac{\mathrm{dist}(x, S)}{\rho\sqrt{e}}$. -/
theorem posteriorVar_le_largeBandwidth {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (x : EuclideanSpace ℝ (Fin d)) :
    posteriorVar s ρ x ≤
      (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖) *
        (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))) := by
  have hnn : 0 ≤ posteriorVar s ρ x := posteriorVar_nonneg hρ hs x
  rw [← abs_of_nonneg hnn, posteriorVar_def]
  exact abs_posteriorCov_le_largeBandwidth_left hρ hs x x

/-- Exact nodal vanishing consistency of the large-bandwidth upper bound: for $\rho > 0$ and a
nonempty finite observation set $S$, the symmetric minimum bound vanishes if and only if
$x \in S$ or $y \in S$. -/
theorem largeBandwidthBound_eq_zero_iff {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    min
      ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
        (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))))
      ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖) *
        (pointSetDist s y / (ρ * Real.sqrt (Real.exp 1)))) = 0 ↔
      x ∈ Set.range s ∨ y ∈ Set.range s := by
  have hden : 0 < ρ * Real.sqrt (Real.exp 1) := by positivity
  have hcy : 0 < 1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := by
    positivity
  have hcx : 0 < 1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖ := by
    positivity
  have hleft_nn : 0 ≤ (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
      (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))) :=
    mul_nonneg hcy.le (div_nonneg (pointSetDist_nonneg s x) hden.le)
  have hright_nn : 0 ≤ (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖) *
      (pointSetDist s y / (ρ * Real.sqrt (Real.exp 1))) :=
    mul_nonneg hcx.le (div_nonneg (pointSetDist_nonneg s y) hden.le)
  have hmin_zero : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (min a b = 0 ↔ a = 0 ∨ b = 0) := by
    intro a b ha hb
    constructor
    · intro h
      rcases le_total a b with hab | hba
      · left; rwa [min_eq_left hab] at h
      · right; rwa [min_eq_right hba] at h
    · rintro (rfl | rfl)
      · exact min_eq_left hb
      · exact min_eq_right ha
  rw [hmin_zero hleft_nn hright_nn, mul_eq_zero, mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff]
  simp only [hcy.ne', hcx.ne', hden.ne', false_or, or_false, pointSetDist_eq_zero_iff]

end LargeBandwidthBounds

/-! ### 3. Boundary Effect Cumulative Metrics and Weighted Gradient Bound -/

section BoundaryEffect

/-- Cumulative squared-distance metric $\sum_{i \in \iota} \|x - s_i\|^2$ measuring the
collective distance of a query point $x \in \mathbb{R}^d$ from all observation locations $S$. -/
noncomputable def sumSqDist {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, ‖x - s i‖ ^ 2

/-- Definitional unfolding of `sumSqDist`. -/
theorem sumSqDist_def {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    sumSqDist s x = ∑ i : ι, ‖x - s i‖ ^ 2 := by rfl

/-- Nonnegativity of `sumSqDist`: $0 \le \sum_{i \in \iota} \|x - s_i\|^2$. -/
theorem sumSqDist_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sumSqDist s x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Lower bound comparing `sumSqDist` with the nearest-neighbor squared distance:
$|\iota| \cdot \mathrm{dist}(x, S)^2 \le \sum_{i \in \iota} \|x - s_i\|^2$. -/
theorem card_mul_sq_pointSetDist_le_sumSqDist {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (Fintype.card ι : ℝ) * pointSetDist s x ^ 2 ≤ sumSqDist s x := by
  rw [sumSqDist_def]
  calc (Fintype.card ι : ℝ) * pointSetDist s x ^ 2
      = ∑ _i : ι, pointSetDist s x ^ 2 := by simp
    _ ≤ ∑ i : ι, ‖x - s i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (pointSetDist_nonneg s x) (pointSetDist_le_dist s x i) 2

/-- Weighted cumulative distance metric $\sum_{i \in \iota} \alpha_i \|x - s_i\|$ from a query
point $x \in \mathbb{R}^d$ to the observation locations $S$. -/
noncomputable def weightedDist {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (α : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, α i * ‖x - s i‖

/-- Definitional unfolding of `weightedDist`. -/
theorem weightedDist_def {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (α : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedDist s α x = ∑ i : ι, α i * ‖x - s i‖ := by rfl

/-- Nonnegativity of `weightedDist` for nonnegative weights $\alpha_i \ge 0$. -/
theorem weightedDist_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedDist s α x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα_nonneg i) (norm_nonneg _)

/-- Comparison between the point-to-set distance and any convex-combination weighted distance:
$\mathrm{dist}(x, S) \le \sum_{i \in \iota} \alpha_i \|x - s_i\|$ whenever $\alpha_i \ge 0$ and
$\sum_{i \in \iota} \alpha_i = 1$. -/
theorem pointSetDist_le_weightedDist {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i : ι, α i = 1) (x : EuclideanSpace ℝ (Fin d)) :
    pointSetDist s x ≤ weightedDist s α x := by
  rw [weightedDist_def]
  calc pointSetDist s x
      = (∑ i : ι, α i) * pointSetDist s x := by rw [hα_sum, one_mul]
    _ = ∑ i : ι, α i * pointSetDist s x := Finset.sum_mul _ _ _
    _ ≤ ∑ i : ι, α i * ‖x - s i‖ :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pointSetDist_le_dist s x i) (hα_nonneg i)

/-- Weighted local gradient posterior covariance bound: for any convex weights $\alpha_i \ge 0$
with $\sum_{i \in \iota} \alpha_i = 1$ and sets $Q_i \subseteq \mathbb{R}^d$ containing the line
segment from $s_i$ to $x$,
$|R_{S,\rho}(x, y)| \le \sum_{i \in \iota} \alpha_i \|x - s_i\|
\sup_{t \in Q_i} \|\nabla_t R_{S,\rho}(t, y)\|$. -/
theorem abs_posteriorCov_le_weighted_gradient {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : ι, α i = 1)
    (x y : EuclideanSpace ℝ (Fin d))
    (Q : ι → Set (EuclideanSpace ℝ (Fin d))) (hQ : ∀ i, segment ℝ (s i) x ⊆ Q i) :
    |posteriorCov s ρ x y| ≤
      ∑ i : ι, α i * ‖x - s i‖ *
        (⨆ t : Q i, ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) := by
  have hrep : posteriorCov s ρ x y =
      ∑ i : ι, α i * (posteriorCov s ρ x y - posteriorCov s ρ (s i) y) := by
    calc posteriorCov s ρ x y
        = (∑ i : ι, α i) * posteriorCov s ρ x y := by rw [hα_sum, one_mul]
      _ = ∑ i : ι, α i * posteriorCov s ρ x y := Finset.sum_mul _ _ _
      _ = ∑ i : ι, α i * (posteriorCov s ρ x y - posteriorCov s ρ (s i) y) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [posteriorCov_eq_zero_left hρ hs i y, sub_zero]
  rw [hrep]
  calc |∑ i : ι, α i * (posteriorCov s ρ x y - posteriorCov s ρ (s i) y)|
      ≤ ∑ i : ι, |α i * (posteriorCov s ρ x y - posteriorCov s ρ (s i) y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, α i * |posteriorCov s ρ x y - posteriorCov s ρ (s i) y| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hα_nonneg i)]
    _ ≤ ∑ i : ι, α i * ‖x - s i‖ *
          (⨆ t : Q i, ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbdd_i : BddAbove (Set.range fun t : Q i ↦
            ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) :=
          ⟨(1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) /
              (ρ * Real.sqrt (Real.exp 1)),
            by rintro _ ⟨t, rfl⟩; exact norm_gradient_posteriorCov_le hρ s t.1 y⟩
        have hdiff_i : ∀ z ∈ segment ℝ (s i) x,
            DifferentiableAt ℝ (fun u ↦ posteriorCov s ρ u y) z :=
          fun z _ ↦ differentiable_posteriorCov_left hρ.ne' s y z
        have hgrad_i : ∀ z ∈ segment ℝ (s i) x,
            ‖fderiv ℝ (fun u ↦ posteriorCov s ρ u y) z‖ ≤
              ⨆ t : Q i, ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖ := by
          intro z hz
          have heq : ‖fderiv ℝ (fun u ↦ posteriorCov s ρ u y) z‖ =
              ‖gradient (fun u ↦ posteriorCov s ρ u y) z‖ := by
            rw [gradient, LinearIsometryEquiv.norm_map]
          rw [heq]
          exact le_ciSup hbdd_i ⟨z, hQ i hz⟩
        have hmvt := (convex_segment (s i) x).norm_image_sub_le_of_norm_fderiv_le hdiff_i hgrad_i
          (left_mem_segment ℝ (s i) x) (right_mem_segment ℝ (s i) x)
        rw [Real.norm_eq_abs] at hmvt
        calc α i * |posteriorCov s ρ x y - posteriorCov s ρ (s i) y|
            ≤ α i * ((⨆ t : Q i, ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) * ‖x - s i‖) :=
              mul_le_mul_of_nonneg_left hmvt (hα_nonneg i)
          _ = α i * ‖x - s i‖ * (⨆ t : Q i, ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) := by
              ring

/-- Specialization of the weighted gradient bound to a point-mass weight at a nearest observation
node $s_m$ with $Q_i = \mathbb{R}^d$ recovers the nearest-neighbor global gradient bound. -/
theorem weighted_gradient_recovers_nearest {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) {m : ι}
    (hm : ‖x - s m‖ = pointSetDist s x) :
    (∑ i : ι, (Pi.single m (1 : ℝ) : ι → ℝ) i * ‖x - s i‖ *
      (⨆ t : (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖)) =
      (⨆ t : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) *
        pointSetDist s x := by
  rw [Finset.sum_eq_single m]
  · have hsup :
        (⨆ t : (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖) =
        ⨆ t : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖ := by
      simpa only [Equiv.Set.univ_apply] using
        (Equiv.Set.univ (EuclideanSpace ℝ (Fin d))).iSup_comp
          (g := fun t ↦ ‖gradient (fun u ↦ posteriorCov s ρ u y) t‖)
    rw [Pi.single_eq_same, one_mul, hm, hsup, mul_comm]
  · intro i _ him
    rw [Pi.single_eq_of_ne him, zero_mul, zero_mul]
  · intro hm_not
    exact absurd (Finset.mem_univ m) hm_not

end BoundaryEffect

/-! ### 4. Asymptotic Consistency and Two-Dimensional Non-Vacuity -/

section AsymptoticsAndNonVacuity

/-- Large-bandwidth constant limit of the Gaussian covariance kernel:
$\lim_{\rho \to \infty} \kappa_\rho(u, v) = 1$ for every $u, v \in \mathbb{R}^d$. -/
theorem tendsto_gaussianCov_atTop {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ρ : ℝ ↦ gaussianCov ρ u v) atTop (𝓝 1) := by
  have hsq : Tendsto (fun ρ : ℝ ↦ 2 * ρ ^ 2) atTop atTop := by
    have hpow : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hpow
  have hdiv : Tendsto (fun ρ : ℝ ↦ -(‖u - v‖ ^ 2 / (2 * ρ ^ 2))) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_const_nhds.div_atTop hsq).neg
  have hexp : Tendsto (fun ρ : ℝ ↦ Real.exp (-(‖u - v‖ ^ 2 / (2 * ρ ^ 2)))) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
  exact hexp.congr fun ρ ↦ (gaussianCov_eq_exp ρ u v).symm

/-- For a single observation node, the Kriging weight equals the prior covariance vector:
$K_{SS}^{-1} K_{Sy} = K_{Sy}$. -/
theorem krigingWeights_unique {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    krigingWeights s ρ y = fun i ↦ gaussianCov ρ (s i) y := by
  have hmat : kernelMatrix (gaussianCov ρ) s s = (1 : Matrix ι ι ℝ) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp
  rw [krigingWeights_def, hmat, inv_one, Matrix.one_mulVec]

/-- Large-bandwidth asymptotic consistency for a single observation node: as $\rho \to \infty$,
both the large-bandwidth upper bound and the posterior covariance $R_{S,\rho}(x, y)$ converge to
$0$. -/
theorem tendsto_largeBandwidthBound_atTop_single {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Unique ι] (s : ι → EuclideanSpace ℝ (Fin d)) (x y : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun ρ : ℝ ↦
        (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
          (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))))
      atTop (𝓝 0) ∧
    Tendsto (fun ρ : ℝ ↦ posteriorCov s ρ x y) atTop (𝓝 0) := by
  have hnorm_w : ∀ ρ : ℝ,
      ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ = gaussianCov ρ (s default) y := by
    intro ρ
    rw [PiLp.norm_eq_of_L2, krigingWeights_unique, Fintype.sum_unique, Real.norm_eq_abs,
      abs_of_pos (gaussianCov_pos ρ (s default) y),
      Real.sqrt_sq (gaussianCov_pos ρ (s default) y).le]
  have hcoeff :
      Tendsto (fun ρ : ℝ ↦
        1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖)
      atTop (𝓝 2) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ 1 + gaussianCov ρ (s default) y) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add (tendsto_gaussianCov_atTop (s default) y)
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h2] at h1
    refine h1.congr fun ρ ↦ ?_
    rw [hnorm_w ρ, Fintype.card_unique, Nat.cast_one, Real.sqrt_one, one_mul]
  have hden : Tendsto (fun ρ : ℝ ↦ ρ * Real.sqrt (Real.exp 1)) atTop atTop :=
    Filter.Tendsto.atTop_mul_const (Real.sqrt_pos.mpr (Real.exp_pos 1)) tendsto_id
  have hfrac :
      Tendsto (fun ρ : ℝ ↦ pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hbound :
      Tendsto (fun ρ : ℝ ↦
        (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
          (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hcoeff.mul hfrac
  have hcov : Tendsto (fun ρ : ℝ ↦ posteriorCov s ρ x y) atTop (𝓝 0) := by
    have hcov_eq : ∀ ρ : ℝ,
        posteriorCov s ρ x y =
          gaussianCov ρ x y - gaussianCov ρ x (s default) * gaussianCov ρ (s default) y := by
      intro ρ
      rw [posteriorCov_eq_sub_dotProduct_krigingWeights, krigingWeights_unique, dotProduct,
        Fintype.sum_unique]
    have hlim :
        Tendsto (fun ρ : ℝ ↦
          gaussianCov ρ x y - gaussianCov ρ x (s default) * gaussianCov ρ (s default) y)
        atTop (𝓝 (1 - 1 * 1)) :=
      (tendsto_gaussianCov_atTop x y).sub
        ((tendsto_gaussianCov_atTop x (s default)).mul
          (tendsto_gaussianCov_atTop (s default) y))
    have hzero : (1 : ℝ) - 1 * 1 = 0 := by norm_num
    rw [hzero] at hlim
    exact hlim.congr fun ρ ↦ (hcov_eq ρ).symm
  exact ⟨hbound, hcov⟩

/-- Global unit bound on posterior covariance for every positive bandwidth $\rho > 0$ and
injective node family: $|R_{S,\rho}(x, y)| \le 1$. -/
theorem abs_posteriorCov_le_one {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |posteriorCov s ρ x y| ≤ 1 := by
  have hsq : |posteriorCov s ρ x y| ^ 2 ≤ 1 ^ 2 := by
    calc |posteriorCov s ρ x y| ^ 2
        ≤ posteriorVar s ρ x * posteriorVar s ρ y :=
          abs_posteriorCov_sq_le_mul_posteriorVar hρ hs x y
      _ ≤ 1 * 1 :=
          mul_le_mul (posteriorVar_le_one hρ hs x) (posteriorVar_le_one hρ hs y)
            (posteriorVar_nonneg hρ hs y) zero_le_one
      _ = 1 ^ 2 := by norm_num
  have habs := (abs_le_of_sq_le_sq' hsq zero_le_one).2
  simpa only [abs_abs] using habs

/-- Small-bandwidth blowup of the large-bandwidth upper bound: whenever $x, y \notin S$, the
minimum upper bound diverges to $+\infty$ as $\rho \to 0^+$, while $|R_{S,\rho}(x, y)| \le 1$
remains uniformly bounded for all $\rho > 0$. -/
theorem tendsto_largeBandwidthBound_blowup_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range s) (hy : y ∉ Set.range s) :
    Tendsto
      (fun ρ : ℝ ↦
        min
          ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ y)‖) *
            (pointSetDist s x / (ρ * Real.sqrt (Real.exp 1))))
          ((1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ x)‖) *
            (pointSetDist s y / (ρ * Real.sqrt (Real.exp 1)))))
      (𝓝[>] 0) atTop ∧
    ∀ {ρ : ℝ}, 0 < ρ → |posteriorCov s ρ x y| ≤ 1 := by
  refine ⟨?_, fun hρ ↦ abs_posteriorCov_le_one hρ hs x y⟩
  have hdx : 0 < pointSetDist s x := pointSetDist_pos_of_notMem s hx
  have hdy : 0 < pointSetDist s y := pointSetDist_pos_of_notMem s hy
  set c : ℝ := min (pointSetDist s x) (pointSetDist s y) / Real.sqrt (Real.exp 1)
  have hc : 0 < c := div_pos (lt_min hdx hdy) (Real.sqrt_pos.mpr (Real.exp_pos 1))
  have hlower : Tendsto (fun ρ : ℝ ↦ c * ρ⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlower
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ_pos : 0 < ρ := hρ
  have hden_pos : 0 < ρ * Real.sqrt (Real.exp 1) := by positivity
  have hbranch : ∀ (a b : EuclideanSpace ℝ (Fin d)),
      min (pointSetDist s x) (pointSetDist s y) ≤ pointSetDist s a →
      c * ρ⁻¹ ≤
        (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ b)‖) *
          (pointSetDist s a / (ρ * Real.sqrt (Real.exp 1))) := by
    intro a b hmin
    have h1 : (1 : ℝ) ≤
        1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ b)‖ :=
      le_add_of_nonneg_right (by positivity)
    have h2 : c * ρ⁻¹ ≤ pointSetDist s a / (ρ * Real.sqrt (Real.exp 1)) := by
      have heq : c * ρ⁻¹ =
          min (pointSetDist s x) (pointSetDist s y) / (ρ * Real.sqrt (Real.exp 1)) := by
        dsimp [c]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right hmin hden_pos.le
    calc c * ρ⁻¹
        ≤ 1 * (pointSetDist s a / (ρ * Real.sqrt (Real.exp 1))) := by
          simpa only [one_mul] using h2
      _ ≤ (1 + Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (krigingWeights s ρ b)‖) *
            (pointSetDist s a / (ρ * Real.sqrt (Real.exp 1))) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg (pointSetDist_nonneg s a) hden_pos.le)
  exact le_min (hbranch x y (min_le_left _ _)) (hbranch y x (min_le_right _ _))

/-- Non-vacuity witness on three non-collinear observation nodes in $\mathbb{R}^2$
($s_0 = (0,0)$, $s_1 = (1,0)$, $s_2 = (0,1)$), off-node query points $x = (1,1)$ and $y = (2,1)$,
bandwidth $\rho = 2$, strictly positive convex weights $(1/2, 1/4, 1/4)$, and bounded open ball
covers $Q_i = B(0, 3)$, instantiating both the large-bandwidth minimum bound and the weighted
local gradient bound. -/
theorem nonvacuity_largeBandwidth_2d :
    let s : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let α : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Metric.ball 0 3
    Function.Injective s ∧ x ∉ Set.range s ∧ y ∉ Set.range s ∧
      |posteriorCov s 2 x y| ≤
        min
          ((1 + Real.sqrt (Fintype.card (Fin 3)) * ‖WithLp.toLp 2 (krigingWeights s 2 y)‖) *
            (pointSetDist s x / (2 * Real.sqrt (Real.exp 1))))
          ((1 + Real.sqrt (Fintype.card (Fin 3)) * ‖WithLp.toLp 2 (krigingWeights s 2 x)‖) *
            (pointSetDist s y / (2 * Real.sqrt (Real.exp 1)))) ∧
      |posteriorCov s 2 x y| ≤
        ∑ i : Fin 3, α i * ‖x - s i‖ *
          (⨆ t : Q i, ‖gradient (fun u ↦ posteriorCov s 2 u y) t‖) := by
  intro s x y α Q
  have hs : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      simp [s] at h0 h1
  have hx : x ∉ Set.range s := by
    rintro ⟨i, hi⟩
    fin_cases i <;>
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hi
      simp [s, x] at h0 h1
  have hy : y ∉ Set.range s := by
    rintro ⟨i, hi⟩
    fin_cases i <;>
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hi
      simp [s, y] at h0 h1
  have hρ : (0 : ℝ) < 2 := by norm_num
  have hα_nonneg : ∀ i : Fin 3, 0 ≤ α i := by
    intro i
    fin_cases i <;> norm_num [α]
  have hα_sum : ∑ i : Fin 3, α i = 1 := by
    simp [Fin.sum_univ_three, α]
    norm_num
  have hnorm_lt : ∀ v : EuclideanSpace ℝ (Fin 2),
      v 0 ^ 2 + v 1 ^ 2 < 9 → v ∈ Metric.ball 0 3 := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hsq : Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) < Real.sqrt 9 := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      simpa only [Real.norm_eq_abs, sq_abs] using hv
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h9] at hsq
  have hx_mem : x ∈ Metric.ball 0 3 := hnorm_lt x (by simp [x]; norm_num)
  have hs_mem : ∀ i : Fin 3, s i ∈ Metric.ball 0 3 := by
    intro i
    fin_cases i <;> exact hnorm_lt _ (by simp [s])
  have hQ : ∀ i : Fin 3, segment ℝ (s i) x ⊆ Q i :=
    fun i ↦ (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 3).segment_subset (hs_mem i) hx_mem
  exact ⟨hs, hx, hy,
    abs_posteriorCov_le_largeBandwidth hρ hs x y,
    abs_posteriorCov_le_weighted_gradient hρ hs hα_nonneg hα_sum x y Q hQ⟩

end AsymptoticsAndNonVacuity

end Papers.arxiv_2408_07379
