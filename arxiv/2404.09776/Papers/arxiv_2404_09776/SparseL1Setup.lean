module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.RatesAndLinear
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2404_09776.Convergence
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sparse $\ell_1$ Setup, Least-Squares Bilevel Problem, and Linearized Bregman Iteration

Instantiation of the cut-and-project bilevel framework of `arXiv:2404.09776` (`N-LBreI.tex`,
`\eqref{BP}` L102–104, `\eqref{gBP}` L120–126, L313, and Corollary `\ref{coro001}` L636–659) to
elastic-net regularization and linear least squares under standard Lean axioms in
`namespace Papers.arxiv_2404_09776`:

- **Elastic-net outer objective (`l1HalfSqNorm`)**: `1`-strong convexity for `0 ≤ lam`, exact
  coordinatewise Bregman/proximal decomposition via `EuclideanSpace.softThreshold`,
  subdifferential characterization `x* ∈ ∂ω(x) ↔ x = S_λ(x*)`, conjugate gradient
  `∇ω*(x*) = S_λ(x*)`, and Fenchel conjugate formula `ω*(x*) = (1 / 2) * ‖S_λ(x*)‖^2`.
- **Least-squares inner objective (`leastSquaresInner`, `leastSquaresObj`)**: strict convexity of
  `y ↦ (1 / 2) * ‖y - b‖^2`, convexity, differentiability, and gradient `A† (Ax - b)` of
  `x ↦ (1 / 2) * ‖Ax - b‖^2`, operator-norm `C^*`-identities (`norm_comp_adjoint_self`,
  `norm_adjoint_comp_self_eq_norm_comp_adjoint`, `norm_comp_adjoint_pos_of_ne_zero` giving
  `‖A ∘ A†‖ = ‖A† ∘ A‖ = ‖A‖^2`), `IsGradientLipschitz` bounds, nonemptiness of `optSet` in
  finite dimensions via orthogonal projection onto `range A`, normal-equation characterization
  `A† (Ax - b) = 0`, and reduction to `{x | Ax = b}` when `b ∈ range A`.
- **Linearized Bregman Iteration (`IsLBreISeq`) and `coro001`**: exact equivalence with
  Algorithm `\ref{ITS}` (`IsCutProjectSeq`), closed-form dual objective `\eqref{dual001}`,
  existence of exact-dual-step trajectories, convergence `coro001` via `mainth1`, reduction of
  `bilevelSol` to `\eqref{BP}` when `b ∈ range A`, and a concrete underdetermined witness.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Elastic-Net / $\ell_1$ + Half-Squared-Norm Outer Objective -/

section L1HalfSqNorm

variable {ι : Type*} [Fintype ι]

/-- Elastic-net outer objective $\omega(x) = \lambda \|x\|_1 + \frac{1}{2}\|x\|_2^2$ on
`EuclideanSpace ℝ ι` (`\eqref{BP}`, `\eqref{gBP}`). -/
@[expose] noncomputable def l1HalfSqNorm (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  lam * (∑ j : ι, |x j|) + (1 / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `l1HalfSqNorm`. -/
theorem l1HalfSqNorm_def (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    l1HalfSqNorm lam x = lam * (∑ j : ι, |x j|) + (1 / 2) * ‖x‖ ^ 2 := rfl

/-- Evaluation formula for `l1HalfSqNorm`. -/
@[simp, grind =]
theorem l1HalfSqNorm_apply (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    l1HalfSqNorm lam x = lam * (∑ j : ι, |x j|) + (1 / 2) * ‖x‖ ^ 2 := rfl

/-- Vanishing of `l1HalfSqNorm lam` at `0`. -/
theorem l1HalfSqNorm_zero (lam : ℝ) : l1HalfSqNorm lam (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [l1HalfSqNorm_apply]

private lemma convexOn_sum_abs :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ ι ↦ ∑ j : ι, |x j|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    |(a • x + b • y) j| = |a * x j + b * y j| := rfl
    _ ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- For `0 ≤ lam`, `l1HalfSqNorm lam` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_l1HalfSqNorm {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ (1 : ℝ) (l1HalfSqNorm (ι := ι) lam) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun x : EuclideanSpace ℝ ι ↦ l1HalfSqNorm lam x - (1 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ ι ↦ lam * (∑ j : ι, |x j|) := by
    ext x
    simp [l1HalfSqNorm_apply]
  rw [heq]
  exact (convexOn_sum_abs (ι := ι)).smul hlam

/-- For `0 ≤ lam`, `l1HalfSqNorm lam` is globally convex on `Set.univ`. -/
theorem convexOn_l1HalfSqNorm {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (l1HalfSqNorm (ι := ι) lam) :=
  UniformConvexOn.convexOn (strongConvexOn_l1HalfSqNorm hlam) (fun _ ↦ by positivity)

/-- Exact coordinatewise decomposition of the first-order residual
`ω(v) - ω(x) - ⟪x*, v - x⟫` for `ω = l1HalfSqNorm lam` as a sum of scalar proximal gaps. -/
theorem l1HalfSqNorm_sub_sub_inner_eq_sum (lam : ℝ) (x xStar v : EuclideanSpace ℝ ι) :
    l1HalfSqNorm lam v - l1HalfSqNorm lam x - ⟪xStar, v - x⟫_ℝ =
      ∑ j : ι, (((1 / 2) * (xStar j - v j) ^ 2 + lam * |v j|) -
        ((1 / 2) * (xStar j - x j) ^ 2 + lam * |x j|)) := by
  have hinner : ⟪xStar, v - x⟫_ℝ = ∑ j : ι, xStar j * (v j - x j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [l1HalfSqNorm_apply, l1HalfSqNorm_apply, hinner,
    EuclideanSpace.real_norm_sq_eq v, EuclideanSpace.real_norm_sq_eq x,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Subdifferential inclusion from soft thresholding: for `0 ≤ lam`, if `x = S_λ(x*)`, then
`x* ∈ ∂(l1HalfSqNorm lam)(x)`. -/
theorem mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam)
    {x xStar : EuclideanSpace ℝ ι} (hx : x = EuclideanSpace.softThreshold lam xStar) :
    xStar ∈ bregmanSubdiff (l1HalfSqNorm lam) x := by
  rw [mem_bregmanSubdiff_iff]
  intro v
  have hdecomp := l1HalfSqNorm_sub_sub_inner_eq_sum lam x xStar v
  have hsum :
      0 ≤ ∑ j : ι, (((1 / 2) * (xStar j - v j) ^ 2 + lam * |v j|) -
        ((1 / 2) * (xStar j - x j) ^ 2 + lam * |x j|)) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hgap := Real.proximal_gap_softThreshold hlam (xStar j) (v j)
    have hxj : x j = Real.softThreshold lam (xStar j) := by
      rw [hx, EuclideanSpace.softThreshold_apply]
    have hsq : 0 ≤ (1 / 2 : ℝ) * (v j - Real.softThreshold lam (xStar j)) ^ 2 := by positivity
    rw [hxj]
    linarith
  linarith

/-- For `0 ≤ lam`, `0 ∈ ∂(l1HalfSqNorm lam)(0)`. -/
theorem zero_mem_bregmanSubdiff_l1HalfSqNorm {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : EuclideanSpace ℝ ι) ∈ bregmanSubdiff (l1HalfSqNorm lam) 0 :=
  mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam
    (EuclideanSpace.softThreshold_zero_right_of_nonneg hlam).symm

/-- Conjugate gradient formula `∇ω*(x*) = S_λ(x*)` (`N-LBreI.tex:658`) for
`ω = l1HalfSqNorm lam` (`0 ≤ lam`). -/
theorem gradient_fenchelConj_l1HalfSqNorm {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ ι) :
    gradient (fenchelConj (l1HalfSqNorm lam)) xStar = EuclideanSpace.softThreshold lam xStar :=
  (eq_gradient_fenchelConj_of_mem_bregmanSubdiff zero_lt_one (strongConvexOn_l1HalfSqNorm hlam)
    (mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam rfl)).symm

/-- Exact characterization of the subdifferential of `l1HalfSqNorm lam`: for `0 ≤ lam`,
`x* ∈ ∂ω(x) ↔ x = S_λ(x*)`. -/
theorem mem_bregmanSubdiff_l1HalfSqNorm_iff {lam : ℝ} (hlam : 0 ≤ lam)
    {x xStar : EuclideanSpace ℝ ι} :
    xStar ∈ bregmanSubdiff (l1HalfSqNorm lam) x ↔ x = EuclideanSpace.softThreshold lam xStar :=
  ⟨fun hx ↦
      (eq_gradient_fenchelConj_of_mem_bregmanSubdiff zero_lt_one
        (strongConvexOn_l1HalfSqNorm hlam) hx).trans
        (gradient_fenchelConj_l1HalfSqNorm hlam xStar),
    mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam⟩

/-- Closed-form Fenchel conjugate `ω*(x*) = (1 / 2) * ‖S_λ(x*)‖^2` (`N-LBreI.tex:658`) for
`ω = l1HalfSqNorm lam` (`0 ≤ lam`). -/
theorem fenchelConj_l1HalfSqNorm {lam : ℝ} (hlam : 0 ≤ lam) (xStar : EuclideanSpace ℝ ι) :
    fenchelConj (l1HalfSqNorm lam) xStar =
      (1 / 2) * ‖EuclideanSpace.softThreshold lam xStar‖ ^ 2 := by
  let s : EuclideanSpace ℝ ι := EuclideanSpace.softThreshold lam xStar
  have hs_sub : xStar ∈ bregmanSubdiff (l1HalfSqNorm lam) s :=
    mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam rfl
  have hfy : l1HalfSqNorm lam s + fenchelConj (l1HalfSqNorm lam) xStar = ⟪s, xStar⟫_ℝ :=
    ((fenchelYoung_tfae_of_strongConvexOn zero_lt_one (strongConvexOn_l1HalfSqNorm hlam)
      s xStar).out 1 2).mpr hs_sub
  have hinner : ⟪s, xStar⟫_ℝ = ∑ j : ι, s j * xStar j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcoord : ∀ j : ι, s j * xStar j - (lam * |s j| + (1 / 2) * (s j) ^ 2) =
      (1 / 2) * (s j) ^ 2 := fun j ↦ by
    have hsj : s j = Real.softThreshold lam (xStar j) := EuclideanSpace.softThreshold_apply _ _ _
    rcases le_or_gt |xStar j| lam with habs | habs
    · have h0 : s j = 0 := hsj.trans (Real.softThreshold_of_abs_le habs)
      rw [h0]
      norm_num
    · rcases lt_abs.mp habs with hx | hx
      · have hval : s j = xStar j - lam := hsj.trans (Real.softThreshold_of_ge hlam hx.le)
        have hnn : 0 ≤ s j := by linarith
        rw [abs_of_nonneg hnn]
        have hxj : xStar j = s j + lam := by linarith
        rw [hxj]
        ring
      · have hval : s j = xStar j + lam :=
          hsj.trans (Real.softThreshold_of_le_neg hlam (by linarith))
        have hnp : s j ≤ 0 := by linarith
        rw [abs_of_nonpos hnp]
        have hxj : xStar j = s j - lam := by linarith
        rw [hxj]
        ring
  have hfc : fenchelConj (l1HalfSqNorm lam) xStar = (1 / 2) * ‖s‖ ^ 2 := by
    have heq : fenchelConj (l1HalfSqNorm lam) xStar = ⟪s, xStar⟫_ℝ - l1HalfSqNorm lam s := by
      linarith
    rw [heq, hinner, l1HalfSqNorm_apply, EuclideanSpace.real_norm_sq_eq s,
      Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hcoord j
  exact hfc

end L1HalfSqNorm

/-! ### Least-Squares Inner Objective and Operator Norm Identities -/

section LeastSquaresObjective

/-- Inner-level quadratic loss `g(y) = (1 / 2) * ‖y - b‖^2` (`N-LBreI.tex:637`). -/
@[expose] noncomputable def leastSquaresInner {F : Type*} [NormedAddCommGroup F] (b y : F) : ℝ :=
  (1 / 2) * ‖y - b‖ ^ 2

/-- Definitional unfolding of `leastSquaresInner`. -/
theorem leastSquaresInner_def {F : Type*} [NormedAddCommGroup F] (b y : F) :
    leastSquaresInner b y = (1 / 2) * ‖y - b‖ ^ 2 := rfl

/-- Evaluation formula for `leastSquaresInner`. -/
@[simp, grind =]
theorem leastSquaresInner_apply {F : Type*} [NormedAddCommGroup F] (b y : F) :
    leastSquaresInner b y = (1 / 2) * ‖y - b‖ ^ 2 := rfl

/-- `leastSquaresInner b` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_leastSquaresInner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : F) :
    StrongConvexOn Set.univ (1 : ℝ) (leastSquaresInner b) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun y : F ↦ leastSquaresInner b y - (1 : ℝ) / 2 * ‖y‖ ^ 2) =
      fun y : F ↦ (1 / 2) * ‖b‖ ^ 2 - ⟪b, y⟫_ℝ := by
    ext y
    rw [leastSquaresInner_apply, norm_sub_sq_real y b, real_inner_comm y b]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
  dsimp only
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * ‖b‖ ^ 2 = s * ((1 / 2) * ‖b‖ ^ 2) + t * ((1 / 2) * ‖b‖ ^ 2) := by
    rw [← add_mul, hst, one_mul]
  linarith

/-- Global convexity of `leastSquaresInner b`. -/
theorem convexOn_leastSquaresInner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : F) : ConvexOn ℝ Set.univ (leastSquaresInner b) :=
  UniformConvexOn.convexOn (strongConvexOn_leastSquaresInner b) (fun _ ↦ by positivity)

/-- Global strict convexity of `leastSquaresInner b` (`N-LBreI.tex:637–638`). -/
theorem strictConvexOn_leastSquaresInner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : F) :
    StrictConvexOn ℝ Set.univ (leastSquaresInner b) :=
  UniformConvexOn.strictConvexOn (strongConvexOn_leastSquaresInner b)
    (fun r hr ↦ mul_pos (by norm_num) (sq_pos_of_ne_zero hr))

/-- Fréchet derivative of `leastSquaresInner b` at `y`: `HasFDerivAt` with `innerSL ℝ (y - b)`. -/
theorem hasFDerivAt_leastSquaresInner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b y : F) : HasFDerivAt (leastSquaresInner b) (innerSL ℝ (y - b)) y := by
  have hsq : HasFDerivAt (fun z : F ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ (y - b)) (y - b) :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (y - b)
  have hsub : HasFDerivAt (fun z : F ↦ z - b) (ContinuousLinearMap.id ℝ F) y :=
    (hasFDerivAt_id y).sub_const b
  have hcomp := hsq.comp y hsub
  have heq : ((fun z : F ↦ ‖z‖ ^ 2 / 2) ∘ fun z : F ↦ z - b) = leastSquaresInner b := by
    ext z
    dsimp only [Function.comp_apply]
    rw [leastSquaresInner_apply]
    ring
  rw [ContinuousLinearMap.comp_id, heq] at hcomp
  exact hcomp

/-- Global differentiability of `leastSquaresInner b`. -/
theorem differentiable_leastSquaresInner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : F) : Differentiable ℝ (leastSquaresInner b) :=
  fun y ↦ (hasFDerivAt_leastSquaresInner b y).differentiableAt

/-- Gradient formula `∇g(y) = y - b` for `leastSquaresInner b`. -/
theorem gradient_leastSquaresInner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (b y : F) : gradient (leastSquaresInner b) y = y - b :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_leastSquaresInner b y)).gradient

/-- Least-squares inner objective `f(x) = (1 / 2) * ‖Ax - b‖^2` (`\eqref{gBP}`, L313, L636). -/
@[expose] noncomputable def leastSquaresObj {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F)
    (b : F) (x : E) : ℝ :=
  (1 / 2) * ‖A x - b‖ ^ 2

/-- Definitional unfolding of `leastSquaresObj`. -/
theorem leastSquaresObj_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) (x : E) :
    leastSquaresObj A b x = (1 / 2) * ‖A x - b‖ ^ 2 := rfl

/-- Evaluation formula for `leastSquaresObj`. -/
@[simp, grind =]
theorem leastSquaresObj_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) (x : E) :
    leastSquaresObj A b x = (1 / 2) * ‖A x - b‖ ^ 2 := rfl

/-- Composite representation `leastSquaresObj A b = fun x ↦ leastSquaresInner b (A x)`. -/
theorem leastSquaresObj_eq_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) :
    leastSquaresObj A b = fun x : E ↦ leastSquaresInner b (A x) := rfl

/-- Global convexity of `leastSquaresObj A b`. -/
theorem convexOn_leastSquaresObj {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) :
    ConvexOn ℝ Set.univ (leastSquaresObj A b) :=
  convexOn_comp_continuousLinearMap (convexOn_leastSquaresInner b) A

/-- Global differentiability of `leastSquaresObj A b`. -/
theorem differentiable_leastSquaresObj {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F)
    (b : F) : Differentiable ℝ (leastSquaresObj A b) :=
  fun x ↦ ((hasFDerivAt_leastSquaresInner b (A x)).comp x A.hasFDerivAt).differentiableAt

/-- Gradient formula `∇f(x) = A† (Ax - b)` for `leastSquaresObj A b`. -/
theorem gradient_leastSquaresObj {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (b : F) (x : E) :
    gradient (leastSquaresObj A b) x = A.adjoint (A x - b) := by
  rw [leastSquaresObj_eq_comp,
    gradient_comp_continuousLinearMap A (differentiable_leastSquaresInner b) x,
    gradient_leastSquaresInner]

section OperatorNormAndOptimality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `C^*`-norm identity `‖A ∘ A†‖ = ‖A‖^2` on real Hilbert spaces. -/
theorem norm_comp_adjoint_self [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) :
    ‖A.comp A.adjoint‖ = ‖A‖ ^ 2 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self A.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint,
    (ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ⋆[ℝ] F →L[ℝ] E).norm_map A, ← sq] at h
  exact h

/-- Equality of Gram operator norms `‖A† ∘ A‖ = ‖A ∘ A†‖`. -/
theorem norm_adjoint_comp_self_eq_norm_comp_adjoint [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) : ‖A.adjoint.comp A‖ = ‖A.comp A.adjoint‖ := by
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq, norm_comp_adjoint_self]

/-- Strict positivity `0 < ‖A ∘ A†‖` whenever `A ≠ 0`. -/
theorem norm_comp_adjoint_pos_of_ne_zero [CompleteSpace E] [CompleteSpace F] {A : E →L[ℝ] F}
    (hA : A ≠ 0) : 0 < ‖A.comp A.adjoint‖ := by
  rw [norm_comp_adjoint_self]
  exact sq_pos_of_pos (norm_pos_iff.mpr hA)

/-- Sharp gradient-Lipschitz property of `leastSquaresObj A b` with modulus `‖A ∘ A†‖`
(`N-LBreI.tex:648, 653`). -/
theorem isGradientLipschitz_leastSquaresObj [CompleteSpace E] [CompleteSpace F] {A : E →L[ℝ] F}
    (hA : A ≠ 0) (b : F) :
    IsGradientLipschitz ‖A.comp A.adjoint‖ (leastSquaresObj A b) := by
  refine isGradientLipschitz_of_differentiable (norm_comp_adjoint_pos_of_ne_zero hA)
    (differentiable_leastSquaresObj A b) fun u v ↦ ?_
  have hdiff : gradient (leastSquaresObj A b) u - gradient (leastSquaresObj A b) v =
      (A.adjoint.comp A) (u - v) := by
    rw [gradient_leastSquaresObj, gradient_leastSquaresObj, ← map_sub]
    have hsub : (A u - b) - (A v - b) = A (u - v) := by
      rw [map_sub]
      abel
    rw [hsub, ContinuousLinearMap.comp_apply]
  rw [hdiff, ← norm_adjoint_comp_self_eq_norm_comp_adjoint A]
  exact (A.adjoint.comp A).le_opNorm (u - v)

/-- Gradient-Lipschitz property of `leastSquaresObj A b` with modulus `‖A† ∘ A‖`
(`N-LBreI.tex:880`). -/
theorem isGradientLipschitz_leastSquaresObj_adjoint_comp [CompleteSpace E] [CompleteSpace F]
    {A : E →L[ℝ] F} (hA : A ≠ 0) (b : F) :
    IsGradientLipschitz ‖A.adjoint.comp A‖ (leastSquaresObj A b) := by
  rw [norm_adjoint_comp_self_eq_norm_comp_adjoint]
  exact isGradientLipschitz_leastSquaresObj hA b

/-- Gradient-Lipschitz property of `leastSquaresObj A b` with modulus `‖A‖^2`
(`N-LBreI.tex:659`). -/
theorem isGradientLipschitz_leastSquaresObj_norm_sq [CompleteSpace E] [CompleteSpace F]
    {A : E →L[ℝ] F} (hA : A ≠ 0) (b : F) :
    IsGradientLipschitz (‖A‖ ^ 2) (leastSquaresObj A b) := by
  rw [← norm_comp_adjoint_self A]
  exact isGradientLipschitz_leastSquaresObj hA b

/-- Existence of a least-squares minimizer (`(optSet (leastSquaresObj A b)).Nonempty`) whenever
the domain `E` is finite-dimensional, via orthogonal projection of `b` onto `range A`. -/
theorem nonempty_optSet_leastSquaresObj [FiniteDimensional ℝ E] (A : E →L[ℝ] F) (b : F) :
    (optSet (leastSquaresObj A b)).Nonempty := by
  let R : Submodule ℝ F := LinearMap.range (A : E →ₗ[ℝ] F)
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, A x₀ = R.starProjection b :=
    R.starProjection_apply_mem b
  refine ⟨x₀, mem_optSet_iff.mpr fun y ↦ ?_⟩
  have horth : ⟪b - R.starProjection b, A y - A x₀⟫_ℝ = 0 :=
    R.starProjection_inner_eq_zero b (A y - A x₀) ⟨y - x₀, map_sub A y x₀⟩
  rw [← hx₀] at horth
  have hpyth : ‖A y - b‖ ^ 2 = ‖A y - A x₀‖ ^ 2 + ‖A x₀ - b‖ ^ 2 := by
    have hsplit : A y - b = (A y - A x₀) + (A x₀ - b) := by abel
    have horth' : ⟪A y - A x₀, A x₀ - b⟫_ℝ = 0 := by
      have hneg : A x₀ - b = -(b - A x₀) := by abel
      rw [hneg, inner_neg_right, real_inner_comm, horth, neg_zero]
    rw [hsplit, norm_add_sq_real, horth']
    ring
  rw [leastSquaresObj_apply, leastSquaresObj_apply, hpyth]
  have hnn : 0 ≤ ‖A y - A x₀‖ ^ 2 := sq_nonneg _
  linarith

/-- Normal-equation characterization of least-squares minimizers (`N-LBreI.tex:844`):
`x ∈ optSet (leastSquaresObj A b) ↔ A† (Ax - b) = 0`. -/
theorem mem_optSet_leastSquaresObj_iff_adjoint [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (b : F) (x : E) :
    x ∈ optSet (leastSquaresObj A b) ↔ A.adjoint (A x - b) = 0 := by
  rw [mem_optSet_iff_gradient_eq_zero (convexOn_leastSquaresObj A b)
    (differentiable_leastSquaresObj A b x), gradient_leastSquaresObj]

/-- Consistency reduction (`N-LBreI.tex:125–126, 313`): when `b ∈ Set.range A`, the inner
optimal set `optSet (leastSquaresObj A b)` coincides with the solution set `{x | Ax = b}`. -/
theorem optSet_leastSquaresObj_eq_of_mem_range {A : E →L[ℝ] F} {b : F} (hb : b ∈ Set.range A) :
    optSet (leastSquaresObj A b) = {x : E | A x = b} := by
  obtain ⟨x₀, hx₀⟩ := hb
  ext x
  rw [mem_optSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hmin
    have hle := hmin x₀
    rw [leastSquaresObj_apply, leastSquaresObj_apply, hx₀, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero] at hle
    have hsq : ‖A x - b‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · intro hax y
    rw [leastSquaresObj_apply, leastSquaresObj_apply, hax, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero]
    positivity

end OperatorNormAndOptimality

end LeastSquaresObjective

/-! ### Linearized Bregman Iteration (`\eqref{Lbi}`) and Corollary `\ref{coro001}` -/

section LinearizedBregmanIteration

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linearized Bregman iteration `\eqref{Lbi}` (`N-LBreI.tex:642–648`) initialized at
`x 0 = 0`, `x* 0 = 0`:
`x_{k+1} = S_λ(x*_k - t_k • A† (Ax_k - b))`, `x*_{k+1} = x*_k - t_k • A† (Ax_k - b)`. -/
@[expose] noncomputable def IsLBreISeq [CompleteSpace F] (A : EuclideanSpace ℝ ι →L[ℝ] F)
    (b : F) (lam : ℝ) (t : ℕ → ℝ) (x xStar : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 = 0 ∧ xStar 0 = 0 ∧
    ∀ k : ℕ,
      x (k + 1) =
          EuclideanSpace.softThreshold lam (xStar k - t k • A.adjoint (A (x k) - b)) ∧
        xStar (k + 1) = xStar k - t k • A.adjoint (A (x k) - b)

/-- Definitional unfolding of `IsLBreISeq`. -/
theorem isLBreISeq_def [CompleteSpace F] (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) (lam : ℝ)
    (t : ℕ → ℝ) (x xStar : ℕ → EuclideanSpace ℝ ι) :
    IsLBreISeq A b lam t x xStar =
      (x 0 = 0 ∧ xStar 0 = 0 ∧
        ∀ k : ℕ,
          x (k + 1) =
              EuclideanSpace.softThreshold lam (xStar k - t k • A.adjoint (A (x k) - b)) ∧
            xStar (k + 1) = xStar k - t k • A.adjoint (A (x k) - b)) := rfl

/-- Characterization of `IsLBreISeq`. -/
@[simp, grind =]
theorem isLBreISeq_iff [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F} {lam : ℝ}
    {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι} :
    IsLBreISeq A b lam t x xStar ↔
      x 0 = 0 ∧ xStar 0 = 0 ∧
        ∀ k : ℕ,
          x (k + 1) =
              EuclideanSpace.softThreshold lam (xStar k - t k • A.adjoint (A (x k) - b)) ∧
            xStar (k + 1) = xStar k - t k • A.adjoint (A (x k) - b) := Iff.rfl

/-- Initial primal iterate `x 0 = 0` from `IsLBreISeq`. -/
theorem IsLBreISeq.init_primal [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsLBreISeq A b lam t x xStar) : x 0 = 0 := h.1

/-- Initial dual iterate `xStar 0 = 0` from `IsLBreISeq`. -/
theorem IsLBreISeq.init_dual [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsLBreISeq A b lam t x xStar) : xStar 0 = 0 := h.2.1

/-- Primal update equation from `IsLBreISeq`. -/
theorem IsLBreISeq.step_primal [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsLBreISeq A b lam t x xStar) (k : ℕ) :
    x (k + 1) = EuclideanSpace.softThreshold lam (xStar k - t k • A.adjoint (A (x k) - b)) :=
  (h.2.2 k).1

/-- Dual update equation from `IsLBreISeq`. -/
theorem IsLBreISeq.step_dual [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsLBreISeq A b lam t x xStar) (k : ℕ) :
    xStar (k + 1) = xStar k - t k • A.adjoint (A (x k) - b) :=
  (h.2.2 k).2

/-- Primal–dual soft-thresholding link `x (k + 1) = S_λ(xStar (k + 1))` from `IsLBreISeq`. -/
theorem IsLBreISeq.step_primal_eq_softThreshold [CompleteSpace F]
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F} {lam : ℝ} {t : ℕ → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ ι} (h : IsLBreISeq A b lam t x xStar) (k : ℕ) :
    x (k + 1) = EuclideanSpace.softThreshold lam (xStar (k + 1)) := by
  rw [h.step_primal k, h.step_dual k]

/-- Along any `IsLBreISeq` with `0 ≤ lam`, every dual iterate lies in
`∂(l1HalfSqNorm lam)(x_k)`. -/
theorem IsLBreISeq.mem_bregmanSubdiff [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsLBreISeq A b lam t x xStar) (k : ℕ) :
    xStar k ∈ bregmanSubdiff (l1HalfSqNorm lam) (x k) := by
  cases k with
  | zero =>
    rw [h.init_primal, h.init_dual]
    exact zero_mem_bregmanSubdiff_l1HalfSqNorm hlam
  | succ k =>
    exact mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam
      (h.step_primal_eq_softThreshold k)

/-- Along any `IsLBreISeq`, every dual iterate lies in `Set.range A.adjoint`. -/
theorem IsLBreISeq.mem_range_adjoint [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsLBreISeq A b lam t x xStar) (k : ℕ) : xStar k ∈ Set.range A.adjoint := by
  induction k with
  | zero => exact ⟨0, by rw [h.init_dual, map_zero]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w - t k • (A (x k) - b), ?_⟩
    rw [map_sub, map_smul, hw, h.step_dual k]

/-- Exact identification of Linearized Bregman Iteration `\eqref{Lbi}` with Algorithm `\ref{ITS}`
for `ω = l1HalfSqNorm lam` (`0 ≤ lam`) and `f = leastSquaresObj A b` initialized at `0, 0`. -/
theorem isLBreISeq_iff_isCutProjectSeq [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι} :
    IsLBreISeq A b lam t x xStar ↔
      x 0 = 0 ∧ xStar 0 = 0 ∧
        IsCutProjectSeq (l1HalfSqNorm lam) (leastSquaresObj A b) t x xStar := by
  rw [isLBreISeq_iff, isCutProjectSeq_iff]
  refine ⟨fun ⟨hx0, hxs0, hstep⟩ ↦ ⟨hx0, hxs0, ?_, fun k ↦ ?_⟩,
      fun ⟨hx0, hxs0, _, hstep⟩ ↦ ⟨hx0, hxs0, fun k ↦ ?_⟩⟩
  · rw [hx0, hxs0]
    exact zero_mem_bregmanSubdiff_l1HalfSqNorm hlam
  · rcases hstep k with ⟨h1, h2⟩
    rw [gradient_leastSquaresObj, gradient_fenchelConj_l1HalfSqNorm hlam]
    exact ⟨h1, h2⟩
  · rcases hstep k with ⟨h1, h2⟩
    rw [gradient_leastSquaresObj] at h1 h2
    rw [gradient_fenchelConj_l1HalfSqNorm hlam] at h1
    exact ⟨h1, h2⟩

/-- Explicit halfspace constant `dualBeta L (leastSquaresObj A b) x` in `\eqref{dual001}`. -/
theorem dualBeta_leastSquaresObj_eq [CompleteSpace F] (L : ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] F)
    (b : F) (x : EuclideanSpace ℝ ι) :
    dualBeta L (leastSquaresObj A b) x =
      ⟪A.adjoint (A x - b), x⟫_ℝ - 1 / L * ‖A.adjoint (A x - b)‖ ^ 2 := by
  rw [dualBeta_apply, gradient_leastSquaresObj]

/-- Closed-form dual objective `dualObj` for arbitrary `L : ℝ` and `0 ≤ lam`. -/
theorem dualObj_leastSquaresObj_eq [CompleteSpace F] {lam : ℝ} (hlam : 0 ≤ lam) (L : ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) (x xStar : EuclideanSpace ℝ ι) (t : ℝ) :
    dualObj (l1HalfSqNorm lam) L (leastSquaresObj A b) x xStar t =
      (1 / 2) * ‖EuclideanSpace.softThreshold lam (xStar - t • A.adjoint (A x - b))‖ ^ 2 +
        t * (⟪A.adjoint (A x - b), x⟫_ℝ - 1 / L * ‖A.adjoint (A x - b)‖ ^ 2) := by
  rw [dualObj_apply, gradient_leastSquaresObj, fenchelConj_l1HalfSqNorm hlam,
    dualBeta_leastSquaresObj_eq]

/-- Closed-form dual objective `\eqref{dual001}` (`N-LBreI.tex:650–653`) with
`L = ‖A.comp A.adjoint‖` and `0 ≤ lam`. -/
theorem dualObj_leastSquaresObj_norm_comp_adjoint_eq [CompleteSpace F] {lam : ℝ} (hlam : 0 ≤ lam)
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) (x xStar : EuclideanSpace ℝ ι) (t : ℝ) :
    dualObj (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b) x xStar t =
      (1 / 2) * ‖EuclideanSpace.softThreshold lam (xStar - t • A.adjoint (A x - b))‖ ^ 2 +
        t * (⟪A.adjoint (A x - b), x⟫_ℝ -
          ‖A.adjoint (A x - b)‖ ^ 2 / ‖A.comp A.adjoint‖) := by
  rw [dualObj_leastSquaresObj_eq hlam]
  ring

/-- Exact characterization of `IsDualSol` via the explicit minimization problem `\eqref{dual001}`
(`N-LBreI.tex:650–653`). -/
theorem isDualSol_leastSquaresObj_iff [CompleteSpace F] {lam : ℝ} (hlam : 0 ≤ lam)
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) (x xStar : EuclideanSpace ℝ ι) (tHat : ℝ) :
    IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b) x xStar tHat ↔
      0 < tHat ∧
        IsMinOn
          (fun t : ℝ ↦
            (1 / 2) *
                ‖EuclideanSpace.softThreshold lam (xStar - t • A.adjoint (A x - b))‖ ^ 2 +
              t * (⟪A.adjoint (A x - b), x⟫_ℝ -
                ‖A.adjoint (A x - b)‖ ^ 2 / ‖A.comp A.adjoint‖))
          (Set.Ioi 0) tHat := by
  have hfun :
      dualObj (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b) x xStar =
        fun t : ℝ ↦
          (1 / 2) *
              ‖EuclideanSpace.softThreshold lam (xStar - t • A.adjoint (A x - b))‖ ^ 2 +
            t * (⟪A.adjoint (A x - b), x⟫_ℝ -
              ‖A.adjoint (A x - b)‖ ^ 2 / ‖A.comp A.adjoint‖) :=
    funext (dualObj_leastSquaresObj_norm_comp_adjoint_eq hlam A b x xStar)
  rw [isDualSol_iff, hfun]

/-- Existence of an exact-dual-step Linearized Bregman trajectory initialized at `x 0 = 0`,
`xStar 0 = 0` for `0 ≤ lam` and nonzero `A`. -/
theorem exists_isLBreISeq_exactDualStep [CompleteSpace F] {A : EuclideanSpace ℝ ι →L[ℝ] F}
    (hAne : A ≠ 0) (b : F) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ (t : ℕ → ℝ) (x xStar : ℕ → EuclideanSpace ℝ ι),
      IsLBreISeq A b lam t x xStar ∧
        ∀ k : ℕ,
          IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b)
            (x k) (xStar k) (t k) := by
  obtain ⟨t, x, xStar, hx0, hxs0, hseq, hdual⟩ :=
    exists_isCutProjectSeq_exactDualStep zero_lt_one (strongConvexOn_l1HalfSqNorm hlam)
      (norm_comp_adjoint_pos_of_ne_zero hAne) (leastSquaresObj A b)
      (zero_mem_bregmanSubdiff_l1HalfSqNorm hlam)
  exact ⟨t, x, xStar, (isLBreISeq_iff_isCutProjectSeq hlam).mpr ⟨hx0, hxs0, hseq⟩, hdual⟩

/-- **Corollary `coro001`** (`N-LBreI.tex:640–655`, `\eqref{Lbi}`–`\eqref{dual001}`):
for `0 < lam`, nonzero `A : EuclideanSpace ℝ ι →L[ℝ] F` (`[FiniteDimensional ℝ F]`), and any
trajectory `(x, xStar)` generated by `IsLBreISeq A b lam t x xStar` with either exact dual step
sizes `\eqref{dual001}` at every step or a constant step size `c ∈ (0, 2 / ‖A ∘ A†‖)`, `{x k}`
converges to the unique bilevel solution `bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)`. -/
theorem coro001 [FiniteDimensional ℝ F] {A : EuclideanSpace ℝ ι →L[ℝ] F} (hAne : A ≠ 0) (b : F)
    {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (hseq : IsLBreISeq A b lam t x xStar)
    (hstep :
      (∀ k : ℕ,
        IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b)
          (x k) (xStar k) (t k)) ∨
        ∃ c ∈ Set.Ioo 0 (2 / ‖A.comp A.adjoint‖), ∀ k : ℕ, t k = c) :
    Tendsto x atTop (𝓝 (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b))) := by
  obtain ⟨hx0, hxs0, hcp⟩ := (isLBreISeq_iff_isCutProjectSeq hlam.le).mp hseq
  have hstep' :
      IsExactDualStepSeq (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b) t x xStar ∨
        ∃ c ∈ Set.Ioo 0 (2 * (1 : ℝ) / ‖A.comp A.adjoint‖), ∀ k : ℕ, t k = c := by
    rcases hstep with hdual | ⟨c, hc, htc⟩
    · exact Or.inl ((isExactDualStepSeq_iff).mpr hdual)
    · refine Or.inr ⟨c, ?_, htc⟩
      simpa only [mul_one] using hc
  exact mainth1 zero_lt_one (strongConvexOn_l1HalfSqNorm hlam.le)
    (leastSquaresObj_eq_comp A b) hAne (differentiable_leastSquaresInner b)
    (convexOn_leastSquaresInner b) (Or.inr (strictConvexOn_leastSquaresInner b))
    (isGradientLipschitz_leastSquaresObj hAne b) (nonempty_optSet_leastSquaresObj A b)
    hcp ⟨0, by rw [hxs0, map_zero]⟩ hstep'

/-- Equivalence between the bilevel problem `\eqref{BilevelOpt}` and Basis Pursuit `\eqref{BP}`
when `b ∈ Set.range A` (`N-LBreI.tex:125–126, 313`). -/
theorem isBilevelSol_leastSquaresObj_iff_basisPursuit {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    (hb : b ∈ Set.range A) (lam : ℝ) (xBar : EuclideanSpace ℝ ι) :
    IsBilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b) xBar ↔
      A xBar = b ∧ IsMinOn (l1HalfSqNorm lam) {x : EuclideanSpace ℝ ι | A x = b} xBar := by
  rw [isBilevelSol_iff, optSet_leastSquaresObj_eq_of_mem_range hb]
  exact Iff.rfl

/-- When `b ∈ Set.range A`, `bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)` solves the
linearly constrained Basis Pursuit problem `\eqref{BP}` (`N-LBreI.tex:102–104, 125–126`). -/
theorem bilevelSol_leastSquaresObj_of_mem_range {A : EuclideanSpace ℝ ι →L[ℝ] F} {b : F}
    (hb : b ∈ Set.range A) {lam : ℝ} (hlam : 0 ≤ lam) :
    let xBar : EuclideanSpace ℝ ι := bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)
    A xBar = b ∧ IsMinOn (l1HalfSqNorm lam) {x : EuclideanSpace ℝ ι | A x = b} xBar := by
  intro xBar
  have hne : (optSet (leastSquaresObj A b)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hb
    refine ⟨x₀, ?_⟩
    rw [optSet_leastSquaresObj_eq_of_mem_range ⟨x₀, hx₀⟩]
    exact hx₀
  have hsol := bilevelSol_spec zero_lt_one (strongConvexOn_l1HalfSqNorm hlam)
    (convexOn_leastSquaresObj A b) hne
  exact (isBilevelSol_leastSquaresObj_iff_basisPursuit hb lam xBar).mp hsol

end LinearizedBregmanIteration

/-! ### Non-Vacuity / Joint-Satisfiability Witness for `coro001` -/

section NonVacuityWitness

/-- Concrete underdetermined witness (`A : ℝ² → ℝ`, `A (x₀, x₁) = x₀ + x₁`, `b = 2`, `lam = 1`)
jointly satisfying `IsLBreISeq`, exact-dual-step solvability, `coro001` convergence, and the
consistent Basis Pursuit characterization `\eqref{BP}`. -/
theorem exists_nontrivial_coro001_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (b lam : ℝ) (t : ℕ → ℝ)
      (x xStar : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < lam ∧ A ≠ 0 ∧ b ∈ Set.range A ∧ IsLBreISeq A b lam t x xStar ∧
        (∀ k : ℕ,
          IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b)
            (x k) (xStar k) (t k)) ∧
        Tendsto x atTop (𝓝 (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b))) ∧
        (let xBar := bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b);
          A xBar = b ∧ IsMinOn (l1HalfSqNorm lam) {z | A z = b} xBar) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hAe₀ : A e₀ = 1 := by
    simp [A, e₀]
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at hAe₀
    exact zero_ne_one hAe₀
  have hb_range : (2 : ℝ) ∈ Set.range A := ⟨(2 : ℝ) • e₀, by rw [map_smul, hAe₀]; norm_num⟩
  obtain ⟨t, x, xStar, hseq, hdual⟩ :=
    exists_isLBreISeq_exactDualStep hAne (2 : ℝ) zero_le_one
  refine ⟨A, 2, 1, t, x, xStar, zero_lt_one, hAne, hb_range, hseq, hdual, ?_, ?_⟩
  · exact coro001 hAne 2 zero_lt_one hseq (Or.inl hdual)
  · exact bilevelSol_leastSquaresObj_of_mem_range hb_range zero_le_one

end NonVacuityWitness

end Papers.arxiv_2404_09776
