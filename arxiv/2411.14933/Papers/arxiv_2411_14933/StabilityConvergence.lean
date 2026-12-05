module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano De Marchi, Giacomo Cappellazzo,
   "Fast-Decaying Polynomial Reproduction", arXiv:2411.14933, https://arxiv.org/abs/2411.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2411_14933.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Stability and Convergence of Fast-Decaying Polynomial Reproduction

This module formalizes Section 3 of Giacomo Cappellazzo and Stefano De Marchi,
*Fast-Decaying Polynomial Reproduction* (`arXiv:2411.14933`):

1. **RL-RBF**: scaled kernels $\Phi_\delta(x,y) = \Phi(\delta^{-1}(x-y))$, strict
   positive definiteness, RBF collocation interpolants, `RKHS.kernelInterpolant` compatibility,
   cardinal functions $\chi_j$, the RL-RBF quasi-interpolant $z_{f,X}$ with basis
   $u_j = \chi_j / \sum_k \chi_k$, nodal exactness, and exact reproduction of $\Pi_0(\mathbb{R}^d)$.
2. **Stability**: ratio-test summability of $(n + 1)^k \varphi(n)$, the stability
   constant $K = 3^d C \sum_{n=0}^\infty (n + 1)^{d+\ell-1} \varphi(n)$, annulus shells $E_n$,
   $(n + 2)^d - (n - 1)^d \le 3^d n^{d-1}$, ball-packing bounds on $X \cap E_n$, moment stability
   $\sum_{x_j \in X} \|x - x_j\|_2^\ell |u_j(x)| \le K q_X^\ell$, and Lebesgue stability.
3. **Convergence**: the closed convex hull $\Omega^*$, compactness and nonempty
   interior on bounded interior-cone domains, $C^k(\Omega^*)$ norms, and $O(h_{X,\Omega}^{m+1})$
   uniform convergence in $L^\infty(\Omega)$ for $f \in C^{m+1}(\Omega^*)$.

## Main declarations

* `scaledRadialKernel`, `isStrictlyPosDefKernel_scaledRadialKernel`,
  `rbfKernelMatrix`, `posDef_rbfKernelMatrix`,
  `rbfInterpolant`, `rbfInterpolant_eq_kernelInterpolant`,
  `rbfCardinalBasis`, `rbfInterpolant_node`,
  `rbfCardinalBasis_node`, `rbfInterpolant_eq_sum_rbfCardinalBasis`,
  `rbfInterpolant_const_one_eq_sum_rbfCardinalBasis`, `rlRbfBasis`,
  `rlRbfApproximant`, `rlRbfApproximant_eq_quasiInterpolant`,
  `rlRbfApproximant_node`, `sum_mul_rlRbfBasis_eq_of_mem_zero`.
* `summable_pow_mul_of_isFastDecayProfile`, `fastDecayStabilityConst`,
  `fastDecayStabilityConst_pos`, `annulusShell`,
  `add_two_pow_sub_sub_one_pow_le`, `ncard_inter_annulusShell_succ_le`,
  `ncard_inter_annulusShell_le`,
  `sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst`,
  `sum_norm_sub_pow_mul_abs_le_of_hasFastDecayingPolyReproduction`,
  `sum_abs_le_lebesgueConst_of_fastDecay`.
* `closedConvexHull`, `subset_closedConvexHull`,
  `convex_closedConvexHull`, `isClosed_closedConvexHull`,
  `isCompact_closedConvexHull`, `nonempty_interior_closedConvexHull`,
  `cDerivSeminorm`, `cNorm`,
  `abs_multiDerivWithin_le_cDerivSeminorm`, `fastDecayConvergenceConst`,
  `abs_sub_quasiInterpolant_le_cDerivSeminorm`,
  `supNormOn_sub_quasiInterpolant_le_cDerivSeminorm`,
  `supNormOn_sub_quasiInterpolant_le_cNorm`.

## Source correspondence

`template.tex` (Section 3):
* Equations:
  `scaledRadialKernel`, `rbfInterpolant`, `rbfCardinalBasis`,
  `rlRbfBasis`, `rlRbfApproximant`,
  `rlRbfApproximant_eq_quasiInterpolant`,
  `sum_mul_rlRbfBasis_eq_of_mem_zero`.
* Theorem:
  `summable_pow_mul_of_isFastDecayProfile`, `fastDecayStabilityConst`,
  `annulusShell`, `add_two_pow_sub_sub_one_pow_le`,
  `ncard_inter_annulusShell_le`,
  `sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst`,
  `sum_norm_sub_pow_mul_abs_le_of_hasFastDecayingPolyReproduction`,
  `sum_abs_le_lebesgueConst_of_fastDecay`.
* Theorem:
  `closedConvexHull`, `cDerivSeminorm`, `cNorm`,
  `abs_sub_quasiInterpolant_le_cDerivSeminorm`,
  `supNormOn_sub_quasiInterpolant_le_cDerivSeminorm`,
  `supNormOn_sub_quasiInterpolant_le_cNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14933

open Set Filter MeasureTheory Matrix RadialBasis
open scoped InnerProductSpace Topology ContDiff ENNReal Matrix

/-! ### 1. Rescaled Localized Radial Basis Functions (RL-RBF) -/

/-- Scaled translation-invariant kernel $\Phi_\delta(x, y) = \Phi(\delta^{-1}(x - y))$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledRadialKernel {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := Φ (δ⁻¹ • (x - y))

/-- Definitional unfolding of `RadialBasis.scaledRadialKernel`. -/
theorem scaledRadialKernel_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : scaledRadialKernel Φ δ x y = Φ (δ⁻¹ • (x - y)) := rfl

@[simp, grind =]
theorem scaledRadialKernel_apply {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : scaledRadialKernel Φ δ x y = Φ (δ⁻¹ • (x - y)) := rfl

/-- Scaling a strictly positive-definite translation-invariant kernel `(x, y) ↦ Φ (x - y)` by any
nonzero `δ ≠ 0` preserves `Matrix.IsStrictlyPosDefKernel`. -/
theorem isStrictlyPosDefKernel_scaledRadialKernel {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun x y ↦ Φ (x - y))) {δ : ℝ} (hδ : δ ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (scaledRadialKernel Φ δ) := by
  have heq : scaledRadialKernel Φ δ =
      fun x y : EuclideanSpace ℝ (Fin d) ↦ (fun a b ↦ Φ (a - b)) (δ⁻¹ • x) (δ⁻¹ • y) := by
    ext x y; simp only [scaledRadialKernel_apply, smul_sub]
  rw [heq]
  exact hΦ.comp_injective (smul_right_injective (EuclideanSpace ℝ (Fin d)) (inv_ne_zero hδ))

/-- Nodal collocation matrix $(\Phi_\delta(x_i, x_j))_{x_i, x_j \in X}$ on a finite set `X`. -/
noncomputable def rbfKernelMatrix {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : Matrix X X ℝ :=
  Matrix.of fun i j ↦ scaledRadialKernel Φ δ i.1 j.1

/-- Definitional unfolding of `RadialBasis.rbfKernelMatrix`. -/
theorem rbfKernelMatrix_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    rbfKernelMatrix Φ δ X = Matrix.of fun i j ↦ scaledRadialKernel Φ δ i.1 j.1 := rfl

@[simp, grind =]
theorem rbfKernelMatrix_apply {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (i j : X) :
    rbfKernelMatrix Φ δ X i j = scaledRadialKernel Φ δ i.1 j.1 := rfl

/-- For a strictly positive-definite translation-invariant kernel and `δ ≠ 0`, `rbfKernelMatrix` is
positive definite on every finite node set `X`. -/
theorem posDef_rbfKernelMatrix {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun x y ↦ Φ (x - y))) {δ : ℝ} (hδ : δ ≠ 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : (rbfKernelMatrix Φ δ X).PosDef :=
  (isStrictlyPosDefKernel_scaledRadialKernel hΦ hδ).posDef_of_injective Subtype.val_injective

/-- Classical RBF interpolant $s_{f, X, \Phi_\delta}(x) = \sum_{x_j \in X} \alpha_j
\Phi_\delta(x - x_j)$ with $\alpha = (K_X)^{-1} f|_X$. -/
noncomputable def rbfInterpolant {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact dotProduct (fun j : X ↦ scaledRadialKernel Φ δ x j.1)
    ((rbfKernelMatrix Φ δ X)⁻¹ *ᵥ fun i : X ↦ f i.1)

/-- Definitional unfolding of `RadialBasis.rbfInterpolant`. -/
theorem rbfInterpolant_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant Φ δ f X x = ∑ j : X, scaledRadialKernel Φ δ x j.1 *
      (by classical exact ((rbfKernelMatrix Φ δ X)⁻¹ *ᵥ fun i : X ↦ f i.1) j) := by
  classical rfl

/-- Compatibility of `RadialBasis.rbfInterpolant` with the Kolmogorov native-space
`RKHS.kernelInterpolant` whenever `scaledRadialKernel Φ δ` is positive semidefinite. -/
theorem rbfInterpolant_eq_kernelInterpolant {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hk : Matrix.PosSemidef (scaledRadialKernel Φ δ)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfInterpolant Φ δ f X x = (by
      classical
      exact RKHS.kernelInterpolant hk.KolmogorovSpace
        (Subtype.val : X → EuclideanSpace ℝ (Fin d)) (fun i : X ↦ f i.1) x) := by
  intro _; classical
  rw [RKHS.kernelInterpolant_apply_eq_dotProduct]
  have hmat : RKHS.collocationMatrix hk.KolmogorovSpace
      (Subtype.val : X → EuclideanSpace ℝ (Fin d)) = rbfKernelMatrix Φ δ X := by
    ext i j; simp [hk.rkhs_kernel_one]
  have hvec : (fun j : X ↦ RKHS.kernel hk.KolmogorovSpace x j.1 1) =
      fun j : X ↦ scaledRadialKernel Φ δ x j.1 := funext fun j ↦ hk.rkhs_kernel_one x j.1
  rw [hmat, hvec]; rfl

/-- Cardinal basis function $\chi_j(x)$ associated with the RBF interpolation problem at `x_j ∈ X`
(evaluating to `0` when `x_j ∉ X`). -/
noncomputable def rbfCardinalBasis {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x_j x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x_j ∈ X then rbfInterpolant Φ δ (fun y ↦ if y = x_j then 1 else 0) X x else 0

/-- Definitional unfolding of `RadialBasis.rbfCardinalBasis`. -/
theorem rbfCardinalBasis_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x_j x : EuclideanSpace ℝ (Fin d)) :
    rbfCardinalBasis Φ δ X x_j x = (by
      classical
      exact if x_j ∈ X then rbfInterpolant Φ δ (fun y ↦ if y = x_j then 1 else 0) X x else 0) :=
  rfl

/-- Exact nodal interpolation property $s_{f, X, \Phi_\delta}(x_j) = f(x_j)$ for $x_j \in X$ when
`(x, y) ↦ Φ (x - y)` is strictly positive definite and `δ ≠ 0`. -/
theorem rbfInterpolant_node {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun x y ↦ Φ (x - y))) {δ : ℝ} (hδ : δ ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {X : Finset (EuclideanSpace ℝ (Fin d))}
    {x_j : EuclideanSpace ℝ (Fin d)} (hx_j : x_j ∈ X) :
    rbfInterpolant Φ δ f X x_j = f x_j := by
  classical
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_rbfKernelMatrix hΦ hδ X).isUnit
  have hmul : rbfKernelMatrix Φ δ X *ᵥ ((rbfKernelMatrix Φ δ X)⁻¹ *ᵥ fun i : X ↦ f i.1) =
      fun i : X ↦ f i.1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  exact congrFun hmul ⟨x_j, hx_j⟩

/-- Kronecker delta property $\chi_j(x_k) = \delta_{k, j}$ of `rbfCardinalBasis` at nodes in `X`. -/
theorem rbfCardinalBasis_node {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun x y ↦ Φ (x - y))) {δ : ℝ} (hδ : δ ≠ 0)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x_j x_k : EuclideanSpace ℝ (Fin d)}
    (hx_j : x_j ∈ X) (hx_k : x_k ∈ X) :
    rbfCardinalBasis Φ δ X x_j x_k = (by classical exact if x_k = x_j then 1 else 0) := by
  classical
  simp only [rbfCardinalBasis_def, hx_j, ↓reduceIte, rbfInterpolant_node hΦ hδ _ hx_k]

/-- Expansion of `rbfInterpolant` in terms of `rbfCardinalBasis`:
$s_{f, X, \Phi_\delta}(x) = \sum_{x_j \in X} f(x_j) \chi_j(x)$. -/
theorem rbfInterpolant_eq_sum_rbfCardinalBasis {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant Φ δ f X x = ∑ x_j ∈ X, f x_j * rbfCardinalBasis Φ δ X x_j x := by
  classical
  have hvec : (fun i : X ↦ f i.1) =
      ∑ k : X, f k.1 • (fun i : X ↦ if i.1 = k.1 then (1 : ℝ) else 0) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; have hne : i.1 ≠ k.1 := fun h ↦ hki (Subtype.ext h.symm); simp [hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  change dotProduct (fun j : X ↦ scaledRadialKernel Φ δ x j.1)
    ((rbfKernelMatrix Φ δ X)⁻¹ *ᵥ fun i : X ↦ f i.1) = _
  rw [hvec, Matrix.mulVec_sum, dotProduct_sum]
  calc ∑ k : X, dotProduct (fun j : X ↦ scaledRadialKernel Φ δ x j.1)
          ((rbfKernelMatrix Φ δ X)⁻¹ *ᵥ (f k.1 • fun i : X ↦ if i.1 = k.1 then (1 : ℝ) else 0))
      = ∑ k : X, f k.1 * rbfCardinalBasis Φ δ X k.1 x := Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, rbfCardinalBasis_def, k.2,
          ↓reduceIte]; rfl
    _ = ∑ k ∈ X.attach, f k.1 * rbfCardinalBasis Φ δ X k.1 x := by rw [Finset.univ_eq_attach]
    _ = ∑ x_j ∈ X, f x_j * rbfCardinalBasis Φ δ X x_j x :=
        Finset.sum_attach X (fun x_j ↦ f x_j * rbfCardinalBasis Φ δ X x_j x)

/-- Constant-one RBF interpolant identity
$s_{1, X, \Phi_\delta}(x) = \sum_{x_k \in X} \chi_k(x)$. -/
theorem rbfInterpolant_const_one_eq_sum_rbfCardinalBasis {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant Φ δ (fun _ ↦ 1) X x = ∑ x_k ∈ X, rbfCardinalBasis Φ δ X x_k x := by
  simpa using rbfInterpolant_eq_sum_rbfCardinalBasis Φ δ (fun _ ↦ 1) X x

/-- Normalized RL-RBF basis function $u_j(x) = \chi_j(x) / \sum_{x_k \in X} \chi_k(x)$. -/
noncomputable def rlRbfBasis {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x_j x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rbfCardinalBasis Φ δ X x_j x / ∑ x_k ∈ X, rbfCardinalBasis Φ δ X x_k x

/-- Definitional unfolding of `RadialBasis.rlRbfBasis`. -/
theorem rlRbfBasis_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x_j x : EuclideanSpace ℝ (Fin d)) :
    rlRbfBasis Φ δ X x_j x =
      rbfCardinalBasis Φ δ X x_j x / ∑ x_k ∈ X, rbfCardinalBasis Φ δ X x_k x := rfl

/-- Rescaled Localized RBF (RL-RBF) approximant
$z_{f, X}(x) = s_{f, X, \Phi_\delta}(x) / s_{1, X, \Phi_\delta}(x)$. -/
noncomputable def rlRbfApproximant {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rbfInterpolant Φ δ f X x / rbfInterpolant Φ δ (fun _ ↦ 1) X x

/-- Definitional unfolding of `RadialBasis.rlRbfApproximant`. -/
theorem rlRbfApproximant_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    rlRbfApproximant Φ δ f X x =
      rbfInterpolant Φ δ f X x / rbfInterpolant Φ δ (fun _ ↦ 1) X x := rfl

/-- Quasi-interpolant representation of `rlRbfApproximant`:
$z_{f, X}(x) = \sum_{x_j \in X} f(x_j) u_j(x)$. -/
theorem rlRbfApproximant_eq_quasiInterpolant {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    rlRbfApproximant Φ δ f X x = quasiInterpolant (rlRbfBasis Φ δ) f X x := by
  rw [rlRbfApproximant_def, rbfInterpolant_eq_sum_rbfCardinalBasis,
    rbfInterpolant_const_one_eq_sum_rbfCardinalBasis, quasiInterpolant_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [rlRbfBasis_def, mul_div_assoc]

/-- Exact nodal interpolation $z_{f, X}(x_i) = f(x_i)$ for $x_i \in X$ when `(x, y) ↦ Φ (x - y)` is
strictly positive definite and `δ ≠ 0`. -/
theorem rlRbfApproximant_node {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun x y ↦ Φ (x - y))) {δ : ℝ} (hδ : δ ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {X : Finset (EuclideanSpace ℝ (Fin d))}
    {x_i : EuclideanSpace ℝ (Fin d)} (hx_i : x_i ∈ X) :
    rlRbfApproximant Φ δ f X x_i = f x_i := by
  rw [rlRbfApproximant_def, rbfInterpolant_node hΦ hδ f hx_i,
    rbfInterpolant_node hΦ hδ (fun _ ↦ 1) hx_i, div_one]

private lemma eq_of_mem_euclideanPolySubspace_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d 0) (x y : EuclideanSpace ℝ (Fin d)) : p x = p y := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨α, hα⟩, rfl⟩ := hu
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα)
    dsimp only; rw [hα0, euclideanMonomial_zero_index, euclideanMonomial_zero_index]
  | zero => rfl
  | add _ _ _ _ hu hv => simp [hu, hv]
  | smul _ _ _ hu => simp [hu]

/-- Exact reproduction of constant functions (`euclideanPolySubspace d 0`) by `rlRbfBasis` at any
point `x` where the cardinal sum $\sum_{x_k \in X} \chi_k(x)$ is nonzero. -/
theorem sum_mul_rlRbfBasis_eq_of_mem_zero {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hsum : ∑ x_k ∈ X, rbfCardinalBasis Φ δ X x_k x ≠ 0) :
    ∀ p ∈ euclideanPolySubspace d 0, ∑ x_j ∈ X, p x_j * rlRbfBasis Φ δ X x_j x = p x := fun p hp ↦
  calc ∑ x_j ∈ X, p x_j * rlRbfBasis Φ δ X x_j x
      = ∑ x_j ∈ X, p x * (rbfCardinalBasis Φ δ X x_j x / ∑ x_k ∈ X, rbfCardinalBasis Φ δ X x_k x) :=
        Finset.sum_congr rfl fun x_j _ ↦ by
          rw [eq_of_mem_euclideanPolySubspace_zero hp x_j x, rlRbfBasis_def]
    _ = p x * ((∑ x_j ∈ X, rbfCardinalBasis Φ δ X x_j x) /
          ∑ x_k ∈ X, rbfCardinalBasis Φ δ X x_k x) := by rw [← Finset.mul_sum, Finset.sum_div]
    _ = p x := by rw [div_self hsum, mul_one]

/-! ### 2. Stability of Fast-Decaying Polynomial Reproduction -/

/-- Ratio-test summability: for every fast-decay profile `φ` and every `k : ℕ`, the weighted
series $\sum_{n=0}^\infty (n + 1)^k \varphi(n)$ converges. -/
theorem summable_pow_mul_of_isFastDecayProfile {φ : ℝ → ℝ} (hφ : IsFastDecayProfile φ) (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * φ (n : ℝ)) := by
  obtain ⟨hpos, -, L, hL_lt, htend_φ⟩ := isFastDecayProfile_iff.mp hφ
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ k * φ (n : ℝ)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦
    mul_pos (pow_pos (by positivity) k) (hpos n (Nat.cast_nonneg n))
  have htend_one : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
      ext n; have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_ratio : Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (𝓝 L) := by
    have hfun : (fun n : ℕ ↦ a (n + 1) / a n) =
        fun n : ℕ ↦ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ k * (φ ((n : ℝ) + 1) / φ (n : ℝ)) := by
      ext n; dsimp [a]
      rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, div_pow]; ring
    rw [hfun, show L = 1 ^ k * L by simp]
    exact (htend_one.pow k).mul htend_φ
  let r : ℝ := (max L 0 + 1) / 2
  have hLr : L < r := by dsimp [r]; linarith [le_max_left L 0]
  have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_right L 0]
  have hr_lt_one : r < 1 := by dsimp [r]; linarith [max_lt hL_lt zero_lt_one]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_ratio.eventually (Iio_mem_nhds hLr))
  have hstep : ∀ n ≥ N, a (n + 1) ≤ r * a n := fun n hn ↦
    ((div_lt_iff₀ (ha_pos n)).mp (hN n hn)).le
  have hind : ∀ m : ℕ, a (m + N) ≤ a N * r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc a (m + 1 + N) = a ((m + N) + 1) := by ring_nf
        _ ≤ r * a (m + N) := hstep (m + N) (Nat.le_add_left N m)
        _ ≤ r * (a N * r ^ m) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = a N * r ^ (m + 1) := by ring
  have hgeom : Summable (fun m : ℕ ↦ a N * r ^ m) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left (a N)
  exact (summable_nat_add_iff N).mp
    (Summable.of_nonneg_of_le (fun m ↦ (ha_pos (m + N)).le) hind hgeom)

/-- Explicit fast-decay stability constant
$K(\ell, C, \varphi, d) = 3^d C \sum_{n=0}^\infty (n + 1)^{d + \ell - 1} \varphi(n)$. -/
noncomputable def fastDecayStabilityConst (d ℓ : ℕ) (C : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (3 : ℝ) ^ d * C * ∑' n : ℕ, ((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ)

/-- Definitional unfolding of `RadialBasis.fastDecayStabilityConst`. -/
theorem fastDecayStabilityConst_def (d ℓ : ℕ) (C : ℝ) (φ : ℝ → ℝ) :
    fastDecayStabilityConst d ℓ C φ =
      (3 : ℝ) ^ d * C * ∑' n : ℕ, ((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ) := rfl

/-- Strict positivity of `fastDecayStabilityConst d ℓ C φ` when `0 < C` and
`IsFastDecayProfile φ`. -/
theorem fastDecayStabilityConst_pos (d ℓ : ℕ) {C : ℝ} (hC : 0 < C) {φ : ℝ → ℝ}
    (hφ : IsFastDecayProfile φ) : 0 < fastDecayStabilityConst d ℓ C φ := by
  obtain ⟨hpos, -, -⟩ := isFastDecayProfile_iff.mp hφ
  have hsum := summable_pow_mul_of_isFastDecayProfile hφ (d + ℓ - 1)
  have h0_pos : 0 < (((0 : ℕ) : ℝ) + 1) ^ (d + ℓ - 1) * φ ((0 : ℕ) : ℝ) := by
    simpa using hpos 0 le_rfl
  rw [fastDecayStabilityConst_def]
  exact mul_pos (mul_pos (by positivity) hC) (h0_pos.trans_le (hsum.le_tsum 0 fun k _ ↦
    mul_nonneg (pow_nonneg (by positivity) _) (hpos k (Nat.cast_nonneg k)).le))

/-- Closed Euclidean annulus shell $E_n = \{y : n q \le \|y - x\|_2 \le (n + 1) q\}$. -/
def annulusShell {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (q : ℝ) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | (n : ℝ) * q ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ ((n : ℝ) + 1) * q}

/-- Definitional unfolding of `RadialBasis.annulusShell`. -/
theorem annulusShell_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (q : ℝ) (n : ℕ) :
    annulusShell x q n = {y | (n : ℝ) * q ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ ((n : ℝ) + 1) * q} := rfl

@[simp, grind =]
theorem mem_annulusShell_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {q : ℝ} {n : ℕ} :
    y ∈ annulusShell x q n ↔ (n : ℝ) * q ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ ((n : ℝ) + 1) * q := Iff.rfl

/-- Polynomial shell-volume bound $(n + 2)^d - (n - 1)^d \le 3^d n^{d - 1}$ for $d, n \ge 1$. -/
theorem add_two_pow_sub_sub_one_pow_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n : ℝ) + 2) ^ d - ((n : ℝ) - 1) ^ d ≤ (3 : ℝ) ^ d * (n : ℝ) ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero => simp only [zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]; linarith
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hih := ih hk1
    simp only [Nat.add_sub_cancel] at hih ⊢
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_sub_nonneg : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn_real
    have hsplit : ((n : ℝ) + 2) ^ (k + 2) - ((n : ℝ) - 1) ^ (k + 2) =
        ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) - 1) ^ (k + 1)) +
          3 * ((n : ℝ) - 1) ^ (k + 1) := by ring
    have hstep1 : ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) - 1) ^ (k + 1)) +
          3 * ((n : ℝ) - 1) ^ (k + 1) ≤
        (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) + 2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k +
          3 * ((n : ℝ) - 1) ^ (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
      have hexp : ((n : ℝ) + 2) * ((3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k) =
          (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) + 2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k := by
        rw [pow_succ' (n : ℝ) k]; ring
      linarith
    have hstep2 : 2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k + 3 * ((n : ℝ) - 1) ^ (k + 1) ≤
        2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hpart1 : 2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k ≤
            (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by
          calc 2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k
              = ((3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k) * 2 := by ring
            _ ≤ ((3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hn2_real (by positivity)
            _ = (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by rw [pow_succ' (n : ℝ) k]; ring
        have hpart2 : 3 * ((n : ℝ) - 1) ^ (k + 1) ≤
            (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by
          have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk1
          have hnpow : ((n : ℝ) - 1) ^ (k + 1) ≤ (n : ℝ) ^ (k + 1) :=
            pow_le_pow_left₀ hn_sub_nonneg (by linarith) (k + 1)
          exact mul_le_mul h3 hnpow (pow_nonneg hn_sub_nonneg _) (by positivity)
        linarith
    rw [hsplit]
    calc ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ (k + 1) - ((n : ℝ) - 1) ^ (k + 1)) +
            3 * ((n : ℝ) - 1) ^ (k + 1)
        ≤ (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) + 2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ k +
            3 * ((n : ℝ) - 1) ^ (k + 1) := hstep1
      _ ≤ (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) +
            2 * (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by linarith [hstep2]
      _ = (3 : ℝ) ^ (k + 2) * (n : ℝ) ^ (k + 1) := by rw [pow_succ' (3 : ℝ) (k + 1)]; ring

/-- Volume-packing bound on positive annulus shells (`n ≥ 1`): for `d ≥ 1` and a finite node set
`X` with positive separation radius `q_X`, at most `(n + 2)^d - (n - 1)^d` nodes of `X` lie in
`annulusShell x q_X n`. -/
theorem ncard_inter_annulusShell_succ_le {d : ℕ} (hd : 1 ≤ d)
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hq : 0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    (((X : Set (EuclideanSpace ℝ (Fin d))) ∩
        annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) n).ncard :
          ℝ) ≤ ((n : ℝ) + 2) ^ d - ((n : ℝ) - 1) ^ d := by
  classical
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  let S := X.filter fun y ↦ y ∈ annulusShell x q n
  have hS_coe : (X : Set (EuclideanSpace ℝ (Fin d))) ∩ annulusShell x q n = (S : Set _) := by
    ext y; simp [S]
  rw [hS_coe, Set.ncard_coe_finset]
  let B_in := Metric.ball x (((n : ℝ) - 1) * q)
  let B_out := Metric.ball x (((n : ℝ) + 2) * q)
  have hdisj_balls : (S : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun y ↦ Metric.ball y q) := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
    rw [Metric.mem_ball, dist_comm] at hz₁ hz₂
    exact hne ((Metric.subsingleton_inter_ball_separationRadius (X : Set _) z)
      ⟨(Finset.mem_filter.mp hy₁).1, Metric.mem_ball.mpr hz₁⟩
      ⟨(Finset.mem_filter.mp hy₂).1, Metric.mem_ball.mpr hz₂⟩)
  have hdisj_in : Disjoint (⋃ y ∈ S, Metric.ball y q) B_in := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂; simp only [Set.mem_iUnion, exists_prop] at hz₁
    obtain ⟨y, hyS, hzy⟩ := hz₁
    have hy_lo := (mem_annulusShell_iff.mp (Finset.mem_filter.mp hyS).2).1
    rw [Metric.mem_ball, dist_eq_norm] at hzy hz₂
    have htri : ‖y - x‖ ≤ ‖z - y‖ + ‖z - x‖ := by
      calc ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
        _ = ‖z - y‖ + ‖z - x‖ := by rw [norm_sub_rev]
    linarith
  have hsub_out : (⋃ y ∈ S, Metric.ball y q) ∪ B_in ⊆ B_out := by
    rintro z (hz | hz)
    · simp only [Set.mem_iUnion, exists_prop] at hz; obtain ⟨y, hyS, hzy⟩ := hz
      have hy_hi := (mem_annulusShell_iff.mp (Finset.mem_filter.mp hyS).2).2
      rw [Metric.mem_ball, dist_eq_norm] at hzy ⊢
      have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
        calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
          _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
      linarith
    · rw [Metric.mem_ball] at hz ⊢; exact hz.trans (by linarith)
  have hvol_le : (∑ y ∈ S, volume (Metric.ball y q)) + volume B_in ≤ volume B_out := by
    rw [← measure_biUnion_finset hdisj_balls (fun _ _ ↦ measurableSet_ball),
      ← measure_union hdisj_in measurableSet_ball]; exact measure_mono hsub_out
  let Vd : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hVd_pos : 0 < Vd := by
    have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hn_sub_nonneg : 0 ≤ ((n : ℝ) - 1) * q :=
    mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hn)) hq.le
  simp_rw [B_in, B_out, EuclideanSpace.volume_ball (Fin d), Fintype.card_fin] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_pow hq.le,
    ← ENNReal.ofReal_pow hn_sub_nonneg,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ ((n : ℝ) + 2) * q),
    ← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    at hvol_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  rw [mul_pow, mul_pow] at hreal
  have hcancel : (S.card : ℝ) + ((n : ℝ) - 1) ^ d ≤ ((n : ℝ) + 2) ^ d :=
    le_of_mul_le_mul_right (by linarith :
      ((S.card : ℝ) + ((n : ℝ) - 1) ^ d) * (q ^ d * Vd) ≤ ((n : ℝ) + 2) ^ d * (q ^ d * Vd))
      (mul_pos (pow_pos hq d) hVd_pos)
  linarith

/-- Uniform annulus-packing bound for all `n : ℕ`: for `d ≥ 1` and `0 < q_X`, the number of nodes
of `X` in `annulusShell x q_X n` is at most $3^d (n + 1)^{d - 1}$. -/
theorem ncard_inter_annulusShell_le {d : ℕ} [NeZero d] (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hq : 0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (((X : Set (EuclideanSpace ℝ (Fin d))) ∩
        annulusShell x (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) n).ncard :
          ℝ) ≤ (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ (d - 1) := by
  classical
  have hd : 1 ≤ d := NeZero.one_le
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let S := X.filter fun y ↦ y ∈ annulusShell x q 0
    have hS_coe : (X : Set (EuclideanSpace ℝ (Fin d))) ∩ annulusShell x q 0 = (S : Set _) := by
      ext y; simp [S]
    rw [hS_coe, Set.ncard_coe_finset]
    have hsub : S ⊆ X.filter (fun y ↦ y ∈ Metric.ball x (2 * q)) := fun y hy ↦ by
      obtain ⟨hyX, hy_sh⟩ := Finset.mem_filter.mp hy
      have hy_hi := (mem_annulusShell_iff.mp hy_sh).2; norm_num at hy_hi
      exact Finset.mem_filter.mpr ⟨hyX, Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)⟩
    have hcard_le : (S.card : ℝ) ≤ ((X.filter fun y ↦ y ∈ Metric.ball x (2 * q)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc (S.card : ℝ)
        ≤ (1 + (2 * q) / q) ^ d :=
          hcard_le.trans (Metric.finset_card_filter_ball_le X hq x (by positivity : 0 ≤ 2 * q))
      _ = (3 : ℝ) ^ d := by rw [mul_div_cancel_right₀ 2 hq.ne']; norm_num
      _ = (3 : ℝ) ^ d * (((0 : ℕ) : ℝ) + 1) ^ (d - 1) := by simp
  · calc (((X : Set (EuclideanSpace ℝ (Fin d))) ∩ annulusShell x q n).ncard : ℝ)
        ≤ ((n : ℝ) + 2) ^ d - ((n : ℝ) - 1) ^ d := ncard_inter_annulusShell_succ_le hd X hq x hn
      _ ≤ (3 : ℝ) ^ d * (n : ℝ) ^ (d - 1) := add_two_pow_sub_sub_one_pow_le hd hn
      _ ≤ (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) (d - 1)) (by positivity)

/-- Pointwise fast-decay weighted moment bound: for any finite node set `X` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with at least two distinct nodes and any nodal weights `v`
satisfying `|v x_j| ≤ C * φ(‖x - x_j‖ / q_X)`, the `ℓ`-th moment sum is bounded by
`fastDecayStabilityConst d ℓ C φ * q_X ^ ℓ`. -/
theorem sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst {d : ℕ} [NeZero d]
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_nt : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial)
    {φ : ℝ → ℝ} (hφ : IsFastDecayProfile φ) {C : ℝ} (hC : 0 < C)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hv : ∀ x_j ∈ X,
      |v x_j| ≤ C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))))
    (ℓ : ℕ) :
    ∑ x_j ∈ X, ‖x - x_j‖ ^ ℓ * |v x_j| ≤
      fastDecayStabilityConst d ℓ C φ *
        (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ ℓ := by
  classical
  have hd : 1 ≤ d := NeZero.one_le
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  have hq : 0 < q := Metric.separationRadius_pos X.finite_toSet hX_nt
  obtain ⟨hpos, hanti, -⟩ := isFastDecayProfile_iff.mp hφ
  let idx : EuclideanSpace ℝ (Fin d) → ℕ := fun y ↦ Nat.floor (‖x - y‖ / q)
  let M : ℕ := X.sup idx + 1
  have hmaps : ∀ y ∈ X, idx y ∈ Finset.range M := fun y hy ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hy))
  have hmem_shell : ∀ y, y ∈ annulusShell x q (idx y) := fun y ↦ by
    rw [mem_annulusShell_iff, norm_sub_rev]
    exact ⟨(le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg (norm_nonneg _) hq.le)),
      ((div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)).le⟩
  have hfiber_le : ∀ n : ℕ,
      ∑ x_j ∈ X.filter (fun y ↦ idx y = n), ‖x - x_j‖ ^ ℓ * |v x_j| ≤
        (3 : ℝ) ^ d * C * q ^ ℓ * (((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ)) := fun n ↦ by
    let F := X.filter (fun y ↦ idx y = n)
    have hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (X : Set (EuclideanSpace ℝ (Fin d))) ∩ annulusShell x q n := fun y hy ↦ by
      obtain ⟨hyX, hyn⟩ := Finset.mem_filter.mp hy; exact ⟨hyX, hyn ▸ hmem_shell y⟩
    have hF_card : (F.card : ℝ) ≤ (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ (d - 1) := by
      have hncard : F.card ≤ ((X : Set _) ∩ annulusShell x q n).ncard := by
        rw [← Set.ncard_coe_finset F]
        exact Set.ncard_le_ncard hF_sub (X.finite_toSet.inter_of_left _)
      exact (Nat.cast_le.mpr hncard).trans (ncard_inter_annulusShell_le X hq x n)
    have hterm_le : ∀ x_j ∈ F,
        ‖x - x_j‖ ^ ℓ * |v x_j| ≤ (((n : ℝ) + 1) * q) ^ ℓ * (C * φ (n : ℝ)) := fun x_j hxjF ↦ by
      obtain ⟨hxjX, hxjn⟩ := Finset.mem_filter.mp hxjF
      have hsh : x_j ∈ annulusShell x q n := hxjn ▸ hmem_shell x_j
      rw [mem_annulusShell_iff, norm_sub_rev] at hsh
      have hφ_le : φ (‖x - x_j‖ / q) ≤ φ (n : ℝ) :=
        hanti (Nat.cast_nonneg n) (Set.mem_Ici.mpr (div_nonneg (norm_nonneg _) hq.le))
          ((le_div_iff₀ hq).mpr hsh.1)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsh.2 ℓ)
        ((hv x_j hxjX).trans (mul_le_mul_of_nonneg_left hφ_le hC.le))
        (abs_nonneg _) (pow_nonneg (by positivity) ℓ)
    have hexp : (d - 1) + ℓ = d + ℓ - 1 := by omega
    calc ∑ x_j ∈ F, ‖x - x_j‖ ^ ℓ * |v x_j|
        ≤ ∑ _x_j ∈ F, (((n : ℝ) + 1) * q) ^ ℓ * (C * φ (n : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * ((((n : ℝ) + 1) * q) ^ ℓ * (C * φ (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 : ℝ) ^ d * ((n : ℝ) + 1) ^ (d - 1)) *
            ((((n : ℝ) + 1) * q) ^ ℓ * (C * φ (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hF_card
            (mul_nonneg (pow_nonneg (by positivity) ℓ)
              (mul_nonneg hC.le (hpos n (Nat.cast_nonneg n)).le))
      _ = (3 : ℝ) ^ d * C * q ^ ℓ *
            ((((n : ℝ) + 1) ^ (d - 1) * ((n : ℝ) + 1) ^ ℓ) * φ (n : ℝ)) := by rw [mul_pow]; ring
      _ = (3 : ℝ) ^ d * C * q ^ ℓ * (((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ)) := by
          rw [← pow_add, hexp]
  have hsum_series := summable_pow_mul_of_isFastDecayProfile hφ (d + ℓ - 1)
  calc ∑ x_j ∈ X, ‖x - x_j‖ ^ ℓ * |v x_j|
      = ∑ n ∈ Finset.range M, ∑ x_j ∈ X.filter (fun y ↦ idx y = n), ‖x - x_j‖ ^ ℓ * |v x_j| :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n ∈ Finset.range M,
          (3 : ℝ) ^ d * C * q ^ ℓ * (((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ)) :=
        Finset.sum_le_sum fun n _ ↦ hfiber_le n
    _ = (3 : ℝ) ^ d * C * q ^ ℓ *
          ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (3 : ℝ) ^ d * C * q ^ ℓ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (d + ℓ - 1) * φ (n : ℝ) :=
        mul_le_mul_of_nonneg_left
          (hsum_series.sum_le_tsum (Finset.range M) fun k _ ↦
            mul_nonneg (pow_nonneg (by positivity) _) (hpos k (Nat.cast_nonneg k)).le)
          (by positivity)
    _ = fastDecayStabilityConst d ℓ C φ * q ^ ℓ := by rw [fastDecayStabilityConst_def]; ring

/-- Scheme-level stability of fast-decaying polynomial reproduction: any scheme `u` satisfying
`HasFastDecayingPolyReproduction d m Ω φ u` satisfies the `ℓ`-th moment bound
`∑ x_j ∈ X, ‖x - x_j‖ ^ ℓ * |u X x_j x| ≤ fastDecayStabilityConst d ℓ C φ * q_X ^ ℓ` uniformly
for all `ℓ : ℕ`, nontrivial finite `X ⊆ Ω` with `h_{X,Ω} ≤ h₀`, and `x ∈ Ω`. -/
theorem sum_norm_sub_pow_mul_abs_le_of_hasFastDecayingPolyReproduction {d m : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ℝ → ℝ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasFastDecayingPolyReproduction d m Ω φ u) :
    ∃ C > 0, ∃ h₀ > 0, ∀ (ℓ : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))),
      (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial →
      (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
      Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
      ∀ x ∈ Ω, ∑ x_j ∈ X, ‖x - x_j‖ ^ ℓ * |u X x_j x| ≤
        fastDecayStabilityConst d ℓ C φ *
          (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ ℓ := by
  obtain ⟨hφ, C, hC_pos, h₀, hh₀_pos, hscheme⟩ := hasFastDecayingPolyReproduction_iff.mp hu
  refine ⟨C, hC_pos, h₀, hh₀_pos, fun ℓ X hX_nt hX_sub hh_le x hx ↦ ?_⟩
  exact sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst hX_nt hφ hC_pos
    (fun x_j ↦ u X x_j x) x
    ((hscheme X (Finset.coe_nonempty.mp hX_nt.nonempty) hX_sub hh_le).2 x hx) ℓ

/-- Uniform Lebesgue function bound for fast-decaying nodal weights (`ℓ = 0` specialization):
$\sum_{x_j \in X} |v(x_j)| \le 3^d C \sum_{n=0}^\infty (n + 1)^{d - 1} \varphi(n)$. -/
theorem sum_abs_le_lebesgueConst_of_fastDecay {d : ℕ} [NeZero d]
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_nt : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial)
    {φ : ℝ → ℝ} (hφ : IsFastDecayProfile φ) {C : ℝ} (hC : 0 < C)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hv : ∀ x_j ∈ X,
      |v x_j| ≤ C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ x_j ∈ X, |v x_j| ≤
      (3 : ℝ) ^ d * C * ∑' n : ℕ, ((n : ℝ) + 1) ^ (d - 1) * φ (n : ℝ) := by
  simpa [fastDecayStabilityConst_def] using
    sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst hX_nt hφ hC v x hv 0

/-! ### 3. Convergence of Fast-Decaying Polynomial Reproduction -/

/-- The closed convex hull $\Omega^* = \overline{\mathrm{conv}(\Omega)}$ of a subset `Ω`. -/
def closedConvexHull {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) : Set E :=
  closure (convexHull ℝ Ω)

/-- Definitional unfolding of `RadialBasis.closedConvexHull`. -/
theorem closedConvexHull_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) : closedConvexHull Ω = closure (convexHull ℝ Ω) := rfl

/-- Every set `Ω` is contained in its closed convex hull `closedConvexHull Ω`. -/
theorem subset_closedConvexHull {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) : Ω ⊆ closedConvexHull Ω :=
  (subset_convexHull ℝ Ω).trans subset_closure

/-- `closedConvexHull Ω` is convex in any topological real vector space with continuous group and
scalar operations. -/
theorem convex_closedConvexHull {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] (Ω : Set E) :
    Convex ℝ (closedConvexHull Ω) :=
  (convex_convexHull ℝ Ω).closure

/-- `closedConvexHull Ω` is closed. -/
theorem isClosed_closedConvexHull {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) : IsClosed (closedConvexHull Ω) :=
  isClosed_closure

/-- For any bounded subset `Ω` of `EuclideanSpace ℝ (Fin d)`, `closedConvexHull Ω` is compact. -/
theorem isCompact_closedConvexHull {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) : IsCompact (closedConvexHull Ω) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hsub : closedConvexHull Ω ⊆ Metric.closedBall 0 R :=
    closure_minimal (convexHull_min hR (convex_closedBall 0 R)) Metric.isClosed_closedBall
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_closedConvexHull Ω)
    (Metric.isBounded_closedBall.subset hsub)

/-- If `Ω ⊆ EuclideanSpace ℝ (Fin d)` is nonempty and satisfies an interior cone condition, then
`closedConvexHull Ω` has nonempty interior. -/
theorem nonempty_interior_closedConvexHull {d : ℕ} {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition r ϑ Ω)
    (hne : Ω.Nonempty) : (interior (closedConvexHull Ω)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hr, hϑ, hcones⟩ := Metric.hasInteriorConeCondition_iff.mp hΩ
  obtain ⟨ξ, hξ, hcone⟩ := hcones x₀ hx₀
  exact (Metric.nonempty_interior_euclideanCone x₀ hr hϑ hξ).mono
    (interior_mono (hcone.trans (subset_closedConvexHull Ω)))

/-- Order-`k` uniform multi-index derivative seminorm
$|f|_{C^k(\Psi)} = \sup_{|\alpha| = k} \sup_{y \in \Psi} |D_\Psi^\alpha f(y)|$. -/
noncomputable def cDerivSeminorm {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range fun α : MultiIndex d k ↦ Shepard.supNormOn Ψ (multiDerivWithin Ψ α f))

/-- Definitional unfolding of `RadialBasis.cDerivSeminorm`. -/
theorem cDerivSeminorm_def {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cDerivSeminorm k Ψ f =
      sSup (Set.range fun α : MultiIndex d k ↦ Shepard.supNormOn Ψ (multiDerivWithin Ψ α f)) :=
  rfl

/-- `cDerivSeminorm k Ψ f` is nonnegative. -/
theorem cDerivSeminorm_nonneg {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ cDerivSeminorm k Ψ f := by
  rw [cDerivSeminorm_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨α, rfl⟩
  exact Shepard.supNormOn_nonneg Ψ (multiDerivWithin Ψ α f)

/-- Full $C^k(\Psi)$ norm $\|f\|_{C^k(\Psi)} = \sum_{j=0}^k |f|_{C^j(\Psi)}$. -/
noncomputable def cNorm {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), cDerivSeminorm j Ψ f

/-- Definitional unfolding of `RadialBasis.cNorm`. -/
theorem cNorm_def {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cNorm k Ψ f = ∑ j ∈ Finset.range (k + 1), cDerivSeminorm j Ψ f := rfl

/-- `cNorm k Ψ f` is nonnegative. -/
theorem cNorm_nonneg {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ cNorm k Ψ f :=
  Finset.sum_nonneg fun j _ ↦ cDerivSeminorm_nonneg j Ψ f

/-- Top-order seminorm domination $|f|_{C^k(\Psi)} \le \|f\|_{C^k(\Psi)}$. -/
theorem cDerivSeminorm_le_cNorm {d : ℕ} (k : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : cDerivSeminorm k Ψ f ≤ cNorm k Ψ f :=
  Finset.single_le_sum (fun j _ ↦ cDerivSeminorm_nonneg j Ψ f)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- On a compact convex domain `Ψ` with nonempty interior, every order-`k` partial derivative of
`f ∈ C^k(Ψ)` is bounded in absolute value on `Ψ` by `cDerivSeminorm k Ψ f`. -/
theorem abs_multiDerivWithin_le_cDerivSeminorm {d k : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (k : ℕ) f Ψ) (α : MultiIndex d k)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) :
    |multiDerivWithin Ψ α f y| ≤ cDerivSeminorm k Ψ f := by
  have hd : ContinuousOn (fun z ↦ multiDerivWithin Ψ α f z) Ψ := by
    simpa only [multiDerivWithin_def] using
      (hf.continuousOn_iteratedFDerivWithin le_rfl (uniqueDiffOn_convex hconv hint)).eval_const
        (fun r ↦ EuclideanSpace.single (multiIndexWord α r) 1)
  have hbdd : BddAbove ((fun z ↦ |multiDerivWithin Ψ α f z|) '' Ψ) :=
    (hcomp.image_of_continuousOn (continuous_abs.comp_continuousOn hd)).bddAbove
  rw [cDerivSeminorm_def]
  exact (Shepard.abs_le_supNormOn hbdd hy).trans
    (le_csSup (Set.finite_range _).bddAbove ⟨α, rfl⟩)

/-- Explicit convergence constant
$K_{\mathrm{conv}}(d, m, C, \varphi) = \frac{(\sqrt{d})^{m+1}}{(m + 1)!}
K(m + 1, C, \varphi, d)$. -/
noncomputable def fastDecayConvergenceConst (d m : ℕ) (C : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ((Real.sqrt d) ^ (m + 1) / ((m + 1).factorial : ℝ)) * fastDecayStabilityConst d (m + 1) C φ

/-- Definitional unfolding of `RadialBasis.fastDecayConvergenceConst`. -/
theorem fastDecayConvergenceConst_def (d m : ℕ) (C : ℝ) (φ : ℝ → ℝ) :
    fastDecayConvergenceConst d m C φ =
      ((Real.sqrt d) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        fastDecayStabilityConst d (m + 1) C φ := rfl

/-- Strict positivity of `fastDecayConvergenceConst d m C φ` for `d ≥ 1`, `0 < C`, and
`IsFastDecayProfile φ`. -/
theorem fastDecayConvergenceConst_pos (d m : ℕ) [NeZero d] {C : ℝ} (hC : 0 < C) {φ : ℝ → ℝ}
    (hφ : IsFastDecayProfile φ) : 0 < fastDecayConvergenceConst d m C φ := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  rw [fastDecayConvergenceConst_def]
  exact mul_pos (div_pos (pow_pos hsqrt_pos (m + 1)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (fastDecayStabilityConst_pos d (m + 1) hC hφ)

/-- Pointwise $O(h_{X,\Omega}^{m+1})$ convergence estimate for fast-decaying polynomial
reproduction on quasi-uniform node sets via `cDerivSeminorm (m + 1) (closedConvexHull Ω) f`. -/
theorem abs_sub_quasiInterpolant_le_cDerivSeminorm {d m : ℕ} [NeZero d] {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) {φ : ℝ → ℝ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasFastDecayingPolyReproduction d m Ω φ u) :
    ∃ K > 0, ∃ h₀ > 0,
      ∀ {c_qu : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))},
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiffOn ℝ (m + 1 : ℕ) f (closedConvexHull Ω) → ∀ x ∈ Ω,
            |f x - quasiInterpolant u f X x| ≤
              K * (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) *
                cDerivSeminorm (m + 1) (closedConvexHull Ω) f := by
  obtain ⟨hφ, C, hC_pos, h₀, hh₀_pos, hscheme⟩ := hasFastDecayingPolyReproduction_iff.mp hu
  refine ⟨fastDecayConvergenceConst d m C φ, fastDecayConvergenceConst_pos d m hC_pos hφ,
    h₀, hh₀_pos, ?_⟩
  intro c_qu X hX hX_sub hqu hh_le f hf x hx
  set Ψ := closedConvexHull Ω
  have hΩ_ne : Ω.Nonempty := (Finset.coe_nonempty.mpr hX).mono hX_sub
  have hΨ_comp : IsCompact Ψ := isCompact_closedConvexHull hbdd
  have hΨ_conv : Convex ℝ Ψ := convex_closedConvexHull Ω
  have hΨ_int : (interior Ψ).Nonempty := nonempty_interior_closedConvexHull hΩ_cone hΩ_ne
  obtain ⟨hrepro, hdecay⟩ := hscheme X hX hX_sub hh_le
  obtain ⟨hX_nt, -⟩ :=
    nontrivial_and_separationRadius_pos_of_isQuasiUniform hΩ_cone hbdd hX hX_sub hqu
  have hq_le_h := (isQuasiUniform_iff.mp hqu).2.1
  let p := taylorPolyWithin m Ψ x f
  have hp_mem : p ∈ euclideanPolySubspace d m :=
    taylorPolyWithin_mem_euclideanPolySubspace m Ψ x f
  have hp_self : p x = f x := taylorPolyWithin_self m Ψ x f
  have hdiff_eq : f x - quasiInterpolant u f X x =
      ∑ x_j ∈ X, (p x_j - f x_j) * u X x_j x := by
    rw [← hp_self, ← hrepro p hp_mem x hx, quasiInterpolant_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x_j _ ↦ (sub_mul _ _ _).symm
  set M := cDerivSeminorm (m + 1) Ψ f
  have hM_nonneg : 0 ≤ M := cDerivSeminorm_nonneg (m + 1) Ψ f
  set coef : ℝ := (Real.sqrt d) ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hcoef_nonneg : 0 ≤ coef := by positivity
  have htay_node : ∀ x_j ∈ X, |p x_j - f x_j| ≤ coef * ‖x - x_j‖ ^ (m + 1) * M := fun x_j hx_j ↦ by
    have hxΨ : x ∈ Ψ := subset_closedConvexHull Ω hx
    have hxjΨ : x_j ∈ Ψ := subset_closedConvexHull Ω (hX_sub hx_j)
    have hseg : ∀ β : MultiIndex d (m + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |multiDerivWithin Ψ β f (x + t • (x_j - x))| ≤ M := fun β t ht ↦ by
      have hcomb : (1 - t) • x + t • x_j = x + t • (x_j - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      exact abs_multiDerivWithin_le_cDerivSeminorm hΨ_comp hΨ_conv hΨ_int hf β
        (hcomb ▸ hΨ_conv hxΨ hxjΨ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
    have hrem := abs_sub_taylorPolyWithin_le (Nat.succ_pos m) hΨ_conv hΨ_int hf hxΨ hxjΨ
      hM_nonneg hseg
    rwa [abs_sub_comm, norm_sub_rev] at hrem
  have hstab := sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst hX_nt hφ hC_pos
    (fun x_j ↦ u X x_j x) x (hdecay x hx) (m + 1)
  have hq_pow :
      (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ (m + 1) ≤
        (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) :=
    pow_le_pow_left₀ (Metric.separationRadius_nonneg _) hq_le_h (m + 1)
  calc |f x - quasiInterpolant u f X x|
      = |∑ x_j ∈ X, (p x_j - f x_j) * u X x_j x| := by rw [hdiff_eq]
    _ ≤ ∑ x_j ∈ X, |(p x_j - f x_j) * u X x_j x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x_j ∈ X, |p x_j - f x_j| * |u X x_j x| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ x_j ∈ X, (coef * ‖x - x_j‖ ^ (m + 1) * M) * |u X x_j x| :=
        Finset.sum_le_sum fun x_j hx_j ↦
          mul_le_mul_of_nonneg_right (htay_node x_j hx_j) (abs_nonneg _)
    _ = coef * M * ∑ x_j ∈ X, ‖x - x_j‖ ^ (m + 1) * |u X x_j x| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ coef * M * (fastDecayStabilityConst d (m + 1) C φ *
          (Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hstab (mul_nonneg hcoef_nonneg hM_nonneg)
    _ ≤ coef * M * (fastDecayStabilityConst d (m + 1) C φ *
          (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hq_pow (fastDecayStabilityConst_pos d (m + 1) hC_pos hφ).le)
          (mul_nonneg hcoef_nonneg hM_nonneg)
    _ = fastDecayConvergenceConst d m C φ *
          (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) * M := by
        rw [fastDecayConvergenceConst_def]; ring

/-- Uniform $L^\infty(\Omega)$ convergence bound in terms of the top-order derivative seminorm
$|f|_{C^{m+1}(\Omega^*)}$ for fast-decaying polynomial reproduction on quasi-uniform node sets. -/
theorem supNormOn_sub_quasiInterpolant_le_cDerivSeminorm {d m : ℕ} [NeZero d] {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) {φ : ℝ → ℝ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasFastDecayingPolyReproduction d m Ω φ u) :
    ∃ K > 0, ∃ h₀ > 0,
      ∀ {c_qu : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))},
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiffOn ℝ (m + 1 : ℕ) f (closedConvexHull Ω) →
          Shepard.supNormOn Ω (fun x ↦ f x - quasiInterpolant u f X x) ≤
            K * (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) *
              cDerivSeminorm (m + 1) (closedConvexHull Ω) f := by
  obtain ⟨K, hK_pos, h₀, hh₀_pos, hpt⟩ :=
    abs_sub_quasiInterpolant_le_cDerivSeminorm hbdd hΩ_cone hu
  refine ⟨K, hK_pos, h₀, hh₀_pos, ?_⟩
  intro c_qu X hX hX_sub hqu hh_le f hf
  rw [Shepard.supNormOn_def]
  refine csSup_le (((Finset.coe_nonempty.mpr hX).mono hX_sub).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hpt hX hX_sub hqu hh_le hf x hx

/-- **Convergence of fast-decaying polynomial reproduction**: on a bounded interior-cone domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), any scheme `u` providing fast-decaying polynomial
reproduction of degree `m` with respect to `φ` converges at rate $O(h_{X,\Omega}^{m+1})$ in
`Shepard.supNormOn Ω` on quasi-uniform node sets for every $f \in C^{m+1}(\Omega^*)$. -/
theorem supNormOn_sub_quasiInterpolant_le_cNorm {d m : ℕ} [NeZero d] {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) {φ : ℝ → ℝ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasFastDecayingPolyReproduction d m Ω φ u) :
    ∃ K > 0, ∃ h₀ > 0,
      ∀ {c_qu : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))},
        X.Nonempty → (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiffOn ℝ (m + 1 : ℕ) f (closedConvexHull Ω) →
          Shepard.supNormOn Ω (fun x ↦ f x - quasiInterpolant u f X x) ≤
            K * (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) *
              cNorm (m + 1) (closedConvexHull Ω) f := by
  obtain ⟨K, hK_pos, h₀, hh₀_pos, hsemi⟩ :=
    supNormOn_sub_quasiInterpolant_le_cDerivSeminorm hbdd hΩ_cone hu
  refine ⟨K, hK_pos, h₀, hh₀_pos, ?_⟩
  intro c_qu X hX hX_sub hqu hh_le f hf
  have hh_nonneg :
      0 ≤ K * (Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω) ^ (m + 1) :=
    mul_nonneg hK_pos.le (pow_nonneg (Metric.fillDistance_nonneg _ _) _)
  exact (hsemi hX hX_sub hqu hh_le hf).trans
    (mul_le_mul_of_nonneg_left
      (cDerivSeminorm_le_cNorm (m + 1) (closedConvexHull Ω) f) hh_nonneg)

end Papers.arxiv_2411_14933
