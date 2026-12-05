module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2407_06467.Reproduction

/-!
# Asymptotic $O(h^{-2})$ Weight Scaling for CLS-GSP (Repaired Lemma 3.2)

This module proves the exact $h$-scaling identities under $x_i^{(h)} = h x_i$,
$\hat{x}_m^{(h)} = h \hat{x}_m$, and $c_h = c_0 / h^2$, together with the repaired asymptotic
$O(h^{-2})$ bound for the `CLS-GSP` Laplacian weights in both componentwise and arbitrary
seminorm / vector-norm forms (Ying, Chu, and Leung, `arXiv:2407.06467`, Section 3.2, repaired
Lemma 3.2 ).

## Main declarations

* `radialSqKernel_scaled`, `clsGspBasis_scaled`, `clsPsiMatrix_scaled`, `euclideanMonomial_smul`,
  `clsPolyMatrix_scaled`, `laplacian_clsGspBasis_zero_scaled`: exact $h$-scaling identities under
  $x_i^{(h)} = h x_i$, $\hat{x}_m^{(h)} = h \hat{x}_m$, and $c_h = c_0 / h^2$.
* `scaledGramMatrix`, `isUnit_scaledGramMatrix_zero`, `injective_mulVec_scaledSaddle`,
  `clsLaplacianWeights_scaled_eq`: exact diagonal preconditioning of the scaled saddle-point
  normal system.
* `clsLaplacianWeightsA_scaled_bound`, `clsLaplacianWeights_scaled_isBigO`,
  `clsLaplacianWeights_scaled_seminorm_isBigO` (repaired Lemma 3.2): under full column rank of
  `[Ψ  P]`, the full weight vector satisfies $\|\mathbf{w}(h)\| = O(h^{-2})$ as $h \to 0^+$
  for every seminorm / vector norm.

## Source correspondence

`yinchuleu24_NoFormat.tex`:
*  (repaired): `clsLaplacianWeightsA_scaled_bound`,
  `clsLaplacianWeights_scaled_isBigO`, `clsLaplacianWeights_scaled_seminorm_isBigO`.

## Formalization Notes

Lemma 3.2 (, lines 653–664) in `arXiv:2407.06467` omits the requirement that
`[Ψ  P]` has full column rank $d + l$, and its proof (lines 697–720) claims `‖M(h)†‖ = O(1)`.
See `Papers/arxiv_2407_06467/Errata.lean` and `README.md#formalization-notes` for explicit
counterexamples to both the unconditioned bound and the intermediate pseudoinverse claim.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2407_06467

/-! ### 1. Exact Scaling Laws Under $x_i^{(h)} = h x_i$ and $c_h = c_0 / h^2$ -/

section ScalingIdentities

/-- Exact scaling invariance of `radialSqKernel` under simultaneous spatial scaling `h • ·` and
shape-parameter scaling `c₀ / h ^ 2`. -/
theorem radialSqKernel_scaled {D : ℕ} (f : ℝ → ℝ) (c₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (z xHat : EuclideanSpace ℝ (Fin D)) :
    radialSqKernel f (c₀ / h ^ 2) (h • z) (h • xHat) = radialSqKernel f c₀ z xHat := by
  simp only [radialSqKernel_def, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp [hh]

/-- Exact scaling invariance of the modified `CLS-GSP` basis `clsGspBasis` under simultaneous
spatial scaling `h • ·` and shape-parameter scaling `c₀ / h ^ 2`. -/
theorem clsGspBasis_scaled {D : ℕ} (f : ℝ → ℝ) (c₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (xHat z : EuclideanSpace ℝ (Fin D)) :
    clsGspBasis f (c₀ / h ^ 2) (h • xHat) (h • z) = clsGspBasis f c₀ xHat z := by
  simp only [clsGspBasis_def]
  rw [radialSqKernel_scaled f c₀ hh z xHat, ← radialSqKernel_scaled f c₀ hh 0 xHat, smul_zero]

/-- Exact scaling invariance of `clsPsiMatrix` under $x_i^{(h)} = h x_i$,
$\hat{x}_m^{(h)} = h \hat{x}_m$, and $c_h = c_0 / h^2$. -/
theorem clsPsiMatrix_scaled {D : ℕ} (f : ℝ → ℝ) (c₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    {ι κ : Type*} (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) :
    clsPsiMatrix f (c₀ / h ^ 2) (fun i ↦ h • x i) (fun m ↦ h • xHat m) =
      clsPsiMatrix f c₀ x xHat := by
  ext i m
  simp only [clsPsiMatrix_apply]
  exact clsGspBasis_scaled f c₀ hh (xHat m) (x i)

/-- Homogeneous scaling of multivariate monomial evaluations:
$P_\alpha(h z) = h^{|\alpha|} P_\alpha(z)$. -/
theorem euclideanMonomial_smul {D : ℕ} (α : Fin D → ℕ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    RadialBasis.euclideanMonomial D α (h • z) =
      h ^ (∑ j : Fin D, α j) * RadialBasis.euclideanMonomial D α z := by
  simp only [RadialBasis.euclideanMonomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Entrywise scaling of `clsPolyMatrix` under spatial dilation `h • x`. -/
theorem clsPolyMatrix_scaled {D k : ℕ} (h : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin D)) (i : ι) (α : NonconstMonomial D k) :
    clsPolyMatrix D k (fun j ↦ h • x j) i α =
      h ^ (∑ j : Fin D, α.1.1 j) * clsPolyMatrix D k x i α := by
  simp only [clsPolyMatrix_apply, euclideanMonomial_smul]

/-- Exact $h^{-2}$ scaling of the origin Laplacian of `clsGspBasis` under
$\hat{x}^{(h)} = h \hat{x}$ and $c_h = c_0 / h^2$. -/
theorem laplacian_clsGspBasis_zero_scaled {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {h : ℝ} (hh : h ≠ 0)
    (xHat : EuclideanSpace ℝ (Fin D)) :
    Δ (clsGspBasis f (c₀ / h ^ 2) (h • xHat)) 0 =
      (h⁻¹) ^ 2 * Δ (clsGspBasis f c₀ xHat) 0 := by
  have hc_nonneg : 0 ≤ c₀ / h ^ 2 := div_nonneg hc₀ (sq_nonneg h)
  rw [laplacian_clsGspBasis_zero hf hc_nonneg (h • xHat),
    laplacian_clsGspBasis_zero hf hc₀ xHat]
  have harg : (c₀ / h ^ 2) * ‖h • xHat‖ ^ 2 = c₀ * ‖xHat‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hh]
  have hnorm : ‖h • xHat‖ ^ 2 = h ^ 2 * ‖xHat‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [harg, hnorm]
  field_simp [hh]

end ScalingIdentities

/-! ### 2. Repaired Lemma 3.2: $O(h^{-2})$ Bound on Scaled CLS-GSP Weights -/

section ScaledWeightBound

/-- Preconditioned $(d + l) \times (d + l)$ Gram matrix
$G(h) = D(h) (M(h)^T M(h)) D(h)$ with polynomial entries in $h$ and nonsingular limit
$G(0) = [\boldsymbol{\Psi}\ \mathbf{P}]^T [\boldsymbol{\Psi}\ \mathbf{P}]$. -/
noncomputable def scaledGramMatrix (f : ℝ → ℝ) (c₀ : ℝ) (k D : ℕ) {ι κ : Type*}
    [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D)) (h : ℝ) :
    Matrix (κ ⊕ NonconstMonomial D k) (κ ⊕ NonconstMonomial D k) ℝ :=
  let B := Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)
  let hatGram : Matrix κ κ ℝ := Matrix.of fun m₁ m₂ ↦
    ∑ α : NonconstMonomial D k,
      h ^ (2 * ∑ j : Fin D, α.1.1 j) *
        clsPolyMatrix D k xHat m₁ α * clsPolyMatrix D k xHat m₂ α
  Bᵀ * B + Matrix.fromBlocks hatGram 0 0 0

private lemma continuous_sum_univ {α : Type*} [Fintype α] {F : α → ℝ → ℝ}
    (hF : ∀ a, Continuous (F a)) : Continuous (fun x ↦ ∑ a : α, F a x) := by
  classical
  refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact (hF a).add ih

private lemma continuous_prod_univ {α : Type*} [Fintype α] {F : α → ℝ → ℝ}
    (hF : ∀ a, Continuous (F a)) : Continuous (fun x ↦ ∏ a : α, F a x) := by
  classical
  refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
  simp_rw [Finset.prod_insert ha]
  exact (hF a).mul ih

private lemma continuous_scaledGramMatrix (f : ℝ → ℝ) (c₀ : ℝ) (k D : ℕ) {ι κ : Type*}
    [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (a b : κ ⊕ NonconstMonomial D k) :
    Continuous (fun h ↦ scaledGramMatrix f c₀ k D x xHat h a b) := by
  dsimp [scaledGramMatrix]
  refine Continuous.add continuous_const ?_
  rcases a with m₁ | α₁ <;> rcases b with m₂ | α₂
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    exact continuous_sum_univ fun α ↦ by fun_prop
  · simp [continuous_const]
  · simp [continuous_const]
  · simp [continuous_const]

private lemma nonconstMonomial_deg_pos {D k : ℕ} (α : NonconstMonomial D k) :
    0 < ∑ j : Fin D, α.1.1 j := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp α.2
  change α.1.1 j ≠ 0 at hj
  have hle : α.1.1 j ≤ ∑ r : Fin D, α.1.1 r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- At $h = 0$, the preconditioned Gram matrix `scaledGramMatrix` equals
`Bᵀ * B` where `B = Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)`, hence is
invertible whenever `B` has full column rank. -/
theorem isUnit_scaledGramMatrix_zero {f : ℝ → ℝ} {c₀ : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec) :
    IsUnit (scaledGramMatrix f c₀ k D x xHat 0) := by
  have hG0 : scaledGramMatrix f c₀ k D x xHat 0 =
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x))ᵀ *
        Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x) := by
    ext a b
    dsimp [scaledGramMatrix]
    rcases a with m₁ | α₁ <;> rcases b with m₂ | α₂
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      have h0 : (∑ α : NonconstMonomial D k,
          (0 : ℝ) ^ (2 * ∑ j : Fin D, α.1.1 j) *
            clsPolyMatrix D k xHat m₁ α * clsPolyMatrix D k xHat m₂ α) = 0 :=
        Finset.sum_eq_zero fun α _ ↦ by
          have hpos : 0 < 2 * ∑ j : Fin D, α.1.1 j := by
            have := nonconstMonomial_deg_pos α; omega
          simp [zero_pow hpos.ne']
      rw [h0, add_zero]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, add_zero]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, add_zero]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, add_zero]
  rw [hG0]
  exact (Matrix.mulVec_injective_iff_isUnit).mp (mulVec_transpose_mul_self_injective hB)

/-- Full column rank of `[Ψ  P]` implies full column rank of the scaled saddle matrix `M(h)`
for every `h ≠ 0`. -/
theorem injective_mulVec_scaledSaddle {f : ℝ → ℝ} {c₀ : ℝ} {k D : ℕ} {ι κ : Type*}
    [Fintype κ] {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    {h : ℝ} (hh : h ≠ 0) :
    Function.Injective
      (clsSaddleMatrix f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m)).mulVec := by
  refine injective_mulVec_clsSaddleMatrix_of_fromCols ?_
  intro v₁ v₂ hv
  let scale : κ ⊕ NonconstMonomial D k → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun α ↦ h ^ ∑ j : Fin D, α.1.1 j)
  have hmul : ∀ v : κ ⊕ NonconstMonomial D k → ℝ,
      Matrix.fromCols
          (clsPsiMatrix f (c₀ / h ^ 2) (fun i ↦ h • x i) (fun m ↦ h • xHat m))
          (clsPolyMatrix D k (fun i ↦ h • x i)) *ᵥ v =
        Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x) *ᵥ
          fun s ↦ scale s * v s := fun v ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, scale]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_mul, clsPsiMatrix_scaled f c₀ hh x xHat]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [clsPolyMatrix_scaled]
      ring
  have hv' := hB ((hmul v₁).symm.trans (hv.trans (hmul v₂)))
  ext s
  have hs := congrFun hv' s
  rcases s with m | α
  · simpa [scale] using hs
  · have hp : h ^ ∑ j : Fin D, α.1.1 j ≠ 0 := pow_ne_zero _ hh
    simpa [scale, hp] using hs

/-- Exact algebraic representation of the scaled `CLS-GSP` weight vector in terms of
`(scaledGramMatrix f c₀ k D x xHat h)⁻¹` for every `h ≠ 0`. -/
theorem clsLaplacianWeights_scaled_eq {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k D : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {x : ι → EuclideanSpace ℝ (Fin D)} {xHat : κ → EuclideanSpace ℝ (Fin D)}
    {h : ℝ} (hh : h ≠ 0)
    (hG : IsUnit (scaledGramMatrix f c₀ k D x xHat h)) :
    let B := Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)
    let rhs₀ : κ ⊕ NonconstMonomial D k → ℝ :=
      Sum.elim (fun m ↦ Δ (clsGspBasis f c₀ (xHat m)) 0)
        (fun α : NonconstMonomial D k ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0)
    let q := (scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀
    clsLaplacianWeights f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) =
      Sum.elim (fun i ↦ (h⁻¹) ^ 2 * (B *ᵥ q) i)
        (fun α ↦ (h⁻¹) ^ 2 * h ^ (∑ j : Fin D, α.1.1 j) *
          ((clsPolyMatrix D k xHat)ᵀ *ᵥ (fun m ↦ q (Sum.inl m))) α) := by
  intro B rhs₀ q
  let xh := fun i ↦ h • x i
  let xHath := fun m ↦ h • xHat m
  let ch := c₀ / h ^ 2
  let Mh := clsSaddleMatrix f ch k xh xHath
  let deg : NonconstMonomial D k → ℕ := fun α ↦ ∑ j : Fin D, α.1.1 j
  let dvec : κ ⊕ NonconstMonomial D k → ℝ := Sum.elim (fun _ ↦ 1) (fun α ↦ h ^ deg α)
  let dinv : κ ⊕ NonconstMonomial D k → ℝ := Sum.elim (fun _ ↦ 1) (fun α ↦ (h⁻¹) ^ deg α)
  have hd_mul : ∀ s, dvec s * dinv s = 1 := fun s ↦ by
    rcases s with m | α
    · simp [dvec, dinv]
    · simp only [dvec, dinv, Sum.elim_inr, ← mul_pow, mul_inv_cancel₀ hh, one_pow]
  let z : κ ⊕ NonconstMonomial D k → ℝ := fun s ↦ (h⁻¹) ^ 2 * (dinv s * q s)
  let rhsh : κ ⊕ NonconstMonomial D k → ℝ :=
    Sum.elim (fun m ↦ Δ (clsGspBasis f ch (xHath m)) 0)
      (fun α : NonconstMonomial D k ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0)
  have hM_mul : Mh *ᵥ z = Sum.elim (fun i ↦ (h⁻¹) ^ 2 * (B *ᵥ q) i)
      (fun α ↦ (h⁻¹) ^ 2 * h ^ deg α *
        ((clsPolyMatrix D k xHat)ᵀ *ᵥ (fun m ↦ q (Sum.inl m))) α) := by
    ext r; rcases r with i | α
    · simp only [Mh, clsSaddleMatrix_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        B, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, z, dinv]
      have h1 : (∑ m, clsPsiMatrix f ch xh xHath i m * ((h⁻¹) ^ 2 * (1 * q (Sum.inl m)))) =
          (h⁻¹) ^ 2 * ∑ m, clsPsiMatrix f c₀ x xHat i m * q (Sum.inl m) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [clsPsiMatrix_scaled f c₀ hh x xHat]; ring
      have h2 : (∑ α, clsPolyMatrix D k xh i α * ((h⁻¹) ^ 2 * ((h⁻¹) ^ deg α * q (Sum.inr α)))) =
          (h⁻¹) ^ 2 * ∑ α, clsPolyMatrix D k x i α * q (Sum.inr α) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hp : h ^ deg α * (h⁻¹) ^ deg α = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hh, one_pow]
        rw [clsPolyMatrix_scaled h x i α]
        calc (h ^ deg α * clsPolyMatrix D k x i α) *
              ((h⁻¹) ^ 2 * ((h⁻¹) ^ deg α * q (Sum.inr α)))
            = (h⁻¹) ^ 2 * ((h ^ deg α * (h⁻¹) ^ deg α) *
                (clsPolyMatrix D k x i α * q (Sum.inr α))) := by ring
          _ = (h⁻¹) ^ 2 * (clsPolyMatrix D k x i α * q (Sum.inr α)) := by rw [hp, one_mul]
      rw [h1, h2, ← mul_add]
    · simp only [Mh, clsSaddleMatrix_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        z, dinv, deg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [clsPolyMatrix_scaled h xHat m α]
      ring
  have hgram : Mhᵀ * Mh = Matrix.diagonal dvec * scaledGramMatrix f c₀ k D x xHat h *
      Matrix.diagonal dvec := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rcases a with m₁ | α₁ <;> rcases b with m₂ | α₂
    · simp only [dvec, Sum.elim_inl, scaledGramMatrix, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, one_mul, mul_one]
      rw [Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Mh, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₁,
          Matrix.fromCols_apply_inl]
        rw [clsPsiMatrix_scaled f c₀ hh x xHat]
      · simp only [Mh, clsSaddleMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [clsPolyMatrix_scaled h xHat m₁ α, clsPolyMatrix_scaled h xHat m₂ α]
        ring
    · simp only [dvec, Sum.elim_inl, Sum.elim_inr, scaledGramMatrix, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        add_zero]
      rw [Fintype.sum_sum_type]
      have h0 : (∑ β : NonconstMonomial D k,
          Mh (Sum.inr β) (Sum.inl m₁) * Mh (Sum.inr β) (Sum.inr α₂)) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ by simp [Mh, clsSaddleMatrix_def]
      rw [h0, add_zero, one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Mh, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
      rw [clsPsiMatrix_scaled f c₀ hh x xHat, clsPolyMatrix_scaled h x i α₂]
      ring
    · simp only [dvec, Sum.elim_inl, Sum.elim_inr, scaledGramMatrix, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        add_zero]
      rw [Fintype.sum_sum_type]
      have h0 : (∑ β : NonconstMonomial D k,
          Mh (Sum.inr β) (Sum.inr α₁) * Mh (Sum.inr β) (Sum.inl m₂)) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ by simp [Mh, clsSaddleMatrix_def]
      rw [h0, add_zero, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Mh, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
      rw [clsPsiMatrix_scaled f c₀ hh x xHat, clsPolyMatrix_scaled h x i α₁]
      ring
    · simp only [dvec, Sum.elim_inr, scaledGramMatrix, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, add_zero]
      rw [Fintype.sum_sum_type]
      have h0 : (∑ β : NonconstMonomial D k,
          Mh (Sum.inr β) (Sum.inr α₁) * Mh (Sum.inr β) (Sum.inr α₂)) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ by simp [Mh, clsSaddleMatrix_def]
      rw [h0, add_zero, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Mh, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inr]
      rw [clsPolyMatrix_scaled h x i α₁, clsPolyMatrix_scaled h x i α₂]
      ring
  have hMTM : Mhᵀ *ᵥ (Mh *ᵥ z) = rhsh := by
    have h0 : Mhᵀ *ᵥ (Mh *ᵥ z) = (Mhᵀ * Mh) *ᵥ z := by simp only [Matrix.mulVec_mulVec]
    rw [h0, hgram]
    have hd1 : Matrix.diagonal dvec *ᵥ z = (h⁻¹) ^ 2 • q := by
      ext s
      simp only [Matrix.mulVec_diagonal, z, Pi.smul_apply, smul_eq_mul]
      calc dvec s * ((h⁻¹) ^ 2 * (dinv s * q s))
          = (h⁻¹) ^ 2 * ((dvec s * dinv s) * q s) := by ring
        _ = (h⁻¹) ^ 2 * q s := by rw [hd_mul s, one_mul]
    have hq_mul : scaledGramMatrix f c₀ k D x xHat h *ᵥ ((h⁻¹) ^ 2 • q) = (h⁻¹) ^ 2 • rhs₀ := by
      rw [Matrix.mulVec_smul, show scaledGramMatrix f c₀ k D x xHat h *ᵥ q = rhs₀ by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec]]
    have hstep1 : (Matrix.diagonal dvec * scaledGramMatrix f c₀ k D x xHat h *
        Matrix.diagonal dvec) *ᵥ z =
        (Matrix.diagonal dvec * scaledGramMatrix f c₀ k D x xHat h) *ᵥ ((h⁻¹) ^ 2 • q) := by
      simpa only [Matrix.mulVec_mulVec] using
        congrArg ((Matrix.diagonal dvec * scaledGramMatrix f c₀ k D x xHat h) *ᵥ ·) hd1
    have hstep2 : (Matrix.diagonal dvec * scaledGramMatrix f c₀ k D x xHat h) *ᵥ
        ((h⁻¹) ^ 2 • q) = Matrix.diagonal dvec *ᵥ ((h⁻¹) ^ 2 • rhs₀) := by
      simpa only [Matrix.mulVec_mulVec] using congrArg (Matrix.diagonal dvec *ᵥ ·) hq_mul
    rw [hstep1, hstep2]
    ext s; rcases s with m | α
    · simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, dvec, Sum.elim_inl, one_mul,
        rhsh, rhs₀]
      exact (laplacian_clsGspBasis_zero_scaled hf hc₀ hh (xHat m)).symm
    · simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, dvec, Sum.elim_inr,
        rhsh, rhs₀]
      rw [laplacian_euclideanMonomial_zero_eq]
      split_ifs with hp
      · obtain ⟨p, hp_eq⟩ := hp
        have hdeg2 : deg α = 2 := by simp [deg, hp_eq]
        rw [hdeg2]
        field_simp [hh]
      · simp
  rw [clsLaplacianWeights_def, clsOperatorWeights_def,
    transpose_pinv_mulVec_of_eq_mulVec Mh z rhsh hMTM, hM_mul]

private lemma exists_entry_bound_inv_scaledGramMatrix {f : ℝ → ℝ} {c₀ : ℝ} {k D : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec) :
    ∃ M_inv > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      IsUnit (scaledGramMatrix f c₀ k D x xHat h) ∧
        ∀ a b : κ ⊕ NonconstMonomial D k,
          |(scaledGramMatrix f c₀ k D x xHat h)⁻¹ a b| ≤ M_inv := by
  let σ := κ ⊕ NonconstMonomial D k
  let G := scaledGramMatrix f c₀ k D x xHat
  have hG0 : IsUnit (G 0) := isUnit_scaledGramMatrix_zero hB
  have hdet0 : (G 0).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hG0).ne_zero
  have hdet_cont : Continuous (fun h ↦ (G h).det) := by
    simp only [Matrix.det_apply]
    exact continuous_sum_univ fun τ ↦
      Continuous.const_smul (continuous_prod_univ fun a ↦
        continuous_scaledGramMatrix f c₀ k D x xHat (τ a) a) _
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hdet_cont.continuousAt |(G 0).det| (abs_pos.mpr hdet0)
  have hinv_cont : ∀ a b : σ, ContinuousAt (fun h ↦ (G h)⁻¹ a b) 0 := fun a b ↦ by
    have heq : (fun h ↦ (G h)⁻¹ a b) = fun h ↦ ((G h).det)⁻¹ * (G h).adjugate a b := by
      ext h
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [heq]
    refine ContinuousAt.mul (hdet_cont.continuousAt.inv₀ hdet0) ?_
    have hadj : Continuous (fun h ↦ (G h).adjugate a b) := by
      have hadj_eq : (fun h ↦ (G h).adjugate a b) =
          fun h ↦ ((G h).updateRow b (Pi.single a 1)).det := by
        ext h; rw [Matrix.adjugate_apply]
      rw [hadj_eq]
      simp only [Matrix.det_apply]
      refine continuous_sum_univ fun τ ↦ Continuous.const_smul (continuous_prod_univ fun r ↦ ?_) _
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact continuous_const
      · exact continuous_scaledGramMatrix f c₀ k D x xHat (τ r) r
    exact hadj.continuousAt
  have hbound_entry : ∀ a b : σ, ∃ δ > 0, ∀ h : ℝ, |h| < δ → |(G h)⁻¹ a b| ≤ |(G 0)⁻¹ a b| + 1 :=
    fun a b ↦ by
      obtain ⟨δab, hδab_pos, hδab⟩ := Metric.continuousAt_iff.mp (hinv_cont a b) 1 zero_lt_one
      refine ⟨δab, hδab_pos, fun h hh ↦ ?_⟩
      have hdist := hδab (by simpa [Real.dist_eq] using hh)
      rw [Real.dist_eq] at hdist
      linarith [(abs_sub_abs_le_abs_sub ((G h)⁻¹ a b) ((G 0)⁻¹ a b)).trans hdist.le]
  choose δ_entry hδ_entry_pos hδ_entry using hbound_entry
  let M_inv : ℝ := 1 + ∑ a : σ, ∑ b : σ, (|(G 0)⁻¹ a b| + 1)
  have hM_inv_pos : 0 < M_inv := by positivity
  by_cases hσ : Nonempty (σ × σ)
  · obtain ⟨s₀⟩ := hσ
    let δ : ℝ := min δ₀ ((Finset.univ : Finset (σ × σ)).inf' ⟨s₀, Finset.mem_univ s₀⟩
      fun p ↦ δ_entry p.1 p.2)
    have hδ_pos : 0 < δ :=
      lt_min hδ₀_pos ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_entry_pos p.1 p.2)
    refine ⟨M_inv, hM_inv_pos, δ, hδ_pos, fun h hh ↦ ⟨?_, fun a b ↦ ?_⟩⟩
    · have hh_abs : dist h 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
        exact lt_of_lt_of_le hh.2 (min_le_left _ _)
      have hdist := hδ₀ hh_abs
      rw [Real.dist_eq] at hdist
      have hne : (G h).det ≠ 0 := by
        intro h0; rw [h0, zero_sub, abs_neg] at hdist; exact lt_irrefl _ hdist
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
    · have hh_ab : |h| < δ_entry a b := by
        rw [abs_of_pos hh.1]
        exact lt_of_lt_of_le hh.2 ((min_le_right _ _).trans
          (Finset.inf'_le (fun p : σ × σ ↦ δ_entry p.1 p.2) (Finset.mem_univ (a, b))))
      have hle2 : |(G 0)⁻¹ a b| + 1 ≤ ∑ a' : σ, ∑ b' : σ, (|(G 0)⁻¹ a' b'| + 1) :=
        le_trans
          (Finset.single_le_sum (f := fun b' : σ ↦ |(G 0)⁻¹ a b'| + 1)
            (fun _ _ ↦ by positivity) (Finset.mem_univ b))
          (Finset.single_le_sum (f := fun a' : σ ↦ ∑ b' : σ, (|(G 0)⁻¹ a' b'| + 1))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ a))
      linarith [hδ_entry a b h hh_ab]
  · refine ⟨M_inv, hM_inv_pos, δ₀, hδ₀_pos, fun h hh ↦ ⟨?_, fun a b ↦ False.elim (hσ ⟨(a, b)⟩)⟩⟩
    have hh_abs : dist h 0 < δ₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; exact hh.2
    have hdist := hδ₀ hh_abs
    rw [Real.dist_eq] at hdist
    have hne : (G h).det ≠ 0 := by
      intro h0; rw [h0, zero_sub, abs_neg] at hdist; exact lt_irrefl _ hdist
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)

/-- **Repaired Lemma 3.2 (Sample Weight Bound)**: under full column rank of
`Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)`, there exist constants
`C > 0` and `δ > 0` such that for all `h ∈ Set.Ioo (0 : ℝ) δ`, every sample weight
`clsLaplacianWeightsA f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) i` has absolute
value at most `C * (h⁻¹) ^ 2`. -/
theorem clsLaplacianWeightsA_scaled_bound {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec) :
    ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ i : ι,
      |clsLaplacianWeightsA f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m) i| ≤
        C * (h⁻¹) ^ 2 := by
  classical
  obtain ⟨M_inv, hM_inv_pos, δ, hδ_pos, hG_bound⟩ :=
    exists_entry_bound_inv_scaledGramMatrix x xHat hB
  let σ := κ ⊕ NonconstMonomial D k
  let B := Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)
  let rhs₀ : σ → ℝ :=
    Sum.elim (fun m ↦ Δ (clsGspBasis f c₀ (xHat m)) 0)
      (fun α : NonconstMonomial D k ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0)
  let C : ℝ := 1 + (∑ i : ι, ∑ a : σ, |B i a|) * M_inv * (∑ b : σ, |rhs₀ b|)
  refine ⟨C, by positivity, δ, hδ_pos, fun h hh i ↦ ?_⟩
  obtain ⟨hGh, hinv_le⟩ := hG_bound h hh
  have hw := clsLaplacianWeights_scaled_eq hf hc₀ k D hh.1.ne' hGh
  have hwA : clsLaplacianWeightsA f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m) i =
      (h⁻¹) ^ 2 * (B *ᵥ ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀)) i := by
    rw [clsLaplacianWeightsA_def, clsWeightsA_def, ← clsLaplacianWeights_def]
    exact congrFun hw (Sum.inl i)
  have hq_le : ∀ a : σ,
      |((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) a| ≤ M_inv * ∑ b : σ, |rhs₀ b| :=
    fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hinv_le a b) (abs_nonneg _)
  have hBq_le : |(B *ᵥ ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀)) i| ≤ C := by
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum1 : (∑ a : σ, |B i a * ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) a|) ≤
        (∑ a : σ, |B i a|) * (M_inv * ∑ b : σ, |rhs₀ b|) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_le a) (abs_nonneg _)
    have hsum2 : (∑ a : σ, |B i a|) ≤ ∑ i' : ι, ∑ a : σ, |B i' a| :=
      Finset.single_le_sum (f := fun i' : ι ↦ ∑ a : σ, |B i' a|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hle : (∑ a : σ, |B i a|) * (M_inv * ∑ b : σ, |rhs₀ b|) ≤
        (∑ i' : ι, ∑ a : σ, |B i' a|) * M_inv * (∑ b : σ, |rhs₀ b|) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hsum2 (by positivity)
    exact hsum1.trans (hle.trans (le_add_of_nonneg_left zero_le_one))
  rw [hwA, abs_mul, abs_of_nonneg (sq_nonneg h⁻¹)]
  exact (mul_le_mul_of_nonneg_left hBq_le (sq_nonneg h⁻¹)).trans_eq (mul_comm _ _)

/-- **Repaired Lemma 3.2 (Full Weight Vector $O(h^{-2})$ Bound)**:
under full column rank of `Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)`,
there exist `C > 0` and `δ > 0` such that for all `h ∈ Set.Ioo (0 : ℝ) δ`, every component of
the full weight vector `clsLaplacianWeights f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m)`
has absolute value at most `C * (h⁻¹) ^ 2`. -/
theorem clsLaplacianWeights_scaled_isBigO {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec) :
    ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ s : ι ⊕ NonconstMonomial D k,
      |clsLaplacianWeights f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m) s| ≤
        C * (h⁻¹) ^ 2 := by
  classical
  obtain ⟨CA, hCA_pos, δA, hδA_pos, hA⟩ :=
    clsLaplacianWeightsA_scaled_bound hf hc₀ k x xHat hB
  obtain ⟨M_inv, hM_inv_pos, δG, hδG_pos, hG_bound⟩ :=
    exists_entry_bound_inv_scaledGramMatrix x xHat hB
  let σ := κ ⊕ NonconstMonomial D k
  let Phat := clsPolyMatrix D k xHat
  let deg : NonconstMonomial D k → ℕ := fun α ↦ ∑ j : Fin D, α.1.1 j
  let rhs₀ : σ → ℝ :=
    Sum.elim (fun m ↦ Δ (clsGspBasis f c₀ (xHat m)) 0)
      (fun α : NonconstMonomial D k ↦ Δ (RadialBasis.euclideanMonomial D α.1.1) 0)
  let CB : ℝ := 1 + (∑ α : NonconstMonomial D k, ∑ m : κ, |Phat m α|) *
    M_inv * (∑ b : σ, |rhs₀ b|)
  let C : ℝ := max CA CB
  let δ : ℝ := min 1 (min δA δG)
  refine ⟨C, lt_of_lt_of_le hCA_pos (le_max_left _ _), δ,
    lt_min zero_lt_one (lt_min hδA_pos hδG_pos), fun h hh s ↦ ?_⟩
  rcases s with i | α
  · have hhA : h ∈ Set.Ioo (0 : ℝ) δA :=
      ⟨hh.1, lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hA_i := hA h hhA i
    rw [clsLaplacianWeightsA_def, clsWeightsA_def, ← clsLaplacianWeights_def] at hA_i
    exact hA_i.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h⁻¹))
  · have hh_pos : 0 < h := hh.1
    have hh_le_one : h ≤ 1 := (hh.2.trans_le (min_le_left _ _)).le
    have hhG : h ∈ Set.Ioo (0 : ℝ) δG :=
      ⟨hh.1, lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
    obtain ⟨hGh, hinv_le⟩ := hG_bound h hhG
    have hw := clsLaplacianWeights_scaled_eq hf hc₀ k D hh_pos.ne' hGh
    have hwB : clsLaplacianWeights f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m)
        (Sum.inr α) =
        (h⁻¹) ^ 2 * h ^ deg α *
          ((clsPolyMatrix D k xHat)ᵀ *ᵥ
            (fun m ↦ ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) (Sum.inl m))) α :=
      congrFun hw (Sum.inr α)
    have hq_le : ∀ a : σ,
        |((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) a| ≤ M_inv * ∑ b : σ, |rhs₀ b| :=
      fun a ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hinv_le a b) (abs_nonneg _)
    have hPhatq_le : |((clsPolyMatrix D k xHat)ᵀ *ᵥ
        (fun m ↦ ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) (Sum.inl m))) α| ≤ CB := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum1 : (∑ m : κ,
          |Phat m α * ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) (Sum.inl m)|) ≤
          (∑ m : κ, |Phat m α|) * (M_inv * ∑ b : σ, |rhs₀ b|) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_le (Sum.inl m)) (abs_nonneg _)
      have hsum2 : (∑ m : κ, |Phat m α|) ≤
          ∑ α' : NonconstMonomial D k, ∑ m : κ, |Phat m α'| :=
        Finset.single_le_sum (f := fun α' : NonconstMonomial D k ↦ ∑ m : κ, |Phat m α'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)
      have hle : (∑ m : κ, |Phat m α|) * (M_inv * ∑ b : σ, |rhs₀ b|) ≤
          (∑ α' : NonconstMonomial D k, ∑ m : κ, |Phat m α'|) * M_inv * (∑ b : σ, |rhs₀ b|) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hsum2 (by positivity)
      exact hsum1.trans (hle.trans (le_add_of_nonneg_left zero_le_one))
    have hpow_le : |h ^ deg α| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hh_pos.le _)]
      exact pow_le_one₀ hh_pos.le hh_le_one
    rw [hwB, mul_assoc ((h⁻¹) ^ 2), abs_mul, abs_of_nonneg (sq_nonneg h⁻¹)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h⁻¹) |>.trans' (by rw [mul_comm])
    rw [abs_mul]
    calc |h ^ deg α| * |((clsPolyMatrix D k xHat)ᵀ *ᵥ
            (fun m ↦ ((scaledGramMatrix f c₀ k D x xHat h)⁻¹ *ᵥ rhs₀) (Sum.inl m))) α|
        ≤ 1 * CB := mul_le_mul hpow_le hPhatq_le (abs_nonneg _) zero_le_one
      _ = CB := one_mul CB
      _ ≤ C := le_max_right _ _

/-- **Repaired Lemma 3.2 (Arbitrary Vector Norm / Seminorm Form, )**:
for any seminorm (in particular any vector norm) `p` on `ι ⊕ NonconstMonomial D k → ℝ`,
`p (clsLaplacianWeights f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m)) = O(h⁻²)`
as `h → 0⁺` whenever `[Ψ  P]` has full column rank. -/
theorem clsLaplacianWeights_scaled_seminorm_isBigO {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    (p : Seminorm ℝ (ι ⊕ NonconstMonomial D k → ℝ)) :
    ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      p (clsLaplacianWeights f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m)) ≤
        C * (h⁻¹) ^ 2 := by
  classical
  obtain ⟨C₀, hC₀_pos, δ, hδ_pos, hcomp⟩ :=
    clsLaplacianWeights_scaled_isBigO hf hc₀ k x xHat hB
  let σ := ι ⊕ NonconstMonomial D k
  let C : ℝ := 1 + C₀ * ∑ s : σ, p (Pi.single s 1)
  refine ⟨C, by positivity, δ, hδ_pos, fun h hh ↦ ?_⟩
  let w : σ → ℝ := clsLaplacianWeights f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m)
  have hw_decomp : w = ∑ s : σ, w s • Pi.single s (1 : ℝ) := by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hp_sum : ∀ S : Finset σ, p (∑ s ∈ S, w s • Pi.single s (1 : ℝ)) ≤
      ∑ s ∈ S, p (w s • Pi.single s (1 : ℝ)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [map_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
  have hp_le : p w ≤ ∑ s : σ, |w s| * p (Pi.single s (1 : ℝ)) := by
    conv_lhs => rw [hw_decomp]
    refine (hp_sum Finset.univ).trans_eq ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
  have hp_nonneg : ∀ y : σ → ℝ, 0 ≤ p y := fun y ↦ by
    have h0 := map_add_le_add p y (-y)
    have hneg : p (-y) = p y := by simp
    rw [add_neg_cancel, map_zero, hneg] at h0
    linarith
  have hsum_le : (∑ s : σ, |w s| * p (Pi.single s (1 : ℝ))) ≤
      (C₀ * ∑ s : σ, p (Pi.single s (1 : ℝ))) * (h⁻¹) ^ 2 := by
    calc (∑ s : σ, |w s| * p (Pi.single s (1 : ℝ)))
        ≤ ∑ s : σ, (C₀ * (h⁻¹) ^ 2) * p (Pi.single s (1 : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_right (hcomp h hh s) (hp_nonneg _)
      _ = (C₀ * ∑ s : σ, p (Pi.single s (1 : ℝ))) * (h⁻¹) ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  exact hp_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h⁻¹)))

end ScaledWeightBound

end Papers.arxiv_2407_06467
