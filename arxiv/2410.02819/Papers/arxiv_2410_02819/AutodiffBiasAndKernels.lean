

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marien Chenaud, Frédéric Magoulès, José
   Alves, "Physics-Informed Graph-Mesh Networks for PDEs: A hybrid approach for complex
   problems", arXiv:2410.02819v1, https://arxiv.org/abs/2410.02819v1, DOI:
   https://doi.org/10.1016/j.advengsoft.2024.103758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Autodifferentiation Bias on Enriched Inputs and Differentiable Numerical Kernels

This module formalizes the analytical results on automatic differentiation bias for field-enriched
physics-informed models and custom reverse-mode backpropagation through external finite-element
numerical operators from Marien Chenaud, Frédéric Magoulès, and José Alves,
*Physics-Informed Graph-Mesh Networks for PDEs: A hybrid approach for complex problems*
(`arXiv:2410.02819`, `paper.tex`).

## Main declarations

* **Canonical decomposition of affine scalar models** (Section 2.2):
  `Papers.arxiv_2410_02819.affineFieldWeight`, `Papers.arxiv_2410_02819.affineSpaceWeight`,
  `Papers.arxiv_2410_02819.affineConstTerm`, `Papers.arxiv_2410_02819.mkAffineScalarMap`,
  `affineScalarMapLinearEquiv`, `affineScalarMap_apply_eq`,
  `Papers.arxiv_2410_02819.forall_apply_eq_iff_eq_affineWeights`,
  `existsUnique_affineScalarMap_decomp`, `affineConstTerm_eq_zero_iff`.
* **True spatial derivatives vs. detached autodifferentiation** (Sections 2.2 and 4.2):
  `Papers.arxiv_2410_02819.evalWithField`, `Papers.arxiv_2410_02819.detachedSpatialFDeriv`,
  `Papers.arxiv_2410_02819.detachedSpatialGrad`, `Papers.arxiv_2410_02819.detachedSpatialLaplacian`,
  `Papers.arxiv_2410_02819.fderiv_evalWithField_sub_detachedSpatialFDeriv`,
  `fderiv_evalWithField_affine_single`, `gradient_evalWithField_affine`,
  `detachedSpatialFDeriv_affine_single`, `detachedSpatialGrad_affine`,
  `Papers.arxiv_2410_02819.fderiv_evalWithField_sub_detachedSpatialFDeriv_affine`,
  `Papers.arxiv_2410_02819.detachedSpatialFDeriv_eq_true_iff`,
  `detachedSpatialGrad_eq_true_iff`, `laplacian_evalWithField_affine`,
  `detachedSpatialLaplacian_affine_eq_zero`, `fieldPassthroughMap`,
  `Papers.arxiv_2410_02819.targetPotential_autodiff_gradient_failure`,
  `Papers.arxiv_2410_02819.planarHarmonicPotential`.
* **Differentiable numerical kernels and reverse-mode backpropagation** (Section 2.3):
  `hasFDerivAt_numericalKernel`, `fderiv_numericalKernel`,
  `Papers.arxiv_2410_02819.hasFDerivAt_loss_comp_numericalKernel`,
  `Papers.arxiv_2410_02819.hasGradientAt_loss_comp_numericalKernel`,
  `gradient_loss_comp_numericalKernel`, `matrixNumericalKernel`,
  `Papers.arxiv_2410_02819.adjoint_matrixNumericalKernel`,
  `hasGradientAt_loss_comp_matrixNumericalKernel`, `sampleNodes`,
  `numericalGradKernel_evalWithField_affine`, `simplexNodes`,
  `Papers.arxiv_2410_02819.simplexGradMatrix`, `Papers.arxiv_2410_02819.simplexMeshGradKernel`.

## Source correspondence

Anchored to `paper.tex`:
* Section 2.2 (`\label{subsec:pbGrad}`, Equations (6)–(7)): `affineFieldWeight`,
  `Papers.arxiv_2410_02819.affineSpaceWeight`, `Papers.arxiv_2410_02819.affineConstTerm`,
  `Papers.arxiv_2410_02819.mkAffineScalarMap`, `Papers.arxiv_2410_02819.affineScalarMap_apply_eq`,
  `Papers.arxiv_2410_02819.existsUnique_affineScalarMap_decomp`,
  `fderiv_evalWithField_affine_single`, `gradient_evalWithField_affine`,
  `detachedSpatialFDeriv_affine_single`, `detachedSpatialGrad_affine`,
  `Papers.arxiv_2410_02819.fderiv_evalWithField_sub_detachedSpatialFDeriv_affine`,
  `Papers.arxiv_2410_02819.detachedSpatialFDeriv_eq_true_iff`,
  `Papers.arxiv_2410_02819.fderiv_evalWithField_sub_detachedSpatialFDeriv`.
* Section 2.3 (`\label{subsec:computeGrad}`, Figure `\label{fig:workflow}`):
  `hasFDerivAt_numericalKernel`, `fderiv_numericalKernel`,
  `Papers.arxiv_2410_02819.hasFDerivAt_loss_comp_numericalKernel`,
  `hasGradientAt_loss_comp_numericalKernel`, `matrixNumericalKernel`,
  `Papers.arxiv_2410_02819.adjoint_matrixNumericalKernel`,
  `numericalGradKernel_evalWithField_affine`, `simplexMeshGradKernel`.
* Section 4.2 (`\label{eq:staticPb2d}`, `\label{fig:pot2D}`):
  `Papers.arxiv_2410_02819.laplacian_evalWithField_affine`,
  `detachedSpatialLaplacian_affine_eq_zero`, `fieldPassthroughMap`,
  `Papers.arxiv_2410_02819.targetPotential_autodiff_gradient_failure`,
  `Papers.arxiv_2410_02819.planarHarmonicPotential`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_02819

/-! ### 1. Canonical Decomposition of Affine Scalar Maps -/

section AffineScalarMap

variable {n : ℕ}

/-- Scalar field weight $\alpha = M_{\mathrm{lin}}(1, 0) \in \mathbb{R}$ of an affine scalar map
$M : (\mathbb{R} \times \mathbb{R}^n) \to^{\mathrm{a}}[\mathbb{R}] \mathbb{R}$. -/
def affineFieldWeight (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) : ℝ :=
  M.linear (1, 0)

theorem affineFieldWeight_def (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    affineFieldWeight M = M.linear (1, 0) := by rfl

/-- Spatial gradient weight vector $\beta \in \mathbb{R}^n$ of an affine scalar map
$M : (\mathbb{R} \times \mathbb{R}^n) \to^{\mathrm{a}}[\mathbb{R}] \mathbb{R}$, with components
$\beta_k = M_{\mathrm{lin}}(0, b_k)$ along the canonical basis vectors $b_k$. -/
def affineSpaceWeight (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ M.linear (0, EuclideanSpace.single k 1)

theorem affineSpaceWeight_def (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    affineSpaceWeight M = WithLp.toLp 2 fun k ↦ M.linear (0, EuclideanSpace.single k 1) := by rfl

@[simp, grind =]
theorem affineSpaceWeight_apply (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) (k : Fin n) :
    affineSpaceWeight M k = M.linear (0, EuclideanSpace.single k 1) := by rfl

/-- Constant offset $\gamma = M(0, 0) \in \mathbb{R}$ of an affine scalar map
$M : (\mathbb{R} \times \mathbb{R}^n) \to^{\mathrm{a}}[\mathbb{R}] \mathbb{R}$. -/
def affineConstTerm (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) : ℝ :=
  M (0, 0)

theorem affineConstTerm_def (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    affineConstTerm M = M (0, 0) := by rfl

/-- Constructs the affine scalar map
$(\varphi, x) \mapsto \alpha \varphi + \langle \beta, x \rangle_{\mathbb{R}} + \gamma$ from scalar
parameters $\alpha, \gamma \in \mathbb{R}$ and spatial weight $\beta \in \mathbb{R}^n$. -/
def mkAffineScalarMap (α : ℝ) (β : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ where
  toFun p := α * p.1 + ⟪β, p.2⟫_ℝ + γ
  linear :=
    { toFun := fun p ↦ α * p.1 + ⟪β, p.2⟫_ℝ
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right, RingHom.id_apply]
        ring }
  map_vadd' p v := by
    change α * (v.1 + p.1) + ⟪β, v.2 + p.2⟫_ℝ + γ =
      (α * v.1 + ⟪β, v.2⟫_ℝ) + (α * p.1 + ⟪β, p.2⟫_ℝ + γ)
    rw [inner_add_right]; ring

theorem mkAffineScalarMap_def (α : ℝ) (β : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    ⇑(mkAffineScalarMap α β γ) = fun p ↦ α * p.1 + ⟪β, p.2⟫_ℝ + γ := by rfl

@[simp, grind =] theorem mkAffineScalarMap_apply (α : ℝ) (β : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    mkAffineScalarMap α β γ p = α * p.1 + ⟪β, p.2⟫_ℝ + γ := by rfl

@[simp, grind =] theorem mkAffineScalarMap_linear_apply (α : ℝ) (β : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (mkAffineScalarMap α β γ).linear p = α * p.1 + ⟪β, p.2⟫_ℝ := by rfl

@[simp, grind =] theorem affineFieldWeight_mkAffineScalarMap (α : ℝ) (β : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) : affineFieldWeight (mkAffineScalarMap α β γ) = α := by simp [affineFieldWeight]

@[simp, grind =] theorem affineSpaceWeight_mkAffineScalarMap (α : ℝ) (β : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) : affineSpaceWeight (mkAffineScalarMap α β γ) = β := by
  ext k; simp [affineSpaceWeight, EuclideanSpace.inner_single_right]

@[simp, grind =] theorem affineConstTerm_mkAffineScalarMap (α : ℝ) (β : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) : affineConstTerm (mkAffineScalarMap α β γ) = γ := by simp [affineConstTerm]

private lemma linear_zero_snd_eq_inner (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.linear (0, x) = ⟪affineSpaceWeight M, x⟫_ℝ := by
  have hx : ((0 : ℝ), x) = ∑ k : Fin n, x k • ((0 : ℝ), EuclideanSpace.single k (1 : ℝ)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    ext k; simp [Prod.snd_sum, Pi.single_apply]
  rw [hx, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, affineSpaceWeight_apply, RCLike.inner_apply, conj_trivial]

/-- Every affine scalar map $M : (\mathbb{R} \times \mathbb{R}^n) \to^{\mathrm{a}}[\mathbb{R}]
\mathbb{R}$ evaluates as $M(v, x) = \alpha v + \langle \beta, x \rangle_{\mathbb{R}} + \gamma$ with
canonical parameters $\alpha = \mathrm{affineFieldWeight}\;M$,
$\beta = \mathrm{affineSpaceWeight}\;M$, and $\gamma = \mathrm{affineConstTerm}\;M$. -/
theorem affineScalarMap_apply_eq (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (v : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    M (v, x) = affineFieldWeight M * v + ⟪affineSpaceWeight M, x⟫_ℝ + affineConstTerm M := by
  have hvadd : ((v, x) : ℝ × EuclideanSpace ℝ (Fin n)) =
      (v, x) +ᵥ ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by simp
  have hsplit : ((v, x) : ℝ × EuclideanSpace ℝ (Fin n)) =
      v • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, x) := by ext <;> simp
  rw [hvadd, M.map_vadd, vadd_eq_add]
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, smul_eq_mul, mul_comm v, linear_zero_snd_eq_inner]
  rfl

@[simp]
theorem mkAffineScalarMap_decomp (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    mkAffineScalarMap (affineFieldWeight M) (affineSpaceWeight M) (affineConstTerm M) = M := by
  ext ⟨v, x⟩; exact (affineScalarMap_apply_eq M v x).symm

/-- A triple $(\alpha', \beta', \gamma')$ represents an affine scalar map $M$ at all inputs
$(v, x)$ if and only if it equals the canonical triple
$(\mathrm{affineFieldWeight}\;M, \mathrm{affineSpaceWeight}\;M, \mathrm{affineConstTerm}\;M)$. -/
theorem forall_apply_eq_iff_eq_affineWeights (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (α' : ℝ) (β' : EuclideanSpace ℝ (Fin n)) (γ' : ℝ) :
    (∀ (v : ℝ) (x : EuclideanSpace ℝ (Fin n)), M (v, x) = α' * v + ⟪β', x⟫_ℝ + γ') ↔
      α' = affineFieldWeight M ∧ β' = affineSpaceWeight M ∧ γ' = affineConstTerm M := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hM : M = mkAffineScalarMap α' β' γ' := by ext ⟨v, x⟩; exact h v x
    rw [hM]; simp
  · rintro ⟨rfl, rfl, rfl⟩ v x
    exact affineScalarMap_apply_eq M v x

/-- Every affine scalar map $M : (\mathbb{R} \times \mathbb{R}^n) \to^{\mathrm{a}}[\mathbb{R}]
\mathbb{R}$ admits a unique parameter triple $(\alpha, \beta, \gamma) \in \mathbb{R} \times
\mathbb{R}^n \times \mathbb{R}$ such that
$M(v, x) = \alpha v + \langle \beta, x \rangle_{\mathbb{R}} + \gamma$ for all $(v, x)$. -/
theorem existsUnique_affineScalarMap_decomp (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    ∃! p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ,
      ∀ (v : ℝ) (x : EuclideanSpace ℝ (Fin n)), M (v, x) = p.1 * v + ⟪p.2.1, x⟫_ℝ + p.2.2 := by
  refine ⟨(affineFieldWeight M, affineSpaceWeight M, affineConstTerm M),
    affineScalarMap_apply_eq M, ?_⟩
  rintro ⟨α', β', γ'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := (forall_apply_eq_iff_eq_affineWeights M α' β' γ').mp h
  rfl

/-- Linear isomorphism between parameter triples $(\alpha, \beta, \gamma) \in \mathbb{R} \times
\mathbb{R}^n \times \mathbb{R}$ and affine scalar maps
$M : (\mathbb{R} \times \mathbb{R}^n) \to^{\mathrm{a}}[\mathbb{R}] \mathbb{R}$. -/
def affineScalarMapLinearEquiv :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] ((ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) where
  toFun p := mkAffineScalarMap p.1 p.2.1 p.2.2
  map_add' p q := by
    ext ⟨v, x⟩
    simp only [Prod.fst_add, Prod.snd_add, mkAffineScalarMap_apply, FunLike.coe_add,
      Pi.add_apply, inner_add_left]
    ring
  map_smul' c p := by
    ext ⟨v, x⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mkAffineScalarMap_apply,
      FunLike.coe_smul, Pi.smul_apply, inner_smul_left, conj_trivial, RingHom.id_apply]
    ring
  invFun M := (affineFieldWeight M, affineSpaceWeight M, affineConstTerm M)
  left_inv p := by rcases p with ⟨α, β, γ⟩; simp
  right_inv M := mkAffineScalarMap_decomp M

@[simp] theorem affineScalarMapLinearEquiv_apply (p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    affineScalarMapLinearEquiv p = mkAffineScalarMap p.1 p.2.1 p.2.2 := by rfl

@[simp] theorem affineScalarMapLinearEquiv_symm_apply (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    affineScalarMapLinearEquiv.symm M =
      (affineFieldWeight M, affineSpaceWeight M, affineConstTerm M) := by rfl

/-- An affine scalar map $M$ vanishes at the origin $(0, 0)$ if and only if its constant offset
$\mathrm{affineConstTerm}\;M$ vanishes (the homogeneous linear case). -/
theorem affineConstTerm_eq_zero_iff (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    M (0, 0) = 0 ↔ affineConstTerm M = 0 := by rfl

@[simp, grind =] theorem affineConstTerm_toAffineMap (L : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ) :
    affineConstTerm L.toAffineMap = 0 := map_zero L

/-- An affine scalar map coincides with its homogeneous linear part $M_{\mathrm{lin}}$ if and only
if $\mathrm{affineConstTerm}\;M = 0$. -/
theorem toAffineMap_linear_eq_iff_affineConstTerm_eq_zero
    (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    M.linear.toAffineMap = M ↔ affineConstTerm M = 0 := by
  refine ⟨fun h ↦ by rw [← h, affineConstTerm_toAffineMap], fun h ↦ ?_⟩
  ext ⟨v, x⟩
  have h0 : M.linear.toAffineMap (v, x) = affineFieldWeight M * v + ⟪affineSpaceWeight M, x⟫_ℝ := by
    simpa [affineFieldWeight, affineSpaceWeight] using
      affineScalarMap_apply_eq M.linear.toAffineMap v x
  rw [h0, affineScalarMap_apply_eq M v x, h, add_zero]

end AffineScalarMap

/-! ### 2. True Spatial Derivatives vs. Detached Autodifferentiation -/

section GeneralAutodiffBias

/-- Evaluates a field-and-position map $F : G \times E \to H$ along a spatially varying input field
$\varphi : E \to G$ via $x \mapsto F(\varphi(x), x)$. -/
def evalWithField {E G H : Type*} (F : G × E → H) (φ : E → G) (x : E) : H :=
  F (φ x, x)

theorem evalWithField_def {E G H : Type*} (F : G × E → H) (φ : E → G) :
    evalWithField F φ = fun x ↦ F (φ x, x) := by rfl

@[simp, grind =]
theorem evalWithField_apply {E G H : Type*} (F : G × E → H) (φ : E → G) (x : E) :
    evalWithField F φ x = F (φ x, x) := by rfl

/-- Detached partial spatial Fréchet derivative of $F : G \times E \to H$ along $\varphi : E \to G$
at $x \in E$, differentiating $y \mapsto F(\varphi(x), y)$ at $x$ with $\varphi(x)$ held fixed
(modeling automatic differentiation when $\varphi$ has no computational-graph link to $x$). -/
def detachedSpatialFDeriv {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : G × E → H) (φ : E → G) (x : E) : E →L[ℝ] H :=
  fderiv ℝ (fun y ↦ F (φ x, y)) x

theorem detachedSpatialFDeriv_def {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : G × E → H) (φ : E → G) (x : E) :
    detachedSpatialFDeriv F φ x = fderiv ℝ (fun y ↦ F (φ x, y)) x := by rfl

section NormedChainRule

variable {E G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- When $F : G \times E \to H$ has Fréchet derivative $dF$ at $(\varphi(x), x)$, the detached
spatial Fréchet derivative equals the second partial derivative $dF \circ \mathrm{inr}$. -/
theorem detachedSpatialFDeriv_of_hasFDerivAt {F : G × E → H} {dF : G × E →L[ℝ] H}
    (φ : E → G) {x : E} (hF : HasFDerivAt F dF (φ x, x)) :
    detachedSpatialFDeriv F φ x = dF.comp (ContinuousLinearMap.inr ℝ G E) := by
  have hslice : HasFDerivAt (fun y ↦ (φ x, y)) (ContinuousLinearMap.inr ℝ G E) x := by
    refine ((hasFDerivAt_const (φ x) x).prodMk (hasFDerivAt_id x)).congr_fderiv ?_
    ext v <;> simp
  exact (hF.comp x hslice).fderiv

/-- Full spatial chain rule for $x \mapsto F(\varphi(x), x)$ on arbitrary real normed spaces: the
true Fréchet derivative decomposes into $(dF \circ \mathrm{inl}) \circ d\varphi$ plus
$dF \circ \mathrm{inr}$. -/
theorem hasFDerivAt_evalWithField {F : G × E → H} {dF : G × E →L[ℝ] H}
    {φ : E → G} {dφ : E →L[ℝ] G} {x : E}
    (hF : HasFDerivAt F dF (φ x, x)) (hφ : HasFDerivAt φ dφ x) :
    HasFDerivAt (evalWithField F φ)
      ((dF.comp (ContinuousLinearMap.inl ℝ G E)).comp dφ +
        dF.comp (ContinuousLinearMap.inr ℝ G E)) x := by
  have hgraph : HasFDerivAt (fun y ↦ (φ y, y))
      ((ContinuousLinearMap.inl ℝ G E).comp dφ + ContinuousLinearMap.inr ℝ G E) x := by
    refine (hφ.prodMk (hasFDerivAt_id x)).congr_fderiv ?_
    ext v <;> simp
  rw [evalWithField_def]
  have hcomp : HasFDerivAt (F ∘ fun y ↦ (φ y, y))
      (dF.comp ((ContinuousLinearMap.inl ℝ G E).comp dφ + ContinuousLinearMap.inr ℝ G E)) x :=
    HasFDerivAt.comp (f := fun y ↦ (φ y, y)) x hF hgraph
  refine hcomp.congr_fderiv ?_
  ext v; simp

/-- Exact Fréchet-derivative bias between the true spatial derivative of
$x \mapsto F(\varphi(x), x)$ and detached spatial autodifferentiation on arbitrary real normed
spaces: the omitted contribution is $(dF \circ \mathrm{inl}) \circ d\varphi$. -/
theorem fderiv_evalWithField_sub_detachedSpatialFDeriv {F : G × E → H} {dF : G × E →L[ℝ] H}
    {φ : E → G} {dφ : E →L[ℝ] G} {x : E}
    (hF : HasFDerivAt F dF (φ x, x)) (hφ : HasFDerivAt φ dφ x) :
    fderiv ℝ (evalWithField F φ) x - detachedSpatialFDeriv F φ x =
      (dF.comp (ContinuousLinearMap.inl ℝ G E)).comp dφ := by
  rw [(hasFDerivAt_evalWithField hF hφ).fderiv, detachedSpatialFDeriv_of_hasFDerivAt φ hF,
    add_sub_cancel_right]

end NormedChainRule

end GeneralAutodiffBias

/-! ### 3. Affine Scalar Autodiff Bias and Target-Potential Failure -/

section AffineAutodiffBias

/-- Detached spatial gradient of $F : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ along
$\varphi : \mathbb{R}^n \to \mathbb{R}$ at $x \in \mathbb{R}^n$, differentiating
$y \mapsto F(\varphi(x), y)$ with $\varphi(x)$ held fixed. -/
def detachedSpatialGrad {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ F (φ x, y)) x

theorem detachedSpatialGrad_def {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    detachedSpatialGrad F φ x = gradient (fun y ↦ F (φ x, y)) x := by rfl

@[simp, grind =]
theorem inner_detachedSpatialGrad_left {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪detachedSpatialGrad F φ x, v⟫_ℝ = detachedSpatialFDeriv F φ x v :=
  inner_gradient_left

/-- Detached spatial Laplacian of $F : G \times E \to H$ along $\varphi : E \to G$ at $x \in E$,
evaluating the Laplacian of $y \mapsto F(\varphi(x), y)$ at $x$ with $\varphi(x)$ held fixed. -/
def detachedSpatialLaplacian {E G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : G × E → H) (φ : E → G) (x : E) : H :=
  Laplacian.laplacian (fun y ↦ F (φ x, y)) x

theorem detachedSpatialLaplacian_def {E G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : G × E → H) (φ : E → G) (x : E) :
    detachedSpatialLaplacian F φ x = Laplacian.laplacian (fun y ↦ F (φ x, y)) x := by rfl

section EuclideanAffine

variable {n : ℕ}

private def affineScalarFDeriv (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  affineFieldWeight M • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) +
    (innerSL ℝ (affineSpaceWeight M)).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))

private lemma hasFDerivAt_affineScalarMap (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt M (affineScalarFDeriv M) p := by
  have hfun : (⇑M : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) =
      fun q ↦ affineScalarFDeriv M q + affineConstTerm M := by
    funext ⟨v, y⟩; simp [affineScalarMap_apply_eq, affineScalarFDeriv]
  rw [hfun]
  exact (affineScalarFDeriv M).hasFDerivAt.add_const (affineConstTerm M)

@[simp, grind =]
theorem detachedSpatialFDeriv_affine (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    detachedSpatialFDeriv M φ x = innerSL ℝ (affineSpaceWeight M) := by
  rw [detachedSpatialFDeriv_of_hasFDerivAt φ (hasFDerivAt_affineScalarMap M (φ x, x))]
  ext v; simp [affineScalarFDeriv]

/-- Detached spatial partial derivative of an affine scalar model along the $k$-th canonical basis
vector $b_k$: holding $\varphi(x)$ fixed yields $\beta_k$ unconditionally, omitting
$\alpha \frac{\partial \varphi}{\partial x_k}(x)$. -/
theorem detachedSpatialFDeriv_affine_single (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    detachedSpatialFDeriv M φ x (EuclideanSpace.single k 1) = affineSpaceWeight M k := by
  simp [EuclideanSpace.inner_single_right]

/-- Detached spatial gradient of an affine scalar model $M$: holding $\varphi(x)$ fixed returns the
constant spatial weight $\beta = \mathrm{affineSpaceWeight}\;M$ everywhere. -/
@[simp, grind =]
theorem detachedSpatialGrad_affine (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    detachedSpatialGrad M φ x = affineSpaceWeight M := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_detachedSpatialGrad_left, detachedSpatialFDeriv_affine, innerSL_apply_apply]

/-- True spatial Fréchet derivative of $x \mapsto M(\varphi(x), x)$ for an affine scalar model $M$
and differentiable field $\varphi$. -/
theorem fderiv_evalWithField_affine (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (evalWithField M φ) x =
      affineFieldWeight M • fderiv ℝ φ x + innerSL ℝ (affineSpaceWeight M) := by
  rw [(hasFDerivAt_evalWithField (hasFDerivAt_affineScalarMap M (φ x, x)) hφ.hasFDerivAt).fderiv]
  ext v; simp [affineScalarFDeriv]

/-- True $k$-th spatial partial derivative of $x \mapsto M(\varphi(x), x)$ along the canonical
basis vector $b_k$ for an affine scalar model $M$ and differentiable input field $\varphi$:
$\frac{\partial}{\partial x_k} M(\varphi(x), x) =
\alpha \frac{\partial \varphi}{\partial x_k}(x) + \beta_k$. -/
theorem fderiv_evalWithField_affine_single (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (k : Fin n) :
    fderiv ℝ (evalWithField M φ) x (EuclideanSpace.single k 1) =
      affineFieldWeight M * fderiv ℝ φ x (EuclideanSpace.single k 1) + affineSpaceWeight M k := by
  rw [fderiv_evalWithField_affine M hφ]
  simp [EuclideanSpace.inner_single_right]

/-- True spatial gradient of $x \mapsto M(\varphi(x), x)$ for an affine scalar model $M$ and
differentiable input field $\varphi$:
$\nabla (x \mapsto M(\varphi(x), x))(x) = \alpha \nabla \varphi(x) + \beta$. -/
theorem gradient_evalWithField_affine (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    gradient (evalWithField M φ) x =
      affineFieldWeight M • gradient φ x + affineSpaceWeight M := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_evalWithField_affine M hφ, add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_add_left, inner_smul_left, conj_trivial, inner_gradient_left]

/-- Exact directional autodifferentiation bias along $b_k$ for an affine scalar model $M$:
the difference between the true $k$-th partial derivative and the detached partial derivative
equals $\alpha \frac{\partial \varphi}{\partial x_k}(x)$. -/
theorem fderiv_evalWithField_sub_detachedSpatialFDeriv_affine
    (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (k : Fin n) :
    fderiv ℝ (evalWithField M φ) x (EuclideanSpace.single k 1) -
        detachedSpatialFDeriv M φ x (EuclideanSpace.single k 1) =
      affineFieldWeight M * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
  rw [fderiv_evalWithField_affine_single M hφ k, detachedSpatialFDeriv_affine_single,
    add_sub_cancel_right]

/-- Exact gradient autodifferentiation bias for an affine scalar model $M$: the difference between
the true spatial gradient and the detached spatial gradient equals $\alpha \nabla \varphi(x)$. -/
theorem gradient_evalWithField_sub_detachedSpatialGrad_affine
    (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    gradient (evalWithField M φ) x - detachedSpatialGrad M φ x =
      affineFieldWeight M • gradient φ x := by
  rw [gradient_evalWithField_affine M hφ, detachedSpatialGrad_affine, add_sub_cancel_right]

/-- Detached autodifferentiation agrees with the true $k$-th spatial partial derivative of an
affine scalar model $M$ at $x$ if and only if either $\alpha = 0$ or
$\frac{\partial \varphi}{\partial x_k}(x) = 0$. -/
theorem detachedSpatialFDeriv_eq_true_iff (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (k : Fin n) :
    detachedSpatialFDeriv M φ x (EuclideanSpace.single k 1) =
        fderiv ℝ (evalWithField M φ) x (EuclideanSpace.single k 1) ↔
      affineFieldWeight M = 0 ∨ fderiv ℝ φ x (EuclideanSpace.single k 1) = 0 := by
  rw [detachedSpatialFDeriv_affine_single, fderiv_evalWithField_affine_single M hφ k]
  refine ⟨fun h ↦ mul_eq_zero.mp (by linarith), ?_⟩
  rintro (hα | hd)
  · simp [hα]
  · simp [hd]

/-- Detached autodifferentiation agrees with the true spatial gradient of an affine scalar model
$M$ at $x$ if and only if either $\alpha = 0$ or $\nabla \varphi(x) = 0$. -/
theorem detachedSpatialGrad_eq_true_iff (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    detachedSpatialGrad M φ x = gradient (evalWithField M φ) x ↔
      affineFieldWeight M = 0 ∨ gradient φ x = 0 := by
  rw [detachedSpatialGrad_affine, gradient_evalWithField_affine M hφ]
  refine ⟨fun h ↦ smul_eq_zero.mp (by simpa using sub_eq_zero.mpr h.symm), ?_⟩
  rintro (hα | hg)
  · simp [hα]
  · simp [hg]

private lemma laplacian_inner_add_const (β : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪β, y⟫_ℝ + c) x = 0 := by
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪β, y⟫_ℝ + c) =
      fun _ ↦ innerSL ℝ β := by
    funext z; exact ((innerSL ℝ β).hasFDerivAt.add_const c).fderiv
  rw [TauCeti.laplacian_eq_traceL, hfderiv, fderiv_const_apply, map_zero]

/-- Detached spatial Laplacian of an affine scalar model $M$ vanishes identically at every point
$x \in \mathbb{R}^n$, regardless of the input field $\varphi$. -/
@[simp, grind =]
theorem detachedSpatialLaplacian_affine_eq_zero (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    detachedSpatialLaplacian M φ x = 0 := by
  have hslice : (fun y ↦ M (φ x, y)) =
      fun y ↦ ⟪affineSpaceWeight M, y⟫_ℝ + (affineFieldWeight M * φ x + affineConstTerm M) := by
    funext y; rw [affineScalarMap_apply_eq]; ring
  rw [detachedSpatialLaplacian_def, hslice, laplacian_inner_add_const]

/-- True spatial Laplacian of $x \mapsto M(\varphi(x), x)$ for an affine scalar model $M$ and a
field $\varphi$ that is $C^2$ at $x$: the affine spatial term $\langle \beta, x \rangle + \gamma$
is harmonic, leaving $\Delta(M(\varphi(\cdot), \cdot))(x) = \alpha \Delta \varphi(x)$. -/
theorem laplacian_evalWithField_affine (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    Laplacian.laplacian (evalWithField M φ) x =
      affineFieldWeight M * Laplacian.laplacian φ x := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪affineSpaceWeight M, y⟫_ℝ + affineConstTerm M
  have hdecomp : evalWithField M φ = (affineFieldWeight M • φ) + g := by
    funext y
    simp only [evalWithField_apply, affineScalarMap_apply_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, g]
    ring
  have hg : ContDiffAt ℝ 2 g x :=
    ((innerSL ℝ (affineSpaceWeight M)).contDiff.add contDiff_const).contDiffAt
  have hadd : Laplacian.laplacian ((affineFieldWeight M • φ) + g) x =
      Laplacian.laplacian (affineFieldWeight M • φ) x + Laplacian.laplacian g x :=
    ContDiffAt.laplacian_add (hφ.const_smul (affineFieldWeight M)) hg
  rw [hdecomp, hadd, InnerProductSpace.laplacian_smul (affineFieldWeight M) hφ, smul_eq_mul,
    laplacian_inner_add_const, add_zero]

/-- The affine field-passthrough map $(\varphi, x) \mapsto \varphi$ ($\alpha = 1$, $\beta = 0$,
$\gamma = 0$), which reproduces any input field $\varphi$ without explicit coordinate weights. -/
def fieldPassthroughMap : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ :=
  mkAffineScalarMap 1 0 0

theorem fieldPassthroughMap_def : fieldPassthroughMap (n := n) = mkAffineScalarMap 1 0 0 := by rfl

@[simp, grind =] theorem fieldPassthroughMap_apply (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    fieldPassthroughMap p = p.1 := by simp [fieldPassthroughMap]

@[simp, grind =] theorem affineFieldWeight_fieldPassthroughMap :
    affineFieldWeight (fieldPassthroughMap (n := n)) = 1 := by simp [fieldPassthroughMap]

@[simp, grind =] theorem affineSpaceWeight_fieldPassthroughMap :
    affineSpaceWeight (fieldPassthroughMap (n := n)) = 0 := by simp [fieldPassthroughMap]

@[simp, grind =] theorem affineConstTerm_fieldPassthroughMap :
    affineConstTerm (fieldPassthroughMap (n := n)) = 0 := by simp [fieldPassthroughMap]

@[simp, grind =] theorem evalWithField_fieldPassthroughMap (VStar : EuclideanSpace ℝ (Fin n) → ℝ) :
    evalWithField fieldPassthroughMap VStar = VStar := by funext x; simp

/-- When a target potential $V^*$ with nonvanishing gradient $\nabla V^*(x_0) \neq 0$ is supplied
directly as the input field $\varphi = V^*$ to `fieldPassthroughMap`, the composite map reproduces
$V^*$ identically yet detached autodifferentiation computes a zero spatial gradient, strictly
disagreeing with the true gradient $\nabla V^*(x_0)$. -/
theorem targetPotential_autodiff_gradient_failure
    {VStar : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hGrad : gradient VStar x₀ ≠ 0) :
    evalWithField fieldPassthroughMap VStar = VStar ∧
      detachedSpatialGrad fieldPassthroughMap VStar x₀ = 0 ∧
      detachedSpatialGrad fieldPassthroughMap VStar x₀ ≠
        gradient (evalWithField fieldPassthroughMap VStar) x₀ :=
  ⟨evalWithField_fieldPassthroughMap VStar, by simp, by simpa using hGrad.symm⟩

/-- Concrete planar harmonic potential $V^*(x_0, x_1) = x_0$ on $\mathbb{R}^2$, modeling a
non-constant electrostatic potential satisfying $\Delta V^* = 0$ with nonzero electric field. -/
def planarHarmonicPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪EuclideanSpace.single 0 1, x⟫_ℝ

theorem planarHarmonicPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicPotential x = ⟪EuclideanSpace.single 0 1, x⟫_ℝ := by rfl

@[simp, grind =] theorem planarHarmonicPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicPotential x = x 0 := by
  simp [planarHarmonicPotential, EuclideanSpace.inner_single_left]

/-- `planarHarmonicPotential` is harmonic everywhere on $\mathbb{R}^2$ and has nonzero gradient at
every point, witnessing all hypotheses of `targetPotential_autodiff_gradient_failure` together with
the electrostatic Laplace equation $\Delta V^* = 0$. -/
theorem planarHarmonicPotential_harmonic_and_autodiff_failure (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ x, Laplacian.laplacian planarHarmonicPotential x = 0) ∧
      gradient planarHarmonicPotential x₀ ≠ 0 ∧
      detachedSpatialGrad fieldPassthroughMap planarHarmonicPotential x₀ = 0 ∧
      detachedSpatialGrad fieldPassthroughMap planarHarmonicPotential x₀ ≠
        gradient (evalWithField fieldPassthroughMap planarHarmonicPotential) x₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hharm : ∀ x, Laplacian.laplacian planarHarmonicPotential x = 0 := fun x ↦ by
    have hfun : planarHarmonicPotential = fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ + 0 := by
      funext y; exact (add_zero (⟪e₀, y⟫_ℝ)).symm
    rw [hfun, laplacian_inner_add_const]
  have hgrad_eq : gradient planarHarmonicPotential x₀ = e₀ := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hf : HasFDerivAt planarHarmonicPotential (innerSL ℝ e₀) x₀ := (innerSL ℝ e₀).hasFDerivAt
    rw [inner_gradient_left, hf.fderiv, innerSL_apply_apply]
  have hgrad_ne : gradient planarHarmonicPotential x₀ ≠ 0 := by
    rw [hgrad_eq]; intro h0
    have h1 : e₀ 0 = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  obtain ⟨_, hdet0, hdet_ne⟩ := targetPotential_autodiff_gradient_failure hgrad_ne
  exact ⟨hharm, hgrad_ne, hdet0, hdet_ne⟩

end EuclideanAffine

end AffineAutodiffBias

/-! ### 4. Differentiable Numerical Kernels and Reverse-Mode Backpropagation -/

section NumericalKernels

section NormedSpaces

variable {Θ U_h W_h : Type*}
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup U_h] [NormedSpace ℝ U_h]
  [NormedAddCommGroup W_h] [NormedSpace ℝ W_h]

/-- Any continuous linear numerical operator $G_h : U_h \to_L W_h$ (such as a finite-element
gradient or quadrature operator) is Fréchet-differentiable at every predicted field
$\hat{u} \in U_h$ with constant derivative $G_h$. -/
theorem hasFDerivAt_numericalKernel (G_h : U_h →L[ℝ] W_h) (uHat : U_h) :
    HasFDerivAt G_h G_h uHat :=
  G_h.hasFDerivAt

/-- The Fréchet derivative $\frac{\partial (G_h \hat{u})}{\partial \hat{u}}$ of a continuous linear
numerical operator $G_h : U_h \to_L W_h$ equals $G_h$ at every $\hat{u} \in U_h$. -/
theorem fderiv_numericalKernel (G_h : U_h →L[ℝ] W_h) (uHat : U_h) :
    fderiv ℝ G_h uHat = G_h :=
  G_h.fderiv

/-- Composite Fréchet derivative of $\theta \mapsto \ell(G_h(M_\theta))$ through a parameterized
predictor $M_{\mathrm{Param}} : \Theta \to U_h$, continuous linear numerical operator
$G_h : U_h \to_L W_h$, and scalar loss $\ell : W_h \to \mathbb{R}$ on arbitrary real normed
spaces. -/
theorem hasFDerivAt_loss_comp_numericalKernel
    {MParam : Θ → U_h} {dM : Θ →L[ℝ] U_h} {θ : Θ}
    (G_h : U_h →L[ℝ] W_h) {loss : W_h → ℝ} {dLoss : StrongDual ℝ W_h}
    (hM : HasFDerivAt MParam dM θ)
    (hLoss : HasFDerivAt loss dLoss (G_h (MParam θ))) :
    HasFDerivAt (fun θ' ↦ loss (G_h (MParam θ'))) ((dLoss.comp G_h).comp dM) θ :=
  hLoss.comp θ ((hasFDerivAt_numericalKernel G_h (MParam θ)).comp θ hM)

end NormedSpaces

section HilbertVJP

variable {Θ U_h W_h : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup U_h] [InnerProductSpace ℝ U_h] [CompleteSpace U_h]
  [NormedAddCommGroup W_h] [InnerProductSpace ℝ W_h] [CompleteSpace W_h]

/-- Custom reverse-mode backpropagation (vector-Jacobian product) through a continuous linear
numerical kernel $G_h : U_h \to_L W_h$ between real Hilbert spaces: if $M_{\mathrm{Param}}$ has
Fréchet derivative $dM$ at $\theta$ and $\ell$ has gradient $g_\ell$ at
$G_h(M_{\mathrm{Param}}(\theta))$, then $\theta \mapsto \ell(G_h(M_{\mathrm{Param}}(\theta)))$ has
gradient $dM^* (G_h^* g_\ell)$ at $\theta$. -/
theorem hasGradientAt_loss_comp_numericalKernel
    {MParam : Θ → U_h} {dM : Θ →L[ℝ] U_h} {θ : Θ}
    (G_h : U_h →L[ℝ] W_h) {loss : W_h → ℝ} {gLoss : W_h}
    (hM : HasFDerivAt MParam dM θ)
    (hLoss : HasGradientAt loss gLoss (G_h (MParam θ))) :
    HasGradientAt (fun θ' ↦ loss (G_h (MParam θ'))) (dM.adjoint (G_h.adjoint gLoss)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hLoss ⊢
  refine (hasFDerivAt_loss_comp_numericalKernel G_h hM hLoss).congr_fderiv ?_
  ext δθ
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Gradient identity for backpropagation through a continuous linear numerical kernel
$G_h : U_h \to_L W_h$ on real Hilbert spaces. -/
theorem gradient_loss_comp_numericalKernel
    {MParam : Θ → U_h} {dM : Θ →L[ℝ] U_h} {θ : Θ}
    (G_h : U_h →L[ℝ] W_h) {loss : W_h → ℝ}
    (hM : HasFDerivAt MParam dM θ)
    (hLoss : DifferentiableAt ℝ loss (G_h (MParam θ))) :
    gradient (fun θ' ↦ loss (G_h (MParam θ'))) θ =
      dM.adjoint (G_h.adjoint (gradient loss (G_h (MParam θ)))) :=
  (hasGradientAt_loss_comp_numericalKernel G_h hM hLoss.hasGradientAt).gradient

end HilbertVJP

/-! ### 5. Finite-Element Matrix Kernel Specialization and Mesh Gradient Exactness -/

section MatrixKernels

variable {Nv Nw : ℕ}

/-- Finite-element matrix numerical operator $K : \mathbb{R}^{N_v} \to_L \mathbb{R}^{N_w}$ promoted
from `Matrix.toEuclideanLin K` to a continuous linear map between Euclidean nodal/quadrature
spaces. -/
def matrixNumericalKernel (K : Matrix (Fin Nw) (Fin Nv) ℝ) :
    EuclideanSpace ℝ (Fin Nv) →L[ℝ] EuclideanSpace ℝ (Fin Nw) :=
  (Matrix.toEuclideanLin K).toContinuousLinearMap

theorem matrixNumericalKernel_def (K : Matrix (Fin Nw) (Fin Nv) ℝ) :
    matrixNumericalKernel K = (Matrix.toEuclideanLin K).toContinuousLinearMap := by rfl

@[simp, grind =] theorem matrixNumericalKernel_apply (K : Matrix (Fin Nw) (Fin Nv) ℝ)
    (u : EuclideanSpace ℝ (Fin Nv)) :
    matrixNumericalKernel K u = Matrix.toEuclideanLin K u := by rfl

/-- Coordinate expansion of `matrixNumericalKernel K` as a matrix-vector sum. -/
theorem matrixNumericalKernel_apply_coord (K : Matrix (Fin Nw) (Fin Nv) ℝ)
    (u : EuclideanSpace ℝ (Fin Nv)) (i : Fin Nw) :
    matrixNumericalKernel K u i = ∑ j : Fin Nv, K i j * u j := by
  simp [matrixNumericalKernel, Matrix.mulVec, dotProduct]

@[simp, grind =] theorem matrixNumericalKernel_zero :
    matrixNumericalKernel (0 : Matrix (Fin Nw) (Fin Nv) ℝ) = 0 := by simp [matrixNumericalKernel]

@[simp, grind =] theorem matrixNumericalKernel_add (K₁ K₂ : Matrix (Fin Nw) (Fin Nv) ℝ) :
    matrixNumericalKernel (K₁ + K₂) = matrixNumericalKernel K₁ + matrixNumericalKernel K₂ := by
  simp [matrixNumericalKernel]

@[simp, grind =] theorem matrixNumericalKernel_smul (c : ℝ) (K : Matrix (Fin Nw) (Fin Nv) ℝ) :
    matrixNumericalKernel (c • K) = c • matrixNumericalKernel K := by simp [matrixNumericalKernel]

/-- The Hilbert-space adjoint of a finite-element matrix numerical kernel `matrixNumericalKernel K`
is the numerical kernel of the transposed matrix $K^\top$. -/
@[simp, grind =] theorem adjoint_matrixNumericalKernel (K : Matrix (Fin Nw) (Fin Nv) ℝ) :
    (matrixNumericalKernel K).adjoint = matrixNumericalKernel Kᵀ := by
  rw [matrixNumericalKernel_def, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    matrixNumericalKernel_def]

/-- Reverse-mode backpropagation through a matrix numerical kernel `matrixNumericalKernel K`
multiplies the upstream loss gradient $g_\ell \in \mathbb{R}^{N_w}$ by $K^\top$ before applying
$dM^*$. -/
theorem hasGradientAt_loss_comp_matrixNumericalKernel
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {MParam : Θ → EuclideanSpace ℝ (Fin Nv)} {dM : Θ →L[ℝ] EuclideanSpace ℝ (Fin Nv)} {θ : Θ}
    (K : Matrix (Fin Nw) (Fin Nv) ℝ) {loss : EuclideanSpace ℝ (Fin Nw) → ℝ}
    {gLoss : EuclideanSpace ℝ (Fin Nw)}
    (hM : HasFDerivAt MParam dM θ)
    (hLoss : HasGradientAt loss gLoss (matrixNumericalKernel K (MParam θ))) :
    HasGradientAt (fun θ' ↦ loss (matrixNumericalKernel K (MParam θ')))
      (dM.adjoint (matrixNumericalKernel Kᵀ gLoss)) θ := by
  simpa only [adjoint_matrixNumericalKernel] using
    hasGradientAt_loss_comp_numericalKernel (matrixNumericalKernel K) hM hLoss

end MatrixKernels

section MeshGradientExactness

/-- Nodal sampling operator evaluating a scalar field $u : E \to \mathbb{R}$ at mesh node positions
$p : \mathrm{Fin}\;N_v \to E$ to form a nodal vector in $\mathbb{R}^{N_v}$. -/
def sampleNodes {E : Type*} {Nv : ℕ} (p : Fin Nv → E) (u : E → ℝ) : EuclideanSpace ℝ (Fin Nv) :=
  WithLp.toLp 2 fun i ↦ u (p i)

theorem sampleNodes_def {E : Type*} {Nv : ℕ} (p : Fin Nv → E) (u : E → ℝ) :
    sampleNodes p u = WithLp.toLp 2 fun i ↦ u (p i) := by rfl

@[simp, grind =] theorem sampleNodes_apply {E : Type*} {Nv : ℕ} (p : Fin Nv → E) (u : E → ℝ)
    (i : Fin Nv) : sampleNodes p u i = u (p i) := by rfl

@[simp, grind =] theorem sampleNodes_zero {E : Type*} {Nv : ℕ} (p : Fin Nv → E) :
    sampleNodes p (0 : E → ℝ) = 0 := by ext i; simp

/-- `sampleNodes` preserves pointwise addition of scalar fields. -/
theorem sampleNodes_add {E : Type*} {Nv : ℕ} (p : Fin Nv → E) (u₁ u₂ : E → ℝ) :
    sampleNodes p (fun x ↦ u₁ x + u₂ x) = sampleNodes p u₁ + sampleNodes p u₂ := by ext i; simp

/-- Any continuous linear mesh gradient operator $G_h : \mathbb{R}^{N_v} \to_L (\mathrm{Fin}\;N_v
\to \mathbb{R}^n)$ that vanishes on sampled constants and reproduces the constant gradient of every
sampled linear form recovers the exact physical gradient $\alpha g + \beta$ of $x \mapsto
M(\varphi(x), x)$ for every affine scalar model $M$ and affine input field
$\varphi(x) = \langle g, x \rangle_{\mathbb{R}} + c_0$, whereas detached autodifferentiation misses
the field contribution $\alpha g$. -/
theorem numericalGradKernel_evalWithField_affine {n Nv : ℕ}
    (p : Fin Nv → EuclideanSpace ℝ (Fin n))
    (G_h : EuclideanSpace ℝ (Fin Nv) →L[ℝ] (Fin Nv → EuclideanSpace ℝ (Fin n)))
    (hConst : ∀ c : ℝ, G_h (sampleNodes p fun _ ↦ c) = 0)
    (hLin : ∀ w : EuclideanSpace ℝ (Fin n),
      G_h (sampleNodes p fun x ↦ ⟪w, x⟫_ℝ) = fun _ ↦ w)
    (M : (ℝ × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] ℝ) (g : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪g, x⟫_ℝ + c₀
    G_h (sampleNodes p (evalWithField M φ)) =
        (fun _ ↦ affineFieldWeight M • g + affineSpaceWeight M) ∧
      (∀ i : Fin Nv,
        G_h (sampleNodes p (evalWithField M φ)) i = gradient (evalWithField M φ) (p i)) ∧
      (∀ i : Fin Nv,
        G_h (sampleNodes p (evalWithField M φ)) i - detachedSpatialGrad M φ (p i) =
          affineFieldWeight M • g) := by
  intro φ
  have hdecomp : sampleNodes p (evalWithField M φ) =
      sampleNodes p (fun x ↦ ⟪affineFieldWeight M • g + affineSpaceWeight M, x⟫_ℝ) +
        sampleNodes p (fun _ ↦ affineFieldWeight M * c₀ + affineConstTerm M) := by
    rw [← sampleNodes_add]; congr 1; funext x
    simp only [evalWithField_apply, affineScalarMap_apply_eq, φ, inner_add_left, inner_smul_left,
      conj_trivial]
    ring
  have hGh : G_h (sampleNodes p (evalWithField M φ)) =
      fun _ ↦ affineFieldWeight M • g + affineSpaceWeight M := by
    rw [hdecomp, map_add, hLin, hConst, add_zero]
  have hφ_diff : ∀ x, HasFDerivAt φ (innerSL ℝ g) x := fun x ↦
    (innerSL ℝ g).hasFDerivAt.add_const c₀
  have hφ_grad : ∀ x, gradient φ x = g := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hφ_diff x).fderiv, innerSL_apply_apply]
  refine ⟨hGh, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [congrFun hGh i, gradient_evalWithField_affine M (hφ_diff (p i)).differentiableAt, hφ_grad]
  · rw [congrFun hGh i, detachedSpatialGrad_affine, add_sub_cancel_right]

/-- Vertices of the standard $n$-simplex in $\mathbb{R}^n$ ($N_v = n + 1$): node $0$ is the origin
and node $k + 1$ is the $k$-th canonical basis vector $b_k$. -/
def simplexNodes (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  Fin.cases 0 (fun k ↦ EuclideanSpace.single k 1) j

@[simp, grind =] theorem simplexNodes_zero (n : ℕ) : simplexNodes n 0 = 0 := by rfl

@[simp, grind =] theorem simplexNodes_succ (n : ℕ) (k : Fin n) :
    simplexNodes n k.succ = EuclideanSpace.single k 1 := by rfl

/-- Concrete $P_1$ finite-element gradient matrix $B \in \mathbb{R}^{n \times (n+1)}$ on the
standard $n$-simplex, mapping nodal values $\hat{u} = (\hat{u}_0, \dots, \hat{u}_n)$ to the
element gradient vector $(\hat{u}_{k+1} - \hat{u}_0)_{k=0}^{n-1}$. -/
def simplexGradMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j ↦ if j = k.succ then 1 else if j = 0 then -1 else 0

/-- Column-$0$ entries of `simplexGradMatrix n` equal $-1$. -/
theorem simplexGradMatrix_apply_zero (n : ℕ) (k : Fin n) :
    simplexGradMatrix n k 0 = -1 := by
  simp [simplexGradMatrix, (Fin.succ_ne_zero k).symm]

/-- Column-$(m + 1)$ entries of `simplexGradMatrix n` form the $n \times n$ identity matrix. -/
theorem simplexGradMatrix_apply_succ (n : ℕ) (k m : Fin n) :
    simplexGradMatrix n k m.succ = if m = k then 1 else 0 := by
  simp [simplexGradMatrix, Fin.succ_ne_zero]

/-- Nodal mesh gradient operator on the $n$-simplex constructed from `matrixNumericalKernel
(simplexGradMatrix n)` broadcast across all $n + 1$ simplex nodes. -/
def simplexMeshGradKernel (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :=
  (ContinuousLinearMap.pi fun _ : Fin (n + 1) ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    |>.comp (matrixNumericalKernel (simplexGradMatrix n))

@[simp, grind =] theorem simplexMeshGradKernel_apply (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    simplexMeshGradKernel n u i = matrixNumericalKernel (simplexGradMatrix n) u := by rfl

private lemma matrixNumericalKernel_simplexGradMatrix_apply (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin n) :
    matrixNumericalKernel (simplexGradMatrix n) u k = u k.succ - u 0 := by
  rw [matrixNumericalKernel_apply_coord, Fin.sum_univ_succ, simplexGradMatrix_apply_zero]
  have hsum : ∑ m : Fin n, simplexGradMatrix n k m.succ * u m.succ = u k.succ := by
    simp [simplexGradMatrix_apply_succ]
  rw [hsum]; ring

/-- `simplexMeshGradKernel n` vanishes on all sampled constant fields in every spatial dimension
$n$. -/
theorem simplexMeshGradKernel_const (n : ℕ) (c : ℝ) :
    simplexMeshGradKernel n (sampleNodes (simplexNodes n) fun _ ↦ c) = 0 := by
  ext i k
  rw [simplexMeshGradKernel_apply, matrixNumericalKernel_simplexGradMatrix_apply]
  simp

/-- `simplexMeshGradKernel n` reproduces the exact gradient vector $w$ of every sampled linear form
$x \mapsto \langle w, x \rangle_{\mathbb{R}}$ in every spatial dimension $n$, instantiating both
hypotheses of `numericalGradKernel_evalWithField_affine` via a concrete finite-element matrix
kernel. -/
theorem simplexMeshGradKernel_inner (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    simplexMeshGradKernel n (sampleNodes (simplexNodes n) fun x ↦ ⟪w, x⟫_ℝ) = fun _ ↦ w := by
  ext i k
  rw [simplexMeshGradKernel_apply, matrixNumericalKernel_simplexGradMatrix_apply]
  simp [EuclideanSpace.inner_single_right]

end MeshGradientExactness

end NumericalKernels

end Papers.arxiv_2410_02819

end
