module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v1, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Symmetric Coordinates, Differential Chain Rules, and Directional Hessians

This module formalizes the center-of-mass and relative coordinate transformation
$(\mathbf{r}, \mathbf{r}') \leftrightarrow (\mathbf{R}, \mathbf{s})$ on $\mathbb{R}^d$, its
particle-exchange, translation, and orthogonal symmetries, the exact gradient, Laplacian, and
radial chain rules, and the directional second-derivative (`directionalHessian`) identities for
`arXiv:2402.02206v1` under standard Lean axioms.

## Main declarations

* `symmCenter`, `symmRel`, `leftEndpoint`, `rightEndpoint`, `symmCoordEquiv`, `symmCenter_comm`,
  `symmRel_swap`, `norm_symmRel_comm`, `symmCenter_add_const`, `symmRel_add_const`,
  `symmCenter_map`, `symmRel_map`, `norm_symmRel_map`: symmetric coordinate linear equivalence and
  Euclidean symmetries.
* `gradient_comp_symmCoord_left`, `gradient_comp_symmCoord_right`, `laplacian_comp_symmCoord_left`,
  `gradient_leftEndpoint_center`, `gradient_leftEndpoint_rel`, `laplacian_leftEndpoint_center`,
  `laplacian_leftEndpoint_rel`, `hasGradientAt_comp_norm`, `gradient_comp_norm`,
  `hasFDerivAt_comp_norm`, `fderiv_comp_norm`: symmetric-coordinate and radial chain rules.
* `directionalHessian`, `inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo`,
  `inner_gradient_inner_gradient_const_eq_directionalHessian`,
  `sum_directionalHessian_single_eq_laplacian`,
  `inner_gradient_inner_gradient_unit_sub_eq_directionalHessian`,
  `inner_gradient_inner_gradient_sub_eq`,
  `exists_contDiff_inner_gradient_sub_ne_directionalHessian`:
  directional second derivatives and unit-relative-vector Hessian identity.

## Source correspondence

* `\label{symmCoord}` (`section_Introduction.tex:29`, `section_KODM.tex:62`): `symmCenter`,
  `symmRel`, `leftEndpoint`, `rightEndpoint`, `symmCoordEquiv`.
* `\label{gradrA}`, `\label{gradS}` (`section_AppendixA.tex:91-93`):
  `gradient_comp_symmCoord_left`, `gradient_comp_symmCoord_right`, `laplacian_comp_symmCoord_left`,
  `gradient_comp_norm`, `hasFDerivAt_comp_norm`, `fderiv_comp_norm`.
* `\label{A2term}` (`section_KODM.tex:12`, `section_AppendixA.tex:51`): `directionalHessian`,
  `inner_gradient_inner_gradient_unit_sub_eq_directionalHessian`,
  `inner_gradient_inner_gradient_sub_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Symmetric Coordinates -/

section SymmetricCoordinates

/-- Center-of-mass coordinate $\mathbf{R} = (\mathbf{r} + \mathbf{r}') / 2$ in $\mathbb{R}^d$. -/
def symmCenter {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (r + r')

/-- Vector-level unfolding of `symmCenter`. -/
theorem symmCenter_def {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    symmCenter r r' = (1 / 2 : ℝ) • (r + r') := by rfl

@[simp, grind =] theorem symmCenter_apply {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    symmCenter r r' i = (1 / 2 : ℝ) * (r i + r' i) := by simp [symmCenter]; ring

/-- Relative coordinate $\mathbf{s} = \mathbf{r} - \mathbf{r}'$ in $\mathbb{R}^d$. -/
def symmRel {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := r - r'

/-- Vector-level unfolding of `symmRel`. -/
theorem symmRel_def {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) : symmRel r r' = r - r' := by rfl

@[simp, grind =] theorem symmRel_apply {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    symmRel r r' i = r i - r' i := by rfl

/-- Left endpoint $\mathbf{r} = \mathbf{R} + \frac{1}{2}\mathbf{s}$ in $\mathbb{R}^d$. -/
def leftEndpoint {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  R + (1 / 2 : ℝ) • s

/-- Vector-level unfolding of `leftEndpoint`. -/
theorem leftEndpoint_def {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    leftEndpoint R s = R + (1 / 2 : ℝ) • s := by rfl

@[simp, grind =] theorem leftEndpoint_apply {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    leftEndpoint R s i = R i + (1 / 2 : ℝ) * s i := by simp [leftEndpoint]

/-- Right endpoint $\mathbf{r}' = \mathbf{R} - \frac{1}{2}\mathbf{s}$ in $\mathbb{R}^d$. -/
def rightEndpoint {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  R - (1 / 2 : ℝ) • s

/-- Vector-level unfolding of `rightEndpoint`. -/
theorem rightEndpoint_def {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    rightEndpoint R s = R - (1 / 2 : ℝ) • s := by rfl

@[simp, grind =] theorem rightEndpoint_apply {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    rightEndpoint R s i = R i - (1 / 2 : ℝ) * s i := by simp [rightEndpoint]

@[simp, grind =] theorem leftEndpoint_zero_right {d : ℕ} (R : EuclideanSpace ℝ (Fin d)) :
    leftEndpoint R 0 = R := by ext i; simp

@[simp, grind =] theorem rightEndpoint_zero_right {d : ℕ} (R : EuclideanSpace ℝ (Fin d)) :
    rightEndpoint R 0 = R := by ext i; simp

@[simp, grind =] theorem symmCenter_self {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    symmCenter r r = r := by ext i; simp; ring

@[simp, grind =] theorem symmRel_self {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    symmRel r r = 0 := by ext i; simp

@[simp, grind =] theorem leftEndpoint_symmCenter_symmRel {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    leftEndpoint (symmCenter r r') (symmRel r r') = r := by ext i; simp; ring

@[simp, grind =]
theorem rightEndpoint_symmCenter_symmRel {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    rightEndpoint (symmCenter r r') (symmRel r r') = r' := by ext i; simp; ring

@[simp, grind =]
theorem symmCenter_leftEndpoint_rightEndpoint {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    symmCenter (leftEndpoint R s) (rightEndpoint R s) = R := by ext i; simp; ring

@[simp, grind =]
theorem symmRel_leftEndpoint_rightEndpoint {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    symmRel (leftEndpoint R s) (rightEndpoint R s) = s := by ext i; simp; ring

/-- Continuous linear equivalence $(\mathbf{r}, \mathbf{r}') \mapsto (\mathbf{R}, \mathbf{s})$
between Cartesian and symmetric coordinates on $\mathbb{R}^d \times \mathbb{R}^d$. -/
def symmCoordEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  let E := EuclideanSpace ℝ (Fin d)
  ContinuousLinearEquiv.equivOfInverse
    (((1 / 2 : ℝ) • (fst ℝ E E + snd ℝ E E)).prod (fst ℝ E E - snd ℝ E E))
    ((fst ℝ E E + (1 / 2 : ℝ) • snd ℝ E E).prod (fst ℝ E E - (1 / 2 : ℝ) • snd ℝ E E))
    (fun p ↦ Prod.ext (leftEndpoint_symmCenter_symmRel p.1 p.2)
      (rightEndpoint_symmCenter_symmRel p.1 p.2))
    (fun q ↦ Prod.ext (symmCenter_leftEndpoint_rightEndpoint q.1 q.2)
      (symmRel_leftEndpoint_rightEndpoint q.1 q.2))

@[simp, grind =] theorem symmCoordEquiv_apply (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symmCoordEquiv d p = (symmCenter p.1 p.2, symmRel p.1 p.2) := by rfl

@[simp, grind =] theorem symmCoordEquiv_symm_apply (d : ℕ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (symmCoordEquiv d).symm q = (leftEndpoint q.1 q.2, rightEndpoint q.1 q.2) := by rfl

/-- Center-of-mass coordinates are symmetric under particle exchange
$(\mathbf{r}, \mathbf{r}') \mapsto (\mathbf{r}', \mathbf{r})$. -/
theorem symmCenter_comm {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    symmCenter r r' = symmCenter r' r := by ext i; simp [add_comm]

/-- Relative coordinates are antisymmetric under particle exchange
$(\mathbf{r}, \mathbf{r}') \mapsto (\mathbf{r}', \mathbf{r})$. -/
theorem symmRel_swap {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    symmRel r' r = -symmRel r r' := by ext i; simp

/-- The interparticle distance $\|\mathbf{s}\| = \|\mathbf{r} - \mathbf{r}'\|$ is invariant under
particle exchange. -/
theorem norm_symmRel_comm {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    ‖symmRel r r'‖ = ‖symmRel r' r‖ := by
  rw [symmRel_def, symmRel_def, norm_sub_rev]

/-- Reversing the relative vector maps `leftEndpoint` to `rightEndpoint`. -/
theorem leftEndpoint_neg {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    leftEndpoint R (-s) = rightEndpoint R s := by ext i; simp; ring

/-- Reversing the relative vector maps `rightEndpoint` to `leftEndpoint`. -/
theorem rightEndpoint_neg {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    rightEndpoint R (-s) = leftEndpoint R s := by ext i; simp

/-- Simultaneous translation of both particles translates the center of mass by the same vector. -/
theorem symmCenter_add_const {d : ℕ} (r r' a : EuclideanSpace ℝ (Fin d)) :
    symmCenter (r + a) (r' + a) = symmCenter r r' + a := by ext i; simp; ring

/-- Simultaneous translation of both particles leaves the relative vector invariant. -/
theorem symmRel_add_const {d : ℕ} (r r' a : EuclideanSpace ℝ (Fin d)) :
    symmRel (r + a) (r' + a) = symmRel r r' := by ext i; simp

/-- Orthogonal transformations (linear isometry equivalences) commute with `symmCenter`. -/
theorem symmCenter_map {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r r' : EuclideanSpace ℝ (Fin d)) :
    symmCenter (O r) (O r') = O (symmCenter r r') := by
  rw [symmCenter_def, symmCenter_def, map_smul, map_add]

/-- Orthogonal transformations (linear isometry equivalences) commute with `symmRel`. -/
theorem symmRel_map {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r r' : EuclideanSpace ℝ (Fin d)) :
    symmRel (O r) (O r') = O (symmRel r r') := by
  rw [symmRel_def, symmRel_def, map_sub]

/-- Orthogonal transformations preserve the relative distance $\|\mathbf{r} - \mathbf{r}'\|$. -/
theorem norm_symmRel_map {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r r' : EuclideanSpace ℝ (Fin d)) :
    ‖symmRel (O r) (O r')‖ = ‖symmRel r r'‖ := by
  rw [symmRel_map, LinearIsometryEquiv.norm_map]

end SymmetricCoordinates

/-! ### 2. Symmetric-Coordinate and Radial Chain Rules -/

section ChainRules

private lemma hasFDerivAt_symmCenter_left {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ symmCenter x r')
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) r := by
  simp_rw [symmCenter_def]
  exact ((hasFDerivAt_id (𝕜 := ℝ) r).add_const r').const_smul (1 / 2 : ℝ)

private lemma hasFDerivAt_symmCenter_right {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' ↦ symmCenter r x')
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) r' := by
  simp_rw [symmCenter_def]
  exact ((hasFDerivAt_id (𝕜 := ℝ) r').const_add r).const_smul (1 / 2 : ℝ)

private lemma hasFDerivAt_symmRel_left {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ symmRel x r')
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) r := by
  simpa [symmRel_def] using (hasFDerivAt_id (𝕜 := ℝ) r).sub_const r'

private lemma hasFDerivAt_symmRel_right {d : ℕ} (r r' : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' ↦ symmRel r x')
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) r' := by
  simpa [symmRel_def] using (hasFDerivAt_id (𝕜 := ℝ) r').const_sub r

/-- Fréchet derivative of `R' ↦ leftEndpoint R' s` with respect to the center of mass `R'`. -/
theorem hasFDerivAt_leftEndpoint_center {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun R' ↦ leftEndpoint R' s)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) R := by
  simpa [leftEndpoint_def] using (hasFDerivAt_id (𝕜 := ℝ) R).add_const ((1 / 2 : ℝ) • s)

/-- Fréchet derivative of `s' ↦ leftEndpoint R s'` with respect to the relative vector `s'`. -/
theorem hasFDerivAt_leftEndpoint_rel {d : ℕ} (R s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun s' ↦ leftEndpoint R s')
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) s := by
  simpa [leftEndpoint_def] using ((hasFDerivAt_id (𝕜 := ℝ) s).const_smul (1 / 2 : ℝ)).const_add R

/-- Gradient chain rule $\nabla_{\mathbf{r}} = \frac{1}{2}\nabla_{\mathbf{R}} + \nabla_{\mathbf{s}}$
for a function $F(\mathbf{R}, \mathbf{s})$ composed with symmetric coordinates in the first particle
argument $\mathbf{r}$. -/
theorem gradient_comp_symmCoord_left {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {r r' : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F (symmCenter r r', symmRel r r')) :
    ∇ (fun x ↦ F (symmCenter x r', symmRel x r')) r =
      (1 / 2 : ℝ) • ∇ (fun R ↦ F (R, symmRel r r')) (symmCenter r r') +
        ∇ (fun s ↦ F (symmCenter r r', s)) (symmRel r r') := by
  let R₀ := symmCenter r r'
  let s₀ := symmRel r r'
  have hcomp : HasFDerivAt (fun x ↦ F (symmCenter x r', symmRel x r'))
      ((fderiv ℝ F (R₀, s₀)).comp
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) r :=
    hF.hasFDerivAt.comp r
      ((hasFDerivAt_symmCenter_left r r').prodMk (hasFDerivAt_symmRel_left r r'))
  have hR : HasFDerivAt (fun R ↦ F (R, s₀))
      ((fderiv ℝ F (R₀, s₀)).comp (inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
      R₀ :=
    hF.hasFDerivAt.comp R₀ ((hasFDerivAt_id R₀).prodMk (hasFDerivAt_const s₀ R₀))
  have hs : HasFDerivAt (fun s ↦ F (R₀, s))
      ((fderiv ℝ F (R₀, s₀)).comp (inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
      s₀ :=
    hF.hasFDerivAt.comp s₀ ((hasFDerivAt_const R₀ s₀).prodMk (hasFDerivAt_id s₀))
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hcomp.fderiv, inner_add_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left, hR.fderiv, hs.fderiv]
  simp only [comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
  rw [← smul_eq_mul, ← (fderiv ℝ F (R₀, s₀)).map_smul, ← (fderiv ℝ F (R₀, s₀)).map_add]
  congr 1; ext <;> simp

/-- Gradient chain rule
$\nabla_{\mathbf{r}'} = \frac{1}{2}\nabla_{\mathbf{R}} - \nabla_{\mathbf{s}}$ for
$F(\mathbf{R}, \mathbf{s})$ composed with symmetric coordinates in $\mathbf{r}'$. -/
theorem gradient_comp_symmCoord_right {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {r r' : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F (symmCenter r r', symmRel r r')) :
    ∇ (fun x' ↦ F (symmCenter r x', symmRel r x')) r' =
      (1 / 2 : ℝ) • ∇ (fun R ↦ F (R, symmRel r r')) (symmCenter r r') -
        ∇ (fun s ↦ F (symmCenter r r', s)) (symmRel r r') := by
  let R₀ := symmCenter r r'
  let s₀ := symmRel r r'
  have hcomp : HasFDerivAt (fun x' ↦ F (symmCenter r x', symmRel r x'))
      ((fderiv ℝ F (R₀, s₀)).comp
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) r' :=
    hF.hasFDerivAt.comp r'
      ((hasFDerivAt_symmCenter_right r r').prodMk (hasFDerivAt_symmRel_right r r'))
  have hR : HasFDerivAt (fun R ↦ F (R, s₀))
      ((fderiv ℝ F (R₀, s₀)).comp (inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
      R₀ :=
    hF.hasFDerivAt.comp R₀ ((hasFDerivAt_id R₀).prodMk (hasFDerivAt_const s₀ R₀))
  have hs : HasFDerivAt (fun s ↦ F (R₀, s))
      ((fderiv ℝ F (R₀, s₀)).comp (inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
      s₀ :=
    hF.hasFDerivAt.comp s₀ ((hasFDerivAt_const R₀ s₀).prodMk (hasFDerivAt_id s₀))
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hcomp.fderiv, inner_sub_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left, hR.fderiv, hs.fderiv]
  simp only [comp_apply, ContinuousLinearMap.prod_apply, smul_apply, neg_apply]
  rw [← smul_eq_mul, ← (fderiv ℝ F (R₀, s₀)).map_smul, ← (fderiv ℝ F (R₀, s₀)).map_sub]
  congr 1; ext <;> simp

/-- Second-order Laplacian chain rule
$\Delta_{\mathbf{r}} = \frac{1}{4}\Delta_{\mathbf{R}} + \Delta_{\mathbf{s}} +
\nabla_{\mathbf{R}} \cdot \nabla_{\mathbf{s}}$ for a $C^2$ function $F(\mathbf{R}, \mathbf{s})$
composed with symmetric coordinates in $\mathbf{r}$. -/
theorem laplacian_comp_symmCoord_left {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {r r' : EuclideanSpace ℝ (Fin d)}
    (hF : ContDiffAt ℝ 2 F (symmCenter r r', symmRel r r')) :
    Δ (fun x ↦ F (symmCenter x r', symmRel x r')) r =
      (1 / 4 : ℝ) * Δ (fun R ↦ F (R, symmRel r r')) (symmCenter r r') +
        Δ (fun s ↦ F (symmCenter r r', s)) (symmRel r r') +
        ∑ i : Fin d,
          ⟪∇ (fun R ↦ ⟪∇ (fun s ↦ F (R, s)) (symmRel r r'), EuclideanSpace.single i 1⟫_ℝ)
              (symmCenter r r'),
            EuclideanSpace.single i 1⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin d)
  let R₀ := symmCenter r r'
  let s₀ := symmRel r r'
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsymm : IsSymmSndFDerivAt ℝ F (R₀, s₀) := hF.isSymmSndFDerivAt (by simp)
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (R₀, s₀) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hF_ev : ∀ᶠ p in 𝓝 (R₀, s₀), DifferentiableAt ℝ F p :=
    (hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  let L : E →L[ℝ] E × E :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  have hφ_cont : Continuous (fun x : E ↦ (symmCenter x r', symmRel x r')) :=
    ((continuous_id.add continuous_const).const_smul (1 / 2 : ℝ)).prodMk
      (continuous_id.sub continuous_const)
  have hcomp_fderiv : fderiv ℝ (fun x ↦ F (symmCenter x r', symmRel x r')) =ᶠ[𝓝 r]
      fun x ↦ (fderiv ℝ F (symmCenter x r', symmRel x r')).comp L := by
    filter_upwards [hφ_cont.continuousAt.eventually hF_ev] with x hx
    exact (hx.hasFDerivAt.comp x
      ((hasFDerivAt_symmCenter_left x r').prodMk (hasFDerivAt_symmRel_left x r'))).fderiv
  have hR_cont : Continuous (fun R : E ↦ (R, s₀)) := continuous_id.prodMk continuous_const
  have hR_fderiv : fderiv ℝ (fun R ↦ F (R, s₀)) =ᶠ[𝓝 R₀]
      fun R ↦ (fderiv ℝ F (R, s₀)).comp (inl ℝ E E) := by
    filter_upwards [hR_cont.continuousAt.eventually hF_ev] with R hR
    exact (hR.hasFDerivAt.comp R ((hasFDerivAt_id R).prodMk (hasFDerivAt_const s₀ R))).fderiv
  have hs_cont : Continuous (fun s : E ↦ (R₀, s)) := continuous_const.prodMk continuous_id
  have hs_fderiv : fderiv ℝ (fun s ↦ F (R₀, s)) =ᶠ[𝓝 s₀]
      fun s ↦ (fderiv ℝ F (R₀, s)).comp (inr ℝ E E) := by
    filter_upwards [hs_cont.continuousAt.eventually hF_ev] with s hs
    exact (hs.hasFDerivAt.comp s ((hasFDerivAt_const R₀ s).prodMk (hasFDerivAt_id s))).fderiv
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) r,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) R₀,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) s₀,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : E := b i
  have he : EuclideanSpace.single i (1 : ℝ) = e := by simp [e, b]
  rw [he]
  have hDF_comp : HasFDerivAt (fun x ↦ fderiv ℝ F (symmCenter x r', symmRel x r'))
      ((fderiv ℝ (fderiv ℝ F) (R₀, s₀)).comp L) r :=
    hDF_diff.hasFDerivAt.comp r
      ((hasFDerivAt_symmCenter_left r r').prodMk (hasFDerivAt_symmRel_left r r'))
  have h1 : iteratedFDeriv ℝ 2 (fun x ↦ F (symmCenter x r', symmRel x r')) r ![e, e] =
      fderiv ℝ (fderiv ℝ F) (R₀, s₀) ((1 / 2 : ℝ) • e, e) ((1 / 2 : ℝ) • e, e) := by
    rw [iteratedFDeriv_two_apply, hcomp_fderiv.fderiv_eq]
    let hclm := (compL ℝ E (E × E) ℝ).flip L
    change (fderiv ℝ (hclm ∘ fun x ↦ fderiv ℝ F (symmCenter x r', symmRel x r')) r) e e = _
    rw [(hclm.hasFDerivAt.comp r hDF_comp).fderiv]; rfl
  have hDF_R : HasFDerivAt (fun R ↦ fderiv ℝ F (R, s₀))
      ((fderiv ℝ (fderiv ℝ F) (R₀, s₀)).comp (inl ℝ E E)) R₀ :=
    hDF_diff.hasFDerivAt.comp R₀ ((hasFDerivAt_id R₀).prodMk (hasFDerivAt_const s₀ R₀))
  have h2 : iteratedFDeriv ℝ 2 (fun R ↦ F (R, s₀)) R₀ ![e, e] =
      fderiv ℝ (fderiv ℝ F) (R₀, s₀) (e, 0) (e, 0) := by
    rw [iteratedFDeriv_two_apply, hR_fderiv.fderiv_eq]
    let hclm := (compL ℝ E (E × E) ℝ).flip (inl ℝ E E)
    change (fderiv ℝ (hclm ∘ fun R ↦ fderiv ℝ F (R, s₀)) R₀) e e = _
    rw [(hclm.hasFDerivAt.comp R₀ hDF_R).fderiv]; rfl
  have hDF_s : HasFDerivAt (fun s ↦ fderiv ℝ F (R₀, s))
      ((fderiv ℝ (fderiv ℝ F) (R₀, s₀)).comp (inr ℝ E E)) s₀ :=
    hDF_diff.hasFDerivAt.comp s₀ ((hasFDerivAt_const R₀ s₀).prodMk (hasFDerivAt_id s₀))
  have h3 : iteratedFDeriv ℝ 2 (fun s ↦ F (R₀, s)) s₀ ![e, e] =
      fderiv ℝ (fderiv ℝ F) (R₀, s₀) (0, e) (0, e) := by
    rw [iteratedFDeriv_two_apply, hs_fderiv.fderiv_eq]
    let hclm := (compL ℝ E (E × E) ℝ).flip (inr ℝ E E)
    change (fderiv ℝ (hclm ∘ fun s ↦ fderiv ℝ F (R₀, s)) s₀) e e = _
    rw [(hclm.hasFDerivAt.comp s₀ hDF_s).fderiv]; rfl
  have hcross_eq : (fun R ↦ ⟪∇ (fun s ↦ F (R, s)) s₀, e⟫_ℝ) =ᶠ[𝓝 R₀]
      fun R ↦ fderiv ℝ F (R, s₀) (0, e) := by
    filter_upwards [hR_cont.continuousAt.eventually hF_ev] with R hR
    rw [inner_gradient_left]
    have hsR : HasFDerivAt (fun s ↦ F (R, s))
        ((fderiv ℝ F (R, s₀)).comp (inr ℝ E E)) s₀ :=
      hR.hasFDerivAt.comp s₀ ((hasFDerivAt_const R s₀).prodMk (hasFDerivAt_id s₀))
    rw [hsR.fderiv]; rfl
  have h4 : ⟪∇ (fun R ↦ ⟪∇ (fun s ↦ F (R, s)) s₀, e⟫_ℝ) R₀, e⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) (R₀, s₀) (e, 0) (0, e) := by
    rw [inner_gradient_left, hcross_eq.fderiv_eq]
    let hev : (E × E →L[ℝ] ℝ) →L[ℝ] ℝ := apply ℝ ℝ ((0 : E), e)
    change (fderiv ℝ (hev ∘ fun R ↦ fderiv ℝ F (R, s₀)) R₀) e = _
    rw [(hev.hasFDerivAt.comp R₀ hDF_R).fderiv]; rfl
  rw [h1, h2, h3, h4]
  let H := fderiv ℝ (fderiv ℝ F) (R₀, s₀)
  have hdecomp : ((1 / 2 : ℝ) • e, e) = (1 / 2 : ℝ) • (e, (0 : E)) + ((0 : E), e) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  have hsymm_ee : H (0, e) (e, 0) = H (e, 0) (0, e) := hsymm.eq (0, e) (e, 0)
  linarith

/-- Differentiating $V(\mathbf{R}' + \frac{1}{2}\mathbf{s})$ with respect to the center-of-mass
coordinate $\mathbf{R}'$ evaluates $\nabla V$ at `leftEndpoint R s`. -/
theorem gradient_leftEndpoint_center {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V (leftEndpoint R s)) :
    ∇ (fun R' ↦ V (leftEndpoint R' s)) R = ∇ V (leftEndpoint R s) := by
  have hcomp : HasGradientAt (fun R' ↦ V (leftEndpoint R' s)) (∇ V (leftEndpoint R s)) R := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hV.hasFDerivAt.comp R (hasFDerivAt_leftEndpoint_center R s)).congr_fderiv
      (by ext v; simp [toDual_gradient])
  exact hcomp.gradient

/-- Differentiating $V(\mathbf{R} + \frac{1}{2}\mathbf{s}')$ with respect to the relative
coordinate $\mathbf{s}'$ scales $\nabla V(\mathbf{R} + \frac{1}{2}\mathbf{s})$ by $\frac{1}{2}$. -/
theorem gradient_leftEndpoint_rel {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V (leftEndpoint R s)) :
    ∇ (fun s' ↦ V (leftEndpoint R s')) s = (1 / 2 : ℝ) • ∇ V (leftEndpoint R s) := by
  have hcomp : HasGradientAt (fun s' ↦ V (leftEndpoint R s'))
      ((1 / 2 : ℝ) • ∇ V (leftEndpoint R s)) s := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hV.hasFDerivAt.comp s (hasFDerivAt_leftEndpoint_rel R s)).congr_fderiv
      (by ext v; simp [toDual_gradient])
  exact hcomp.gradient

/-- The Laplacian of $\mathbf{R}' \mapsto V(\mathbf{R}' + \frac{1}{2}\mathbf{s})$ at $\mathbf{R}$
equals $\Delta V(\mathbf{R} + \frac{1}{2}\mathbf{s})$ for any $V$ of class $C^2$ at
`leftEndpoint R s`. -/
theorem laplacian_leftEndpoint_center {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V (leftEndpoint R s)) :
    Δ (fun R' ↦ V (leftEndpoint R' s)) R = Δ V (leftEndpoint R s) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hDV : DifferentiableAt ℝ (fderiv ℝ V) (leftEndpoint R s) :=
    (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hshift_cd : ContDiffAt ℝ 2 (fun R' ↦ V (leftEndpoint R' s)) R :=
    hV.comp R (contDiffAt_id.add contDiffAt_const)
  have hDshift : DifferentiableAt ℝ (fderiv ℝ fun R' ↦ V (leftEndpoint R' s)) R :=
    (hshift_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfev : fderiv ℝ (fun R' ↦ V (leftEndpoint R' s)) =ᶠ[𝓝 R]
      fun R' ↦ fderiv ℝ V (leftEndpoint R' s) := by
    have hV_ev : ∀ᶠ y in 𝓝 (leftEndpoint R s), DifferentiableAt ℝ V y :=
      (hV.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
    have hcont : ContinuousAt (fun R' ↦ leftEndpoint R' s) R :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [hcont.eventually hV_ev] with R' hR'
    exact (hR'.hasFDerivAt.comp R' (hasFDerivAt_leftEndpoint_center R' s)).fderiv
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDshift,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDV]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev_i : (fun R' ↦ fderiv ℝ (fun z ↦ V (leftEndpoint z s)) R' (b i)) =ᶠ[𝓝 R]
      ((fun y ↦ fderiv ℝ V y (b i)) ∘ fun R' ↦ leftEndpoint R' s) :=
    hfev.mono fun R' hR' ↦ congrArg (fun L ↦ L (b i)) hR'
  rw [hev_i.fderiv_eq]
  have hcomp_i : HasFDerivAt ((fun y ↦ fderiv ℝ V y (b i)) ∘ fun R' ↦ leftEndpoint R' s)
      (fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) (leftEndpoint R s)) R :=
    (((hDV.clm_apply (differentiableAt_const (b i))).hasFDerivAt).comp R
      (hasFDerivAt_leftEndpoint_center R s)).congr_fderiv (comp_id _)
  rw [hcomp_i.fderiv]

/-- The Laplacian of $\mathbf{s}' \mapsto V(\mathbf{R} + \frac{1}{2}\mathbf{s}')$ at $\mathbf{s}$
scales $\Delta V(\mathbf{R} + \frac{1}{2}\mathbf{s})$ by $\frac{1}{4}$. -/
theorem laplacian_leftEndpoint_rel {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    Δ (fun s' ↦ V (leftEndpoint R s')) s = (1 / 4 : ℝ) * Δ V (leftEndpoint R s) := by
  have hfun : (fun s' ↦ V (leftEndpoint R s')) =
      fun s' ↦ (fun y ↦ V (y + R)) ((1 / 2 : ℝ) • s') := by
    funext s'; simp [leftEndpoint_def, add_comm]
  rw [hfun, congrFun (TauCeti.laplacian_comp_smul_right (1 / 2 : ℝ) (fun y ↦ V (y + R))) s,
    congrFun (TauCeti.laplacian_comp_add_right V R) ((1 / 2 : ℝ) • s)]
  simp only [smul_eq_mul, leftEndpoint_def, add_comm R]
  ring

/-- Radial gradient `HasGradientAt` rule for a scalar profile $g(\|\mathbf{s}\|)$ at a nonzero
relative vector $\mathbf{s} \neq 0$. -/
theorem hasGradientAt_comp_norm {d : ℕ} {g : ℝ → ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ≠ 0) (hg : DifferentiableAt ℝ g ‖s‖) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) ((deriv g ‖s‖ / ‖s‖) • s) s := by
  have hnorm_grad : HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (‖s‖⁻¹ • s) s := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_of_ne hs).congr_fderiv ?_
    ext v; simp
  simpa [Function.comp_def, smul_smul, div_eq_mul_inv] using
    hg.hasDerivAt.comp_hasGradientAt hnorm_grad

/-- Radial gradient formula $\nabla_{\mathbf{s}} g(\|\mathbf{s}\|) =
\frac{g'(\|\mathbf{s}\|)}{\|\mathbf{s}\|} \mathbf{s}$ away from the origin ($\mathbf{s} \neq 0$). -/
theorem gradient_comp_norm {d : ℕ} {g : ℝ → ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ≠ 0) (hg : DifferentiableAt ℝ g ‖s‖) :
    ∇ (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) s = (deriv g ‖s‖ / ‖s‖) • s :=
  (hasGradientAt_comp_norm hs hg).gradient

/-- Normed-space Fréchet derivative of a radial profile $\mathbf{x} \mapsto h(\|\mathbf{x}\|)$
away from the origin ($\mathbf{s} \neq 0$), covering real- and complex-valued profiles alike. -/
theorem hasFDerivAt_comp_norm {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → F} {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (hh : DifferentiableAt ℝ h ‖s‖) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ h ‖x‖)
      ((‖s‖⁻¹ • innerSL ℝ s).smulRight (deriv h ‖s‖)) s := by
  refine (hh.hasDerivAt.hasFDerivAt.comp s (TauCeti.hasFDerivAt_norm_of_ne hs)).congr_fderiv ?_
  ext v; simp [smul_smul]

/-- Directional evaluation of the Fréchet derivative of a normed-space radial profile
$\mathbf{x} \mapsto h(\|\mathbf{x}\|)$ away from the origin ($\mathbf{s} \neq 0$). -/
theorem fderiv_comp_norm {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → F} {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (hh : DifferentiableAt ℝ h ‖s‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ h ‖x‖) s v =
      (⟪s, v⟫_ℝ / ‖s‖) • deriv h ‖s‖ := by
  rw [(hasFDerivAt_comp_norm hs hh).fderiv]; simp [div_eq_inv_mul]

end ChainRules

/-! ### 3. Directional Second Derivatives and Hessian Identities -/

section DirectionalHessian

/-- Directional second derivative $D^2 f(\mathbf{x})(\mathbf{v}, \mathbf{v}) =
(\mathbf{v} \cdot \nabla_{\mathbf{x}})^2 f(\mathbf{x})$ on $\mathbb{R}^d$. -/
def directionalHessian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bilinearIteratedFDerivTwo ℝ f x v v

/-- Function-level unfolding of `directionalHessian`. -/
theorem directionalHessian_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    directionalHessian f = fun x v ↦ bilinearIteratedFDerivTwo ℝ f x v v := by rfl

@[simp, grind =] theorem directionalHessian_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian f x v = bilinearIteratedFDerivTwo ℝ f x v v := by rfl

/-- Evenness of `directionalHessian` in the direction vector $\mathbf{v} \mapsto -\mathbf{v}$. -/
theorem directionalHessian_neg_right {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian f x (-v) = directionalHessian f x v := by simp

/-- Vanishing of `directionalHessian` in the zero direction. -/
theorem directionalHessian_zero_right {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : directionalHessian f x 0 = 0 := by simp

/-- Quadratic homogeneity of `directionalHessian` in the direction argument. -/
theorem directionalHessian_smul_right {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    directionalHessian f x (c • v) = c ^ 2 * directionalHessian f x v := by
  simp only [directionalHessian_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Vanishing of `directionalHessian` on constant functions. -/
theorem directionalHessian_const {d : ℕ} (c : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x v = 0 := by
  rw [directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_const_of_ne two_ne_zero]; simp

/-- Negating the function negates `directionalHessian`. -/
theorem directionalHessian_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (-f) x v = -directionalHessian f x v := by
  simp [directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv, iteratedFDeriv_neg]

/-- Additivity of `directionalHessian` on functions of class $C^2$ at $\mathbf{x}$. -/
theorem directionalHessian_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (f + g) x v = directionalHessian f x v + directionalHessian g x v := by
  rw [directionalHessian_apply, directionalHessian_apply, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, iteratedFDeriv_add_apply hf hg]; simp

/-- Subtractivity of `directionalHessian` on functions of class $C^2$ at $\mathbf{x}$. -/
theorem directionalHessian_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (f - g) x v = directionalHessian f x v - directionalHessian g x v := by
  rw [directionalHessian_apply, directionalHessian_apply, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, iteratedFDeriv_sub_apply hf hg]; simp

/-- Scalar-multiplication linearity of `directionalHessian` on functions of class $C^2$ at
$\mathbf{x}$. -/
theorem directionalHessian_const_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : ContDiffAt ℝ 2 f x)
    (v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (c • f) x v = c * directionalHessian f x v := by
  rw [directionalHessian_apply, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_const_smul_apply hf]; simp

/-- Pointwise constant-multiplication linearity of `directionalHessian` on functions of class $C^2$
at $\mathbf{x}$. -/
theorem directionalHessian_const_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : ContDiffAt ℝ 2 f x)
    (v : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (fun y ↦ c * f y) x v = c * directionalHessian f x v :=
  directionalHessian_const_smul c hf v

/-- Riesz identification between the Jacobian of the gradient `fderiv ℝ (∇ f) x` and
`bilinearIteratedFDerivTwo ℝ f x` for a function of class $C^2$ at $\mathbf{x}$. -/
theorem inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪fderiv ℝ (∇ f) x u, v⟫_ℝ = bilinearIteratedFDerivTwo ℝ f x u v := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fderiv ℝ f) (L.comp (fderiv ℝ (∇ f) x)) x := by
    rw [← toDual_comp_gradient]
    exact L.hasFDerivAt.comp x hgrad.hasFDerivAt
  rw [bilinearIteratedFDerivTwo_eq_iteratedFDeriv, iteratedFDeriv_two_apply, hcomp.fderiv]
  simp [L]

/-- For a fixed vector $\mathbf{v}$ and $f$ of class $C^2$ at $\mathbf{x}$,
$\nabla_{\mathbf{x}}(\nabla_{\mathbf{x}} f(\mathbf{x}) \cdot \mathbf{v}) \cdot \mathbf{v}$ equals
`directionalHessian f x v`. -/
theorem inner_gradient_inner_gradient_const_eq_directionalHessian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ (fun y ↦ ⟪∇ f y, v⟫_ℝ) x, v⟫_ℝ = directionalHessian f x v := by
  have hgrad : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [inner_gradient_left, fderiv_inner_apply ℝ hgrad (differentiableAt_const v)]
  simp [inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hf]

/-- Summing `directionalHessian` over the standard coordinate basis recovers the Laplacian
$\Delta f(\mathbf{x})$. -/
theorem sum_directionalHessian_single_eq_laplacian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    ∑ i : Fin d, directionalHessian f x (EuclideanSpace.single i 1) = Δ f x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_gradient_inner_gradient_const_eq_directionalHessian hf, inner_gradient_left]
  have heq : (fun y ↦ ⟪∇ f y, EuclideanSpace.single i 1⟫_ℝ) = fun y ↦ fderiv ℝ f y (b i) := by
    funext y; simp [b]
  rw [heq]; simp [b]

/-- Unit-relative-vector Hessian identity: for $\mathbf{r} \neq \mathbf{r}'$ and
$f$ of class $C^2$ at $\mathbf{r}$, differentiating the inner product with the position-dependent
unit relative vector $\hat{\mathbf{s}}(\mathbf{y}) = \|\mathbf{y} - \mathbf{r}'\|^{-1}
(\mathbf{y} - \mathbf{r}')$ in direction $\hat{\mathbf{s}}(\mathbf{r})$ still evaluates purely to
`directionalHessian f r ((‖r - r'‖)⁻¹ • (r - r'))`, because $\hat{\mathbf{s}}$ has zero radial
derivative along $\hat{\mathbf{s}}$. -/
theorem inner_gradient_inner_gradient_unit_sub_eq_directionalHessian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hrr' : r ≠ r') (hf : ContDiffAt ℝ 2 f r) :
    ⟪∇ (fun y ↦ ⟪∇ f y, ‖y - r'‖⁻¹ • (y - r')⟫_ℝ) r, ‖r - r'‖⁻¹ • (r - r')⟫_ℝ =
      directionalHessian f r (‖r - r'‖⁻¹ • (r - r')) := by
  have hs : r - r' ≠ 0 := sub_ne_zero.mpr hrr'
  have hc : 0 < ‖r - r'‖ := norm_pos_iff.mpr hs
  let u₀ : EuclideanSpace ℝ (Fin d) := ‖r - r'‖⁻¹ • (r - r')
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hc.ne']
  let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ‖y - r'‖⁻¹ • (y - r')
  have hu_diff : DifferentiableAt ℝ u r := by
    have hsub : ContDiffAt ℝ 1 (fun y ↦ y - r') r := contDiffAt_id.sub contDiffAt_const
    exact (((hsub.norm ℝ hs).inv hc.ne').smul hsub).differentiableAt one_ne_zero
  have hu_ray_zero : fderiv ℝ u r u₀ = 0 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ u (r + t • u₀)) (fderiv ℝ u r u₀) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ r + t • u₀) u₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u₀).const_add r
      have hu_at : HasFDerivAt u (fderiv ℝ u r) (r + (0 : ℝ) • u₀) := by
        simpa using hu_diff.hasFDerivAt
      exact hu_at.comp_hasDerivAt 0 hline
    have hconst_ev : (fun t : ℝ ↦ u (r + t • u₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ u₀ := by
      filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hc)] with t ht
      have hpos : 0 < ‖r - r'‖ + t := by linarith [Set.mem_Ioi.mp ht]
      have hvec : r + t • u₀ - r' = (‖r - r'‖ + t) • u₀ := by
        calc r + t • u₀ - r' = (r - r') + t • u₀ := by abel
          _ = ‖r - r'‖ • u₀ + t • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hc.ne']
          _ = (‖r - r'‖ + t) • u₀ := (add_smul ‖r - r'‖ t u₀).symm
      simp only [u, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu₀_norm, mul_one,
        smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    exact hcurve.unique ((hasDerivAt_const (0 : ℝ) u₀).congr_of_eventuallyEq hconst_ev)
  have hgrad : DifferentiableAt ℝ (∇ f) r :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [inner_gradient_left, fderiv_inner_apply ℝ hgrad hu_diff, hu_ray_zero,
    inner_zero_right, zero_add]
  exact inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hf u₀ u₀

/-- For the unnormalized relative vector $\mathbf{y} - \mathbf{r}'$, differentiating
$\mathbf{y} \mapsto \langle \nabla f(\mathbf{y}), \mathbf{y} - \mathbf{r}' \rangle$ in direction
$\mathbf{r} - \mathbf{r}'$ produces an extra first-order term
$\langle \nabla f(\mathbf{r}), \mathbf{r} - \mathbf{r}' \rangle$ alongside `directionalHessian`. -/
theorem inner_gradient_inner_gradient_sub_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f r) :
    ⟪∇ (fun y ↦ ⟪∇ f y, y - r'⟫_ℝ) r, r - r'⟫_ℝ =
      directionalHessian f r (r - r') + ⟪∇ f r, r - r'⟫_ℝ := by
  have hgrad : DifferentiableAt ℝ (∇ f) r :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsub : HasFDerivAt (fun y ↦ y - r')
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) r :=
    (hasFDerivAt_id (𝕜 := ℝ) r).sub_const r'
  rw [inner_gradient_left, fderiv_inner_apply ℝ hgrad hsub.differentiableAt, hsub.fderiv,
    id_apply, inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hf,
    directionalHessian_apply, add_comm]

/-- On $\mathbb{R}^1$, there exists a smooth function $f$ and points $\mathbf{r} \neq \mathbf{r}'$
for which $\nabla_{\mathbf{r}}(\nabla_{\mathbf{r}} f(\mathbf{r}) \cdot (\mathbf{r} - \mathbf{r}'))
\cdot (\mathbf{r} - \mathbf{r}') \neq (\mathbf{s} \cdot \nabla_{\mathbf{r}})^2 f(\mathbf{r})$ when
$\mathbf{s} = \mathbf{r} - \mathbf{r}'$ is differentiated rather than held constant. -/
theorem exists_contDiff_inner_gradient_sub_ne_directionalHessian :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (r r' : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ f ∧ r ≠ r' ∧
        ⟪∇ (fun y ↦ ⟪∇ f y, y - r'⟫_ℝ) r, r - r'⟫_ℝ ≠ directionalHessian f r (r - r') := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let r : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨p, r, 0, p.contDiff, ?_, ?_⟩
  · intro h
    have h0 : r 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) h
    norm_num [r] at h0
  · rw [inner_gradient_inner_gradient_sub_eq (p.contDiff.contDiffAt.of_le le_top)]
    simp only [sub_zero, ne_eq, add_eq_left]
    rw [inner_gradient_left, p.fderiv]; simp [p, r]

end DirectionalHessian


end Papers.arxiv_2402_02206

end
