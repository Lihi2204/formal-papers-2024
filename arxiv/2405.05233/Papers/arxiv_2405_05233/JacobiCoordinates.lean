module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqi Liang, Jesús Pérez-Ríos,
   "Classical Grand Angular Momentum in N-Body Problems", arXiv:2405.05233,
   https://arxiv.org/abs/2405.05233, DOI: https://doi.org/10.1007/s00601-025-01996-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.JacobiTree
public import Papers.arxiv_2405_05233.GrandAngularMomentum

/-!
# Jacobi Coordinates, Binary Jacobi Trees, and Mass-Weighted One-Body Reduction

Formalizes Section 2 of Zhongqi Liang and Jesús Pérez-Ríos, *Classical Grand
Angular Momentum in N-Body Problems* (`arXiv:2405.05233`, DOI `10.1007/s00601-025-01996-8`),
reducing the three-dimensional `N`-body problem via binary Jacobi trees to a mass-weighted
one-body problem in `(3 N - 3)` dimensions.

## Main declarations (in `Papers.arxiv_2405_05233`)

* Two-body: `twoBodyTotalMass`, `twoBodyReducedMass`,
  `twoBodyHamiltonian`, `twoBodyCM`, `twoBodyRel`,
  `twoBodyCMMomentum`, `twoBodyRelMomentum`,
  `twoBodyRelMomentum_velocity`, `twoBodyHamiltonian_eq_cm_add_rel`,
  `fderiv_twoBodyPotential_action_reaction`,
  `gradient_twoBodyPotential_add_eq_zero`,
  `twoBodyCMMomentum_eq_of_deriv_add_eq_zero`,
  `twoBodyCMMomentum_eq_of_hamiltonian`.
* Three-body: `threeBodyTree`, `threeBodyHamiltonian`,
  `threeBodyHamiltonian_eq_jacobi`, `threeBody_line112_kinetic_ne_jacobi`.
* Recursive `N`-body and `m₁ → +∞`: `caterpillarNBodyTree`,
  `caterpillarInternalEquiv`, `prefixMass`, `recursiveReducedMass`,
  `prefixBarycenter`, `recursiveJacobiCoord`, `recursiveJacobiMomentum`,
  `caterpillarHamiltonian_eq_recursiveJacobi`, `tendsto_prefixBarycenter_atTop`,
  `tendsto_recursiveJacobiCoord_atTop`, `tendsto_recursiveReducedMass_atTop`.
* Mass-weighted `(3 N - 3)`D stacking: `stackThreeDim`, `unstackThreeDim`,
  `stackThreeDimLinearEquiv`, `stackThreeDimIsometryEquiv`,
  `reindexEuclideanEquiv`, `jacobiSpaceEquivFin`,
  `stackedMassWeightedCoord`, `stackedMassWeightedMomentum`,
  `sum_norm_sq_div_two_mul_mass_eq_stackedMassWeighted`,
  `nBodyHamiltonian_eq_oneBodyHamiltonian_of_cm_zero`,
  `stackedMassWeightedMomentum_eq_treeReducedMass_smul_deriv`,
  `jacobiReducedMass_caterpillarFourTree_12`,
  `jacobiReducedMass_caterpillarFourTree_123`,
  `jacobiReducedMass_caterpillarFourTree_1234`,
  `jacobiReducedMass_balancedFourTree_12`,
  `jacobiReducedMass_balancedFourTree_34`,
  `jacobiReducedMass_balancedFourTree_12_34`.

## Source correspondence

* `main.tex`, `\label{Jacobi}` (lines 93–274):
  - `\label{eq1}` (lines 95–110): `twoBodyHamiltonian_eq_cm_add_rel`,
    `fderiv_twoBodyPotential_action_reaction`,
    `twoBodyCMMomentum_eq_of_deriv_add_eq_zero`.
  - Three-body (lines 111–120): `threeBodyHamiltonian_eq_jacobi`,
    `threeBody_line112_kinetic_ne_jacobi`.
  - `\label{2}` (lines 121–133): `caterpillarHamiltonian_eq_recursiveJacobi`,
    `tendsto_prefixBarycenter_atTop`, `tendsto_recursiveJacobiCoord_atTop`,
    `tendsto_recursiveReducedMass_atTop`.
  - `\label{1}`, `\label{5}` (lines 134–274):
    `sum_norm_sq_div_two_mul_mass_eq_stackedMassWeighted`,
    `nBodyHamiltonian_eq_oneBodyHamiltonian_of_cm_zero`,
    `stackedMassWeightedMomentum_eq_treeReducedMass_smul_deriv`,
    `jacobiReducedMass_balancedFourTree_12_34`.

## Formalization Notes

* In `arXiv:2405.05233`, Section 2, line 112, the third kinetic term of the three-body
  Hamiltonian is printed with denominator `2 m_1` (`p_3^2 / (2 m_1)`) rather than `2 m_3`
  (`p_3^2 / (2 m_3)`). On positive masses `m = (1, 1, 2)` and momenta `p = (0, 0, e_0)`, the
  printed kinetic sum equals `1 / 2` whereas the Jacobi kinetic sum on line 113 equals `1 / 4`
  (`threeBody_line112_kinetic_ne_jacobi`). Replacing `2 m_1` by `2 m_3` gives the exact
  identity proved in `threeBodyHamiltonian_eq_jacobi`.
-/

@[expose] public section
open scoped InnerProductSpace Topology
namespace Papers.arxiv_2405_05233

open Dynamics BinaryTreeShape

@[simp] private lemma default_leafNode_eq_here {α : Type*} (a : α) :
    (default : (BinaryTreeShape.leaf a).LeafNode) = .here := rfl
@[simp] private lemma sum_leafNode_branch {α M : Type*} [AddCommMonoid M]
    (l r : BinaryTreeShape α) (f : (BinaryTreeShape.branch l r).LeafNode → M) :
    (∑ ℓ, f ℓ) = (∑ i : l.LeafNode, f (.left i)) + ∑ j : r.LeafNode, f (.right j) := by
  rw [← (l.leafEquivSum r).symm.sum_comp, Fintype.sum_sum_type]; rfl
@[simp] private lemma sum_internalNode_branch {α M : Type*} [AddCommMonoid M]
    (l r : BinaryTreeShape α) (g : (BinaryTreeShape.branch l r).InternalNode → M) :
    (∑ v, g v) = g .root + ((∑ u : l.InternalNode, g (.left u)) +
      ∑ w : r.InternalNode, g (.right w)) := by
  rw [← (l.internalEquivUnitSum r).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique]; rfl

/-! ### 1. Two-Body Problem in 3D, Action-Reaction Identity, and CM Momentum Conservation -/

section TwoBody
/-- Total mass `M = m₁ + m₂` of a two-body system. -/
def twoBodyTotalMass (m₁ m₂ : ℝ) : ℝ := m₁ + m₂
theorem twoBodyTotalMass_def (m₁ m₂ : ℝ) : twoBodyTotalMass m₁ m₂ = m₁ + m₂ := rfl
/-- Strict positivity of `twoBodyTotalMass m₁ m₂` for positive particle masses. -/
theorem twoBodyTotalMass_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < twoBodyTotalMass m₁ m₂ := add_pos hm₁ hm₂
/-- Two-body reduced mass `μ = m₁ m₂ / (m₁ + m₂)`. -/
noncomputable def twoBodyReducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)
theorem twoBodyReducedMass_def (m₁ m₂ : ℝ) :
    twoBodyReducedMass m₁ m₂ = m₁ * m₂ / (m₁ + m₂) := rfl
/-- Strict positivity of `twoBodyReducedMass m₁ m₂` for positive particle masses. -/
theorem twoBodyReducedMass_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < twoBodyReducedMass m₁ m₂ := div_pos (mul_pos hm₁ hm₂) (add_pos hm₁ hm₂)
/-- Three-dimensional two-body Hamiltonian `H = ‖p₁‖²/(2 m₁) + ‖p₂‖²/(2 m₂) + V(r₂ - r₁)`. -/
noncomputable def twoBodyHamiltonian (m₁ m₂ : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r₁ r₂ p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p₁‖ ^ 2 / (2 * m₁) + ‖p₂‖ ^ 2 / (2 * m₂) + V (r₂ - r₁)
theorem twoBodyHamiltonian_def (m₁ m₂ : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r₁ r₂ p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyHamiltonian m₁ m₂ V r₁ r₂ p₁ p₂ =
      ‖p₁‖ ^ 2 / (2 * m₁) + ‖p₂‖ ^ 2 / (2 * m₂) + V (r₂ - r₁) := rfl
/-- Two-body center-of-mass coordinate `R_CM = (m₁ + m₂)⁻¹ • (m₁ • r₁ + m₂ • r₂)`. -/
noncomputable def twoBodyCM (m₁ m₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (m₁ + m₂)⁻¹ • (m₁ • r₁ + m₂ • r₂)
theorem twoBodyCM_def (m₁ m₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyCM m₁ m₂ r₁ r₂ = (m₁ + m₂)⁻¹ • (m₁ • r₁ + m₂ • r₂) := rfl
/-- Two-body relative separation vector `ρ = r₂ - r₁`. -/
def twoBodyRel (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := r₂ - r₁
theorem twoBodyRel_def (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : twoBodyRel r₁ r₂ = r₂ - r₁ := rfl
/-- Two-body total (center-of-mass) momentum `P_CM = p₁ + p₂`. -/
def twoBodyCMMomentum (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := p₁ + p₂
theorem twoBodyCMMomentum_def (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyCMMomentum p₁ p₂ = p₁ + p₂ := rfl
/-- Two-body conjugate relative momentum `P = (m₁ + m₂)⁻¹ • (m₁ • p₂ - m₂ • p₁)`. -/
noncomputable def twoBodyRelMomentum (m₁ m₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (m₁ + m₂)⁻¹ • (m₁ • p₂ - m₂ • p₁)
theorem twoBodyRelMomentum_def (m₁ m₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyRelMomentum m₁ m₂ p₁ p₂ = (m₁ + m₂)⁻¹ • (m₁ • p₂ - m₂ • p₁) := rfl
/-- Reconstruction of `r₁` from `twoBodyCM` and `twoBodyRel` when `m₁ + m₂ ≠ 0`. -/
theorem twoBody_first_eq_cm_sub_rel {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0)
    (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyCM m₁ m₂ r₁ r₂ - (m₂ / (m₁ + m₂)) • twoBodyRel r₁ r₂ = r₁ := by
  rw [twoBodyCM_def, twoBodyRel_def, div_eq_inv_mul, mul_smul, ← smul_sub,
    show (m₁ • r₁ + m₂ • r₂) - m₂ • (r₂ - r₁) = (m₁ + m₂) • r₁ by module, inv_smul_smul₀ hM]
/-- Reconstruction of `r₂` from `twoBodyCM` and `twoBodyRel` when `m₁ + m₂ ≠ 0`. -/
theorem twoBody_second_eq_cm_add_rel {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0)
    (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyCM m₁ m₂ r₁ r₂ + (m₁ / (m₁ + m₂)) • twoBodyRel r₁ r₂ = r₂ := by
  rw [twoBodyCM_def, twoBodyRel_def, div_eq_inv_mul, mul_smul, ← smul_add,
    show (m₁ • r₁ + m₂ • r₂) + m₁ • (r₂ - r₁) = (m₁ + m₂) • r₂ by module, inv_smul_smul₀ hM]
@[simp, grind =] theorem twoBodyRelMomentum_smul (m₁ m₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyRelMomentum m₁ m₂ (m₁ • v₁) (m₂ • v₂) = twoBodyReducedMass m₁ m₂ • (v₂ - v₁) := by
  rw [twoBodyRelMomentum_def, twoBodyReducedMass_def, smul_smul, smul_smul,
    mul_comm m₂ m₁, ← smul_sub, smul_smul, div_eq_inv_mul]
/-- Kinematic velocity relation `P = μ (v₂ - v₁)` when `p₁ = m₁ • v₁` and `p₂ = m₂ • v₂`. -/
theorem twoBodyRelMomentum_velocity {m₁ m₂ : ℝ} {p₁ p₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₁ : p₁ = m₁ • v₁) (hp₂ : p₂ = m₂ • v₂) :
    twoBodyRelMomentum m₁ m₂ p₁ p₂ = twoBodyReducedMass m₁ m₂ • (v₂ - v₁) := by
  rw [hp₁, hp₂, twoBodyRelMomentum_smul]
/-- Dynamical relative-momentum relation `P(t) = μ ρ'(t)` along differentiable trajectories. -/
theorem twoBodyRelMomentum_deriv {m₁ m₂ : ℝ} {r₁ r₂ p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr₁ : DifferentiableAt ℝ r₁ t) (hr₂ : DifferentiableAt ℝ r₂ t)
    (hp₁ : p₁ t = m₁ • deriv r₁ t) (hp₂ : p₂ t = m₂ • deriv r₂ t) :
    twoBodyRelMomentum m₁ m₂ (p₁ t) (p₂ t) =
      twoBodyReducedMass m₁ m₂ • deriv (fun s ↦ twoBodyRel (r₁ s) (r₂ s)) t := by
  simp only [twoBodyRel_def]
  rw [twoBodyRelMomentum_velocity hp₁ hp₂, (hr₂.hasDerivAt.fun_sub hr₁.hasDerivAt).deriv]
/-- Exact two-body Hamiltonian decomposition `H = ‖P‖²/(2 μ) + ‖P_CM‖²/(2 M) + V(ρ)`. -/
theorem twoBodyHamiltonian_eq_cm_add_rel {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (r₁ r₂ p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    twoBodyHamiltonian m₁ m₂ V r₁ r₂ p₁ p₂ =
      ‖twoBodyRelMomentum m₁ m₂ p₁ p₂‖ ^ 2 / (2 * twoBodyReducedMass m₁ m₂) +
        ‖twoBodyCMMomentum p₁ p₂‖ ^ 2 / (2 * twoBodyTotalMass m₁ m₂) +
        V (twoBodyRel r₁ r₂) := by
  have hm₁0 := hm₁.ne'; have hm₂0 := hm₂.ne'; have hM0 := (add_pos hm₁ hm₂).ne'
  rw [twoBodyHamiltonian_def, twoBodyRel_def]; congr 1
  rw [twoBodyRelMomentum_def, twoBodyCMMomentum_def, twoBodyReducedMass_def, twoBodyTotalMass_def,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, norm_add_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm p₂ p₁]
  field_simp [hm₁0, hm₂0, hM0]; ring
/-- Center-of-mass rest-frame reduction of `twoBodyHamiltonian` to `oneBodyHamiltonian`. -/
theorem twoBodyHamiltonian_eq_oneBodyHamiltonian_of_cm_zero {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    {r₁ r₂ p₁ p₂ : EuclideanSpace ℝ (Fin 3)} (hcm : twoBodyCMMomentum p₁ p₂ = 0) :
    twoBodyHamiltonian m₁ m₂ V r₁ r₂ p₁ p₂ =
      oneBodyHamiltonian (twoBodyReducedMass m₁ m₂) V
        (twoBodyRel r₁ r₂) (twoBodyRelMomentum m₁ m₂ p₁ p₂) := by
  rw [twoBodyHamiltonian_eq_cm_add_rel hm₁ hm₂, hcm, oneBodyHamiltonian_def]; simp
/-- Action-reaction identity for the partial Fréchet derivatives of
`fun q : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ V(q 1 - q 0)`: `∂_{r₀} + ∂_{r₁} = 0`. -/
theorem fderiv_twoBodyPotential_action_reaction {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : Fin 2 → EuclideanSpace ℝ (Fin 3)} (hV : DifferentiableAt ℝ V (r 1 - r 0)) :
    (fderiv ℝ (fun q : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ V (q 1 - q 0)) r).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) 0) +
      (fderiv ℝ (fun q : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ V (q 1 - q 0)) r).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) 1) = 0 := by
  let D : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) (1 : Fin 2) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) (0 : Fin 2)
  have hcomp : (fun q : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ V (q 1 - q 0)) = V ∘ D := rfl
  rw [hcomp, (hV.hasFDerivAt.comp r D.hasFDerivAt).fderiv]
  ext v; simp [D, Pi.single_eq_same, Pi.single_eq_of_ne]
/-- Partial slice Fréchet derivative action-reaction identity:
`fderiv ℝ (fun x ↦ V (r₂ - x)) r₁ + fderiv ℝ (fun y ↦ V (y - r₁)) r₂ = 0`. -/
theorem fderiv_twoBodyPotential_slice_add_eq_zero {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (hV : DifferentiableAt ℝ V (r₂ - r₁)) :
    fderiv ℝ (fun x ↦ V (r₂ - x)) r₁ + fderiv ℝ (fun y ↦ V (y - r₁)) r₂ = 0 := by
  have h₁ : HasFDerivAt (fun x ↦ V (r₂ - x)) (-(fderiv ℝ V (r₂ - r₁))) r₁ :=
    (hV.hasFDerivAt.comp r₁
      ((hasFDerivAt_const r₂ r₁).fun_sub (hasFDerivAt_id r₁))).congr_fderiv (by ext v; simp)
  have h₂ : HasFDerivAt (fun y ↦ V (y - r₁)) (fderiv ℝ V (r₂ - r₁)) r₂ :=
    (hV.hasFDerivAt.comp r₂
      ((hasFDerivAt_id r₂).fun_sub (hasFDerivAt_const r₁ r₂))).congr_fderiv (by ext v; simp)
  rw [h₁.fderiv, h₂.fderiv, neg_add_cancel]
/-- Euclidean gradient action-reaction identity for `V(r₂ - r₁)`. -/
theorem gradient_twoBodyPotential_add_eq_zero {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (hV : DifferentiableAt ℝ V (r₂ - r₁)) :
    gradient (fun x ↦ V (r₂ - x)) r₁ + gradient (fun y ↦ V (y - r₁)) r₂ = 0 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
  rw [map_add, map_zero, toDual_gradient, toDual_gradient]
  exact fderiv_twoBodyPotential_slice_add_eq_zero hV
/-- Pointwise `deriv` form of two-body center-of-mass momentum conservation. -/
theorem deriv_twoBodyCMMomentum_eq_zero {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp₁ : DifferentiableAt ℝ p₁ t) (hp₂ : DifferentiableAt ℝ p₂ t)
    (hforce : deriv p₁ t + deriv p₂ t = 0) :
    deriv (fun s ↦ twoBodyCMMomentum (p₁ s) (p₂ s)) t = 0 :=
  ((hp₁.hasDerivAt.add hp₂.hasDerivAt).congr_deriv hforce).deriv
/-- Constancy of `twoBodyCMMomentum (p₁ t) (p₂ t)` along any convex time set `I ⊆ ℝ` when
`deriv p₁ s + deriv p₂ s = 0` for all `s ∈ I`. -/
theorem twoBodyCMMomentum_eq_of_deriv_add_eq_zero {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hI : Convex ℝ I)
    (hp₁ : ∀ s ∈ I, DifferentiableAt ℝ p₁ s) (hp₂ : ∀ s ∈ I, DifferentiableAt ℝ p₂ s)
    (hforce : ∀ s ∈ I, deriv p₁ s + deriv p₂ s = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    twoBodyCMMomentum (p₁ t) (p₂ t) = twoBodyCMMomentum (p₁ t₀) (p₂ t₀) := by
  have hbound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ twoBodyCMMomentum (p₁ s) (p₂ s))
    (f' := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) (C := 0)
    (fun s hs ↦ (((hp₁ s hs).hasDerivAt.add (hp₂ s hs).hasDerivAt).congr_deriv
      (hforce s hs)).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
/-- Conservation of `twoBodyCMMomentum` along any differentiable two-body Hamiltonian trajectory on
a convex interval `I ⊆ ℝ` governed by `p₁' = -∇_{r₁} V(r₂ - r₁)` and `p₂' = -∇_{r₂} V(r₂ - r₁)`. -/
theorem twoBodyCMMomentum_eq_of_hamiltonian {r₁ r₂ p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hp₁ : ∀ s ∈ I, DifferentiableAt ℝ p₁ s) (hp₂ : ∀ s ∈ I, DifferentiableAt ℝ p₂ s)
    (hV : ∀ s ∈ I, DifferentiableAt ℝ V (r₂ s - r₁ s))
    (hdp₁ : ∀ s ∈ I, deriv p₁ s = -gradient (fun x ↦ V (r₂ s - x)) (r₁ s))
    (hdp₂ : ∀ s ∈ I, deriv p₂ s = -gradient (fun y ↦ V (y - r₁ s)) (r₂ s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    twoBodyCMMomentum (p₁ t) (p₂ t) = twoBodyCMMomentum (p₁ t₀) (p₂ t₀) := by
  refine twoBodyCMMomentum_eq_of_deriv_add_eq_zero hI hp₁ hp₂ (fun s hs ↦ ?_) ht₀ ht
  rw [hdp₁ s hs, hdp₂ s hs, ← neg_add, gradient_twoBodyPotential_add_eq_zero (hV s hs), neg_zero]
end TwoBody

/-! ### 2. Three-Body Jacobi Reduction and Line-112 Subscript Counterexample -/

section ThreeBody
/-- Canonical three-body binary Jacobi tree `((0, 1), 2)` on `Fin 3`. -/
abbrev threeBodyTree : BinaryTreeShape (Fin 3) := .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)
theorem threeBodyTree_def :
    threeBodyTree = .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2) := rfl
/-- First three-body reduced mass `μ_{1,2} = m₀ m₁ / (m₀ + m₁)`. -/
noncomputable def threeBodyReducedMass12 (m : Fin 3 → ℝ) : ℝ := twoBodyReducedMass (m 0) (m 1)
theorem threeBodyReducedMass12_def (m : Fin 3 → ℝ) :
    threeBodyReducedMass12 m = twoBodyReducedMass (m 0) (m 1) := rfl
/-- Second three-body reduced mass `μ_{12,3} = (m₀ + m₁) m₂ / ((m₀ + m₁) + m₂)`. -/
noncomputable def threeBodyReducedMass123 (m : Fin 3 → ℝ) : ℝ :=
  (m 0 + m 1) * m 2 / ((m 0 + m 1) + m 2)
theorem threeBodyReducedMass123_def (m : Fin 3 → ℝ) :
    threeBodyReducedMass123 m = (m 0 + m 1) * m 2 / ((m 0 + m 1) + m 2) := rfl
/-- First three-body Jacobi vector `ρ₁ = r₁ - r₀`. -/
def threeBodyJacobiCoord1 (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  r 1 - r 0
theorem threeBodyJacobiCoord1_def (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyJacobiCoord1 r = r 1 - r 0 := rfl
/-- Second three-body Jacobi vector `ρ₂ = r₂ - R_{12}`. -/
noncomputable def threeBodyJacobiCoord2 (m : Fin 3 → ℝ) (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := r 2 - twoBodyCM (m 0) (m 1) (r 0) (r 1)
theorem threeBodyJacobiCoord2_def (m : Fin 3 → ℝ) (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyJacobiCoord2 m r = r 2 - twoBodyCM (m 0) (m 1) (r 0) (r 1) := rfl
/-- First three-body conjugate Jacobi momentum `P₁ = (m₀ + m₁)⁻¹ • (m₀ • p₁ - m₁ • p₀)`. -/
noncomputable def threeBodyJacobiMomentum1 (m : Fin 3 → ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := twoBodyRelMomentum (m 0) (m 1) (p 0) (p 1)
theorem threeBodyJacobiMomentum1_def (m : Fin 3 → ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyJacobiMomentum1 m p = twoBodyRelMomentum (m 0) (m 1) (p 0) (p 1) := rfl
/-- Second three-body conjugate Jacobi momentum `P₂`. -/
noncomputable def threeBodyJacobiMomentum2 (m : Fin 3 → ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (m 0 + m 1 + m 2)⁻¹ • ((m 0 + m 1) • p 2 - m 2 • (p 0 + p 1))
theorem threeBodyJacobiMomentum2_def (m : Fin 3 → ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyJacobiMomentum2 m p =
      (m 0 + m 1 + m 2)⁻¹ • ((m 0 + m 1) • p 2 - m 2 • (p 0 + p 1)) := rfl
/-- Total momentum `P_CM = ∑ i, pᵢ` of a three-body system. -/
def threeBodyCMMomentum (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, p i
theorem threeBodyCMMomentum_def (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyCMMomentum p = ∑ i : Fin 3, p i := rfl
/-- Three-dimensional three-body Hamiltonian `H = ∑ ‖pᵢ‖²/(2 mᵢ) + V(r₁-r₀, r₂-r₁, r₀-r₂)`. -/
noncomputable def threeBodyHamiltonian (m : Fin 3 → ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r p : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ i : Fin 3, ‖p i‖ ^ 2 / (2 * m i)) + V (r 1 - r 0) (r 2 - r 1) (r 0 - r 2)
theorem threeBodyHamiltonian_def (m : Fin 3 → ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyHamiltonian m V r p =
      (∑ i : Fin 3, ‖p i‖ ^ 2 / (2 * m i)) + V (r 1 - r 0) (r 2 - r 1) (r 0 - r 2) := rfl
/-- The inner vertex `.left .root` of `threeBodyTree` has reduced mass `threeBodyReducedMass12`. -/
theorem jacobiReducedMass_threeBodyTree_left (m : Fin 3 → ℝ) :
    jacobiReducedMass threeBodyTree (m ∘ threeBodyTree.leafLabel) (.left .root) =
      threeBodyReducedMass12 m := by
  simp [threeBodyReducedMass12_def, twoBodyReducedMass_def, clusterMass_def]
/-- The root vertex `.root` of `threeBodyTree` has reduced mass `threeBodyReducedMass123`. -/
theorem jacobiReducedMass_threeBodyTree_root (m : Fin 3 → ℝ) :
    jacobiReducedMass threeBodyTree (m ∘ threeBodyTree.leafLabel) .root =
      threeBodyReducedMass123 m := by simp [threeBodyReducedMass123_def, clusterMass_def]
/-- Agreement of `jacobiCoord` on `threeBodyTree` at `.left .root` with `threeBodyJacobiCoord1`. -/
theorem jacobiCoord_threeBodyTree_left {m : Fin 3 → ℝ} (hm₀ : m 0 ≠ 0) (hm₁ : m 1 ≠ 0)
    (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    jacobiCoord threeBodyTree (m ∘ threeBodyTree.leafLabel)
        (r ∘ threeBodyTree.leafLabel) (.left .root) = threeBodyJacobiCoord1 r := by
  simp [threeBodyJacobiCoord1_def, clusterBarycenter_def, clusterMass_def,
    inv_smul_smul₀ hm₀, inv_smul_smul₀ hm₁]
/-- Agreement of `jacobiCoord` on `threeBodyTree` at `.root` with `threeBodyJacobiCoord2`. -/
theorem jacobiCoord_threeBodyTree_root {m : Fin 3 → ℝ} (hm₂ : m 2 ≠ 0)
    (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    jacobiCoord threeBodyTree (m ∘ threeBodyTree.leafLabel)
        (r ∘ threeBodyTree.leafLabel) .root = threeBodyJacobiCoord2 m r := by
  simp [threeBodyJacobiCoord2_def, twoBodyCM_def, clusterBarycenter_def, clusterMass_def,
    inv_smul_smul₀ hm₂]
/-- Pairwise difference `r 2 - r 1` expressed purely in terms of `(ρ₁, ρ₂)`. -/
theorem threeBody_diff_two_one {m : Fin 3 → ℝ} (hM₁₂ : m 0 + m 1 ≠ 0)
    (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    r 2 - r 1 = threeBodyJacobiCoord2 m r - (m 0 / (m 0 + m 1)) • threeBodyJacobiCoord1 r := by
  nth_rw 1 [← twoBody_second_eq_cm_add_rel hM₁₂ (r 0) (r 1)]
  rw [threeBodyJacobiCoord2_def, threeBodyJacobiCoord1_def, twoBodyRel_def]; abel
/-- Pairwise difference `r 0 - r 2` expressed purely in terms of `(ρ₁, ρ₂)`. -/
theorem threeBody_diff_zero_two {m : Fin 3 → ℝ} (hM₁₂ : m 0 + m 1 ≠ 0)
    (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    r 0 - r 2 = -threeBodyJacobiCoord2 m r - (m 1 / (m 0 + m 1)) • threeBodyJacobiCoord1 r := by
  nth_rw 1 [← twoBody_first_eq_cm_sub_rel hM₁₂ (r 0) (r 1)]
  rw [threeBodyJacobiCoord2_def, threeBodyJacobiCoord1_def, twoBodyRel_def]; abel
/-- Three-body Jacobi Hamiltonian decomposition for positive particle masses. -/
theorem threeBodyHamiltonian_eq_jacobi {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyHamiltonian m V r p =
      ‖threeBodyJacobiMomentum1 m p‖ ^ 2 / (2 * threeBodyReducedMass12 m) +
        ‖threeBodyJacobiMomentum2 m p‖ ^ 2 / (2 * threeBodyReducedMass123 m) +
        ‖threeBodyCMMomentum p‖ ^ 2 / (2 * totalMass m) +
        V (threeBodyJacobiCoord1 r)
          (threeBodyJacobiCoord2 m r - (m 0 / (m 0 + m 1)) • threeBodyJacobiCoord1 r)
          (-threeBodyJacobiCoord2 m r - (m 1 / (m 0 + m 1)) • threeBodyJacobiCoord1 r) := by
  let e := threeBodyTree.leafEquivFin (by decide) (by decide)
  have hkin_sum : (∑ i : Fin 3, ‖p i‖ ^ 2 / (2 * m i)) =
      ∑ ℓ : threeBodyTree.LeafNode,
        ‖(p ∘ threeBodyTree.leafLabel) ℓ‖ ^ 2 / (2 * (m ∘ threeBodyTree.leafLabel) ℓ) := by
    simpa [e] using (Equiv.sum_comp e (fun i ↦ ‖p i‖ ^ 2 / (2 * m i))).symm
  have hp_sum : (∑ ℓ : threeBodyTree.LeafNode, (p ∘ threeBodyTree.leafLabel) ℓ) =
      threeBodyCMMomentum p := by rw [threeBodyCMMomentum_def]; simpa [e] using Equiv.sum_comp e p
  have hm_sum : clusterMass Finset.univ (m ∘ threeBodyTree.leafLabel) = totalMass m :=
    clusterMass_univ_comp_equiv e m
  have hint_sum :
      (∑ v : threeBodyTree.InternalNode,
          ‖jacobiMomentum threeBodyTree (m ∘ threeBodyTree.leafLabel)
              (p ∘ threeBodyTree.leafLabel) v‖ ^ 2 /
            (2 * jacobiReducedMass threeBodyTree (m ∘ threeBodyTree.leafLabel) v)) =
        ‖threeBodyJacobiMomentum2 m p‖ ^ 2 / (2 * threeBodyReducedMass123 m) +
          ‖threeBodyJacobiMomentum1 m p‖ ^ 2 / (2 * threeBodyReducedMass12 m) := by
    simp only [sum_internalNode_branch, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [jacobiReducedMass_threeBodyTree_root, jacobiReducedMass_threeBodyTree_left]
    simp [threeBodyJacobiMomentum1_def, threeBodyJacobiMomentum2_def, twoBodyRelMomentum_def,
      clusterMass_def]
  have hM₁₂ : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  rw [threeBodyHamiltonian_def, hkin_sum,
    sum_norm_sq_div_two_mul_mass_eq_jacobi threeBodyTree
      (m := m ∘ threeBodyTree.leafLabel) (fun ℓ ↦ hm (threeBodyTree.leafLabel ℓ))
      (p ∘ threeBodyTree.leafLabel),
    hp_sum, hm_sum, hint_sum, ← threeBodyJacobiCoord1_def,
    threeBody_diff_two_one hM₁₂, threeBody_diff_zero_two hM₁₂]; ring
/-- Counterexample refuting equality when `m 0` replaces `m 2` in the third kinetic denominator:
for positive masses `m = ![1, 1, 2]` and momenta `p = ![0, 0, EuclideanSpace.single 0 1]`, the sum
`‖p 0‖²/(2 m 0) + ‖p 1‖²/(2 m 1) + ‖p 2‖²/(2 m 0)` equals `1 / 2`, whereas the three-body Jacobi
kinetic energy equals `1 / 4`. -/
theorem threeBody_line112_kinetic_ne_jacobi :
    let m : Fin 3 → ℝ := ![1, 1, 2]
    let p : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![0, 0, EuclideanSpace.single 0 1]
    (∀ i, 0 < m i) ∧
      ‖p 0‖ ^ 2 / (2 * m 0) + ‖p 1‖ ^ 2 / (2 * m 1) + ‖p 2‖ ^ 2 / (2 * m 0) = 1 / 2 ∧
      ‖threeBodyJacobiMomentum1 m p‖ ^ 2 / (2 * threeBodyReducedMass12 m) +
        ‖threeBodyJacobiMomentum2 m p‖ ^ 2 / (2 * threeBodyReducedMass123 m) +
        ‖threeBodyCMMomentum p‖ ^ 2 / (2 * totalMass m) = 1 / 4 ∧
      ‖p 0‖ ^ 2 / (2 * m 0) + ‖p 1‖ ^ 2 / (2 * m 1) + ‖p 2‖ ^ 2 / (2 * m 0) ≠
        ‖threeBodyJacobiMomentum1 m p‖ ^ 2 / (2 * threeBodyReducedMass12 m) +
          ‖threeBodyJacobiMomentum2 m p‖ ^ 2 / (2 * threeBodyReducedMass123 m) +
          ‖threeBodyCMMomentum p‖ ^ 2 / (2 * totalMass m) := by
  intro m p
  have hm : ∀ i : Fin 3, 0 < m i := by intro i; fin_cases i <;> simp [m]
  have hprint : ‖p 0‖ ^ 2 / (2 * m 0) + ‖p 1‖ ^ 2 / (2 * m 1) + ‖p 2‖ ^ 2 / (2 * m 0) = 1 / 2 := by
    simp [m, p]
  have hjac : ‖threeBodyJacobiMomentum1 m p‖ ^ 2 / (2 * threeBodyReducedMass12 m) +
      ‖threeBodyJacobiMomentum2 m p‖ ^ 2 / (2 * threeBodyReducedMass123 m) +
      ‖threeBodyCMMomentum p‖ ^ 2 / (2 * totalMass m) = 1 / 4 := by
    have heq := threeBodyHamiltonian_eq_jacobi hm (fun _ _ _ ↦ 0) (fun _ ↦ 0) p
    rw [threeBodyHamiltonian_def, add_zero, add_zero, Fin.sum_univ_three] at heq
    rw [← heq, show p 0 = 0 from rfl, show p 1 = 0 from rfl, show ‖p 2‖ = 1 by simp [p]]
    norm_num [m]
  exact ⟨hm, hprint, hjac, by rw [hprint, hjac]; norm_num⟩
end ThreeBody

/-! ### 3. Recursive N-Body Caterpillar Jacobi Coordinates and Infinite-Mass Limit -/

section CaterpillarAndInfiniteMass
/-- Left-comb binary Jacobi tree on `k + 1` leaves labelled by `f : Fin (k + 1) → α`. -/
def caterpillarTreeAux {α : Type*} : (k : ℕ) → (Fin (k + 1) → α) → BinaryTreeShape α
  | 0, f => .leaf (f 0)
  | k + 1, f => .branch (caterpillarTreeAux k (f ∘ Fin.castSucc)) (.leaf (f (Fin.last (k + 1))))
/-- Recursive `(n + 1)`-body left-comb (caterpillar) binary Jacobi tree on `Fin (n + 1)`. -/
abbrev caterpillarNBodyTree (n : ℕ) : BinaryTreeShape (Fin (n + 1)) := caterpillarTreeAux n id
/-- `caterpillarNBodyTree 0` is `.leaf 0`. -/
theorem caterpillarNBodyTree_zero : caterpillarNBodyTree 0 = .leaf 0 := rfl
/-- `caterpillarNBodyTree 2` coincides definitionally with `threeBodyTree`. -/
theorem caterpillarNBodyTree_two_eq_threeBodyTree : caterpillarNBodyTree 2 = threeBodyTree := rfl
/-- `caterpillarNBodyTree 3` coincides definitionally with `Dynamics.caterpillarFourTree`. -/
theorem caterpillarNBodyTree_three_eq_caterpillarFourTree :
    caterpillarNBodyTree 3 = caterpillarFourTree := rfl
/-- `caterpillarTreeAux k f` has `k` internal branches. -/
@[simp, grind =] theorem numBranches_caterpillarTreeAux {α : Type*} (k : ℕ) (f : Fin (k + 1) → α) :
    (caterpillarTreeAux k f).numBranches = k := by
  induction k with | zero => rfl | succ m ih => simp [caterpillarTreeAux, ih]
/-- `caterpillarNBodyTree n` has `n` internal branches. -/
theorem numBranches_caterpillarNBodyTree (n : ℕ) :
    (caterpillarNBodyTree n).numBranches = n := numBranches_caterpillarTreeAux n id
private lemma sum_leaves_caterpillarTreeAux {α M : Type*} [AddCommMonoid M] :
    ∀ (k : ℕ) (f : Fin (k + 1) → α) (g : α → M),
      (∑ ℓ : (caterpillarTreeAux k f).LeafNode, g ((caterpillarTreeAux k f).leafLabel ℓ)) =
        ∑ i : Fin (k + 1), g (f i)
  | 0, f, g => by
    change (∑ ℓ : (BinaryTreeShape.leaf (f 0)).LeafNode,
      g ((BinaryTreeShape.leaf (f 0)).leafLabel ℓ)) = ∑ i : Fin 1, g (f i); simp
  | k + 1, f, g => by
    change (∑ ℓ : (BinaryTreeShape.branch (caterpillarTreeAux k (f ∘ Fin.castSucc))
        (.leaf (f (Fin.last (k + 1))))).LeafNode,
      g ((BinaryTreeShape.branch _ _).leafLabel ℓ)) = _
    rw [sum_leafNode_branch, Fin.sum_univ_castSucc]
    simp only [BinaryTreeShape.leafLabel_left, BinaryTreeShape.leafLabel_right,
      Finset.univ_unique, Finset.sum_singleton, default_leafNode_eq_here,
      BinaryTreeShape.leafLabel_here]
    rw [sum_leaves_caterpillarTreeAux k (f ∘ Fin.castSucc) g]; rfl
/-- Index in `Fin k` of an internal vertex of `caterpillarTreeAux k f` from bottom to root. -/
def caterpillarAuxInternalToFin {α : Type*} :
    (k : ℕ) → (f : Fin (k + 1) → α) → (caterpillarTreeAux k f).InternalNode → Fin k
  | 0, _, v => by cases v | k + 1, _, .root => Fin.last k | _ + 1, _, .right w => by cases w
  | k + 1, f, .left u => (caterpillarAuxInternalToFin k (f ∘ Fin.castSucc) u).castSucc
/-- Internal vertex of `caterpillarTreeAux k f` corresponding to `j : Fin k`. -/
def caterpillarAuxInternalOfFin {α : Type*} :
    (k : ℕ) → (f : Fin (k + 1) → α) → Fin k → (caterpillarTreeAux k f).InternalNode
  | 0, _, j => j.elim0
  | k + 1, f, j =>
    if h : j.val < k then .left (caterpillarAuxInternalOfFin k (f ∘ Fin.castSucc) ⟨j.val, h⟩)
    else .root
/-- Order-preserving bijection `(caterpillarTreeAux k f).InternalNode ≃ Fin k`. -/
def caterpillarAuxInternalEquiv {α : Type*} (k : ℕ) (f : Fin (k + 1) → α) :
    (caterpillarTreeAux k f).InternalNode ≃ Fin k where
  toFun := caterpillarAuxInternalToFin k f; invFun := caterpillarAuxInternalOfFin k f
  left_inv v := by
    induction k with | zero => cases v | succ m ih => cases v with
      | root => simp only [caterpillarAuxInternalToFin, caterpillarAuxInternalOfFin,
          Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl
      | left u =>
        simp only [caterpillarAuxInternalToFin, caterpillarAuxInternalOfFin, Fin.val_castSucc,
          Fin.is_lt, ↓reduceDIte, Fin.eta, ih]; rfl
      | right w => cases w
  right_inv j := by
    induction k with | zero => exact j.elim0 | succ m ih =>
      by_cases h : j.val < m
      · simp [caterpillarAuxInternalOfFin, h, caterpillarAuxInternalToFin, ih]
      · have hlast : caterpillarAuxInternalOfFin (m + 1) f j = .root := by
          simp only [caterpillarAuxInternalOfFin, h, ↓reduceDIte]; rfl
        rw [hlast]; change Fin.last m = j; ext; simp; omega
/-- Order-preserving bijection `(caterpillarNBodyTree n).InternalNode ≃ Fin n`. -/
abbrev caterpillarInternalEquiv (n : ℕ) : (caterpillarNBodyTree n).InternalNode ≃ Fin n :=
  caterpillarAuxInternalEquiv n id
/-- Prefix mass `M_{1...j+1} = ∑_{i ≤ j.castSucc} mᵢ`. -/
def prefixMass {n : ℕ} (m : Fin (n + 1) → ℝ) (j : Fin n) : ℝ := ∑ i ∈ Finset.Iic j.castSucc, m i
theorem prefixMass_def {n : ℕ} (m : Fin (n + 1) → ℝ) (j : Fin n) :
    prefixMass m j = ∑ i ∈ Finset.Iic j.castSucc, m i := rfl
/-- Strict positivity of `prefixMass m j` for positive masses `∀ i, 0 < m i`. -/
theorem prefixMass_pos {n : ℕ} {m : Fin (n + 1) → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n) :
    0 < prefixMass m j := Finset.sum_pos (fun i _ ↦ hm i) ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩
/-- Recursive reduced mass `μ_{1...j+1, j+2} = M_{1...j+1} m_{j+1} / (M_{1...j+1} + m_{j+1})`. -/
noncomputable def recursiveReducedMass {n : ℕ} (m : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  prefixMass m j * m j.succ / (prefixMass m j + m j.succ)
theorem recursiveReducedMass_def {n : ℕ} (m : Fin (n + 1) → ℝ) (j : Fin n) :
    recursiveReducedMass m j = prefixMass m j * m j.succ / (prefixMass m j + m j.succ) := rfl
/-- Strict positivity of `recursiveReducedMass m j` for positive masses `∀ i, 0 < m i`. -/
theorem recursiveReducedMass_pos {n : ℕ} {m : Fin (n + 1) → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n) :
    0 < recursiveReducedMass m j :=
  div_pos (mul_pos (prefixMass_pos hm j) (hm j.succ)) (add_pos (prefixMass_pos hm j) (hm j.succ))
/-- Prefix barycenter `R_{1...j+1} = (M_{1...j+1})⁻¹ • ∑_{i ≤ j.castSucc} mᵢ • rᵢ`. -/
noncomputable def prefixBarycenter {n : ℕ} (m : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  (prefixMass m j)⁻¹ • ∑ i ∈ Finset.Iic j.castSucc, m i • r i
theorem prefixBarycenter_def {n : ℕ} (m : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    prefixBarycenter m r j = (prefixMass m j)⁻¹ • ∑ i ∈ Finset.Iic j.castSucc, m i • r i := rfl
/-- Recursive Jacobi coordinate `ρ_j = r_{j+1} - R_{1...j+1}`. -/
noncomputable def recursiveJacobiCoord {n : ℕ} (m : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  r j.succ - prefixBarycenter m r j
theorem recursiveJacobiCoord_def {n : ℕ} (m : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    recursiveJacobiCoord m r j = r j.succ - prefixBarycenter m r j := rfl
/-- Recursive conjugate Jacobi momentum `P_j`. -/
noncomputable def recursiveJacobiMomentum {n : ℕ} (m : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  (prefixMass m j + m j.succ)⁻¹ •
    (prefixMass m j • p j.succ - m j.succ • ∑ i ∈ Finset.Iic j.castSucc, p i)
theorem recursiveJacobiMomentum_def {n : ℕ} (m : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    recursiveJacobiMomentum m p j = (prefixMass m j + m j.succ)⁻¹ •
      (prefixMass m j • p j.succ - m j.succ • ∑ i ∈ Finset.Iic j.castSucc, p i) := rfl
private lemma sum_Iic_last_castSucc {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    (∑ i ∈ Finset.Iic (Fin.last n).castSucc, f i) = ∑ i₀ : Fin (n + 1), f i₀.castSucc := by
  have hset : Finset.Iic (Fin.last n).castSucc = Finset.univ.map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
    exact Fin.lastCases (by simp [Fin.le_def])
      (fun _ ↦ by simp [Fin.castSucc_le_castSucc_iff, Fin.le_last]) x
  rw [hset, Finset.sum_map]; rfl
private lemma sum_Iic_castSucc_castSucc {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 2) → M) (j₀ : Fin n) :
    (∑ i ∈ Finset.Iic j₀.castSucc.castSucc, f i) =
      ∑ i₀ ∈ Finset.Iic j₀.castSucc, f i₀.castSucc := by
  have hset : Finset.Iic j₀.castSucc.castSucc = (Finset.Iic j₀.castSucc).map Fin.castSuccEmb := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
    exact Fin.lastCases ⟨fun h ↦ absurd h (not_le_of_gt (Fin.castSucc_lt_last _)),
      fun ⟨i₀, _, hi⟩ ↦ absurd hi (Fin.castSucc_ne_last i₀)⟩
      (fun _ ↦ by simp [Fin.castSucc_le_castSucc_iff]) x
  rw [hset, Finset.sum_map]; rfl
private lemma sum_leftLeaves_caterpillarAux {α M : Type*} [AddCommMonoid M] :
    ∀ (k : ℕ) (f : Fin (k + 1) → α) (j : Fin k) (g : α → M),
      (∑ ℓ ∈ (caterpillarTreeAux k f).leftLeaves (caterpillarAuxInternalOfFin k f j),
          g ((caterpillarTreeAux k f).leafLabel ℓ)) = ∑ i ∈ Finset.Iic j.castSucc, g (f i)
  | 0, _, j, _ => j.elim0
  | k + 1, f, j, g => Fin.lastCases (by
      rw [show caterpillarAuxInternalOfFin (k + 1) f (Fin.last k) = .root by
        simp only [caterpillarAuxInternalOfFin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl]
      dsimp only [caterpillarTreeAux]
      simp only [BinaryTreeShape.leftLeaves_root, Finset.sum_map, Function.Embedding.coeFn_mk,
        BinaryTreeShape.leafLabel_left]
      rw [sum_leaves_caterpillarTreeAux k (f ∘ Fin.castSucc) g, sum_Iic_last_castSucc]; rfl)
    (fun j₀ ↦ by
      rw [show caterpillarAuxInternalOfFin (k + 1) f j₀.castSucc =
          .left (caterpillarAuxInternalOfFin k (f ∘ Fin.castSucc) j₀) by
        simp only [caterpillarAuxInternalOfFin, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
          Fin.eta]; rfl]
      dsimp only [caterpillarTreeAux]
      simp only [BinaryTreeShape.leftLeaves_left, Finset.sum_map, Function.Embedding.coeFn_mk,
        BinaryTreeShape.leafLabel_left]
      rw [sum_leftLeaves_caterpillarAux k (f ∘ Fin.castSucc) j₀ g, sum_Iic_castSucc_castSucc]
      rfl) j
private lemma sum_rightLeaves_caterpillarAux {α M : Type*} [AddCommMonoid M] :
    ∀ (k : ℕ) (f : Fin (k + 1) → α) (j : Fin k) (g : α → M),
      (∑ ℓ ∈ (caterpillarTreeAux k f).rightLeaves (caterpillarAuxInternalOfFin k f j),
          g ((caterpillarTreeAux k f).leafLabel ℓ)) = g (f j.succ)
  | 0, _, j, _ => j.elim0
  | k + 1, f, j, g => Fin.lastCases (by
      rw [show caterpillarAuxInternalOfFin (k + 1) f (Fin.last k) = .root by
        simp only [caterpillarAuxInternalOfFin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl]
      dsimp only [caterpillarTreeAux]; simp [Fin.succ_last])
    (fun j₀ ↦ by
      rw [show caterpillarAuxInternalOfFin (k + 1) f j₀.castSucc =
          .left (caterpillarAuxInternalOfFin k (f ∘ Fin.castSucc) j₀) by
        simp only [caterpillarAuxInternalOfFin, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
          Fin.eta]; rfl]
      dsimp only [caterpillarTreeAux]
      simp only [BinaryTreeShape.rightLeaves_left, Finset.sum_map, Function.Embedding.coeFn_mk,
        BinaryTreeShape.leafLabel_left]
      rw [sum_rightLeaves_caterpillarAux k (f ∘ Fin.castSucc) j₀ g, Fin.succ_castSucc]; rfl) j
/-- Exact agreement between `jacobiReducedMass` on `caterpillarNBodyTree n` and
`recursiveReducedMass`. -/
theorem jacobiReducedMass_caterpillarNBodyTree {n : ℕ} (m : Fin (n + 1) → ℝ) (j : Fin n) :
    jacobiReducedMass (caterpillarNBodyTree n) (m ∘ (caterpillarNBodyTree n).leafLabel)
        ((caterpillarInternalEquiv n).symm j) = recursiveReducedMass m j := by
  rw [jacobiReducedMass_def, jacobiLeftMass_def, jacobiRightMass_def, clusterMass_def,
    clusterMass_def, recursiveReducedMass_def, prefixMass_def]
  exact congr_arg₂ (fun a b ↦ a * b / (a + b))
    (sum_leftLeaves_caterpillarAux n id j m) (sum_rightLeaves_caterpillarAux n id j m)
/-- Exact agreement between `jacobiCoord` on `caterpillarNBodyTree n` and `recursiveJacobiCoord`
under positive particle masses. -/
theorem jacobiCoord_caterpillarNBodyTree {n : ℕ} {m : Fin (n + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    jacobiCoord (caterpillarNBodyTree n) (m ∘ (caterpillarNBodyTree n).leafLabel)
        (r ∘ (caterpillarNBodyTree n).leafLabel) ((caterpillarInternalEquiv n).symm j) =
      recursiveJacobiCoord m r j := by
  have hsymm : (caterpillarInternalEquiv n).symm j = caterpillarAuxInternalOfFin n id j := rfl
  rw [hsymm, jacobiCoord_def, clusterBarycenter_def, clusterBarycenter_def, clusterMass_def,
    clusterMass_def, recursiveJacobiCoord_def, prefixBarycenter_def, prefixMass_def]
  have hLmass := sum_leftLeaves_caterpillarAux n id j m
  have hRmass := sum_rightLeaves_caterpillarAux n id j m
  have hLvec := sum_leftLeaves_caterpillarAux n id j (fun i ↦ m i • r i)
  have hRvec := sum_rightLeaves_caterpillarAux n id j (fun i ↦ m i • r i)
  simp only [Function.comp_apply, id_eq] at hLmass hRmass hLvec hRvec ⊢
  rw [hLmass, hRmass, hLvec, hRvec, inv_smul_smul₀ (hm j.succ).ne']
/-- Exact agreement between `jacobiMomentum` on `caterpillarNBodyTree n` and
`recursiveJacobiMomentum`. -/
theorem jacobiMomentum_caterpillarNBodyTree {n : ℕ} (m : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    jacobiMomentum (caterpillarNBodyTree n) (m ∘ (caterpillarNBodyTree n).leafLabel)
        (p ∘ (caterpillarNBodyTree n).leafLabel) ((caterpillarInternalEquiv n).symm j) =
      recursiveJacobiMomentum m p j := by
  have hsymm : (caterpillarInternalEquiv n).symm j = caterpillarAuxInternalOfFin n id j := rfl
  rw [hsymm, jacobiMomentum_def, jacobiLeftMass_def, jacobiRightMass_def, clusterMass_def,
    clusterMass_def, recursiveJacobiMomentum_def, prefixMass_def]
  have hLmass := sum_leftLeaves_caterpillarAux n id j m
  have hRmass := sum_rightLeaves_caterpillarAux n id j m
  have hLp := sum_leftLeaves_caterpillarAux n id j p
  have hRp := sum_rightLeaves_caterpillarAux n id j p
  simp only [Function.comp_apply, id_eq] at hLmass hRmass hLp hRp ⊢
  rw [hLmass, hRmass, hLp, hRp]
/-- Kinematic velocity relation `P_j(m v) = μ_{1...j+1, j+2} ρ_j(v)` for recursive Jacobi
momenta. -/
theorem recursiveJacobiMomentum_velocity {n : ℕ} {m : Fin (n + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    recursiveJacobiMomentum m (fun i ↦ m i • v i) j =
      recursiveReducedMass m j • recursiveJacobiCoord m v j := by
  rw [← jacobiMomentum_caterpillarNBodyTree, ← jacobiReducedMass_caterpillarNBodyTree,
    ← jacobiCoord_caterpillarNBodyTree hm]
  exact jacobiMomentum_velocity (caterpillarNBodyTree n) (fun ℓ ↦ hm _)
    (v ∘ (caterpillarNBodyTree n).leafLabel) _
/-- Full `(n + 1)`-body kinetic energy decomposition in recursive caterpillar Jacobi momenta. -/
theorem sum_norm_sq_div_two_mul_mass_eq_recursiveJacobi {n : ℕ} {m : Fin (n + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin (n + 1), ‖p i‖ ^ 2 / (2 * m i)) =
      (∑ j : Fin n, ‖recursiveJacobiMomentum m p j‖ ^ 2 / (2 * recursiveReducedMass m j)) +
        ‖∑ i : Fin (n + 1), p i‖ ^ 2 / (2 * totalMass m) := by
  let t := caterpillarNBodyTree n
  have hkin : (∑ i : Fin (n + 1), ‖p i‖ ^ 2 / (2 * m i)) =
      ∑ ℓ : t.LeafNode, ‖(p ∘ t.leafLabel) ℓ‖ ^ 2 / (2 * (m ∘ t.leafLabel) ℓ) :=
    (sum_leaves_caterpillarTreeAux n id (fun i ↦ ‖p i‖ ^ 2 / (2 * m i))).symm
  have hp_sum : (∑ ℓ : t.LeafNode, (p ∘ t.leafLabel) ℓ) = ∑ i : Fin (n + 1), p i :=
    sum_leaves_caterpillarTreeAux n id p
  have hm_sum : clusterMass Finset.univ (m ∘ t.leafLabel) = totalMass m := by
    rw [clusterMass_def, totalMass_def]; exact sum_leaves_caterpillarTreeAux n id m
  have hint : (∑ v : t.InternalNode,
        ‖jacobiMomentum t (m ∘ t.leafLabel) (p ∘ t.leafLabel) v‖ ^ 2 /
          (2 * jacobiReducedMass t (m ∘ t.leafLabel) v)) =
      ∑ j : Fin n, ‖recursiveJacobiMomentum m p j‖ ^ 2 / (2 * recursiveReducedMass m j) := by
    rw [← (caterpillarInternalEquiv n).symm.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [jacobiMomentum_caterpillarNBodyTree, jacobiReducedMass_caterpillarNBodyTree]
  rw [hkin, sum_norm_sq_div_two_mul_mass_eq_jacobi t (m := m ∘ t.leafLabel)
    (fun ℓ ↦ hm (t.leafLabel ℓ)) (p ∘ t.leafLabel), hp_sum, hm_sum, hint, add_comm]
/-- Center-of-mass-reduced recursive `N`-body Hamiltonian formula. -/
theorem caterpillarHamiltonian_eq_recursiveJacobi {n : ℕ} {m : Fin (n + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (V : (Fin n → EuclideanSpace ℝ (Fin 3)) → ℝ)
    {r p : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} (hcm : ∑ i : Fin (n + 1), p i = 0) :
    (∑ i : Fin (n + 1), ‖p i‖ ^ 2 / (2 * m i)) + V (recursiveJacobiCoord m r) =
      (∑ j : Fin n, ‖recursiveJacobiMomentum m p j‖ ^ 2 / (2 * recursiveReducedMass m j)) +
        V (recursiveJacobiCoord m r) := by
  rw [sum_norm_sq_div_two_mul_mass_eq_recursiveJacobi hm p, hcm]; simp
private lemma sum_Iic_cons {n : ℕ} {M : Type*} [AddCommMonoid M]
    (x₀ : M) (x : Fin n → M) (j : Fin n) :
    (∑ i ∈ Finset.Iic j.castSucc, Fin.cons (α := fun _ ↦ M) x₀ x i) =
      x₀ + ∑ k ∈ Finset.Iio j, x k := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hset : Finset.Iic j.castSucc = insert (0 : Fin (n + 1)) ((Finset.Iio j).map emb) := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_map, Finset.mem_Iio, emb,
      Function.Embedding.coeFn_mk]
    exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.succ_le_castSucc_iff]) i
  rw [hset, Finset.sum_insert (by simp [emb]), Finset.sum_map]; simp [emb]
private lemma tendsto_add_div_add_atTop {a b : ℝ} (hab : 0 ≤ a + b) :
    Filter.Tendsto (fun M₀ : ℝ ↦ (M₀ + a) / (M₀ + (a + b))) Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun M₀ : ℝ ↦ (M₀ + (a + b))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  have hlim : Filter.Tendsto (fun M₀ : ℝ ↦ 1 - b * (M₀ + (a + b))⁻¹) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul b)
  refine hlim.congr' ((Filter.eventually_gt_atTop 0).mono fun M₀ hM₀ ↦ ?_)
  have hden : M₀ + (a + b) ≠ 0 := by linarith
  field_simp [hden]; ring
/-- Infinite-mass limit of `prefixBarycenter` as `M₀ → +∞`. -/
theorem tendsto_prefixBarycenter_atTop {n : ℕ} {m_rest : Fin n → ℝ}
    (hm_rest : ∀ k, 0 < m_rest k) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    Filter.Tendsto (fun M₀ : ℝ ↦ prefixBarycenter (Fin.cons (α := fun _ ↦ ℝ) M₀ m_rest) r j)
      Filter.atTop (𝓝 (r 0)) := by
  set C : ℝ := ∑ k ∈ Finset.Iio j, m_rest k
  set S : EuclideanSpace ℝ (Fin 3) := ∑ k ∈ Finset.Iio j, m_rest k • r k.succ
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ (hm_rest k).le
  have hrat : Filter.Tendsto (fun M₀ : ℝ ↦ M₀ / (M₀ + C)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_add_div_add_atTop (a := 0) (b := C) (by linarith)
  have hinv : Filter.Tendsto (fun M₀ : ℝ ↦ (M₀ + C)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  have hcomb : Filter.Tendsto (fun M₀ : ℝ ↦ (M₀ / (M₀ + C)) • r 0 + (M₀ + C)⁻¹ • S)
      Filter.atTop (𝓝 (r 0)) := by simpa using (hrat.smul_const (r 0)).add (hinv.smul_const S)
  refine hcomb.congr' ((Filter.eventually_gt_atTop 0).mono fun M₀ _ ↦ ?_); dsimp only; symm
  have hcons : (fun i : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ ℝ) M₀ m_rest i • r i) =
      Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 3))
        (M₀ • r 0) (fun k : Fin n ↦ m_rest k • r k.succ) := by
    ext i k; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [prefixBarycenter_def, prefixMass_def, sum_Iic_cons, hcons, sum_Iic_cons, smul_add, smul_smul,
    inv_mul_eq_div]
/-- Infinite-mass limit `ρ_j → r j.succ - r 0` as `M₀ → +∞`. -/
theorem tendsto_recursiveJacobiCoord_atTop {n : ℕ} {m_rest : Fin n → ℝ}
    (hm_rest : ∀ k, 0 < m_rest k) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    Filter.Tendsto (fun M₀ : ℝ ↦ recursiveJacobiCoord (Fin.cons (α := fun _ ↦ ℝ) M₀ m_rest) r j)
      Filter.atTop (𝓝 (r j.succ - r 0)) :=
  tendsto_const_nhds.sub (tendsto_prefixBarycenter_atTop hm_rest r j)
/-- Infinite-mass limit `μ_{1...j+1, j+2} → m_rest j` as `M₀ → +∞`. -/
theorem tendsto_recursiveReducedMass_atTop {n : ℕ} {m_rest : Fin n → ℝ}
    (hm_rest : ∀ k, 0 < m_rest k) (j : Fin n) :
    Filter.Tendsto (fun M₀ : ℝ ↦ recursiveReducedMass (Fin.cons (α := fun _ ↦ ℝ) M₀ m_rest) j)
      Filter.atTop (𝓝 (m_rest j)) := by
  set C : ℝ := ∑ k ∈ Finset.Iio j, m_rest k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ (hm_rest k).le
  have hrat := tendsto_add_div_add_atTop (a := C) (b := m_rest j) (by linarith [hm_rest j])
  have hprod : Filter.Tendsto (fun M₀ : ℝ ↦ ((M₀ + C) / (M₀ + (C + m_rest j))) * m_rest j)
      Filter.atTop (𝓝 (m_rest j)) := by simpa using hrat.mul_const (m_rest j)
  refine hprod.congr' (Filter.Eventually.of_forall fun M₀ ↦ ?_); dsimp only
  rw [recursiveReducedMass_def, prefixMass_def, sum_Iic_cons, Fin.cons_succ]; ring
end CaterpillarAndInfiniteMass

/-! ### 4. (3N - 3)-Dimensional Euclidean Stacking, General Jacobi Trees, and 4-Body Witness -/

section EuclideanStacking
/-- Stack an `ι`-indexed family of `3`D Euclidean vectors into `EuclideanSpace ℝ (ι × Fin 3)`. -/
def stackThreeDim {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (ι × Fin 3) := WithLp.toLp 2 (fun p ↦ u p.1 p.2)
theorem stackThreeDim_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) :
    stackThreeDim u = WithLp.toLp 2 (fun p ↦ u p.1 p.2) := rfl
@[simp, grind =] theorem stackThreeDim_apply {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (p : ι × Fin 3) : stackThreeDim u p = u p.1 p.2 := rfl
/-- Unstack a vector in `EuclideanSpace ℝ (ι × Fin 3)` back into `ι → EuclideanSpace ℝ (Fin 3)`. -/
def unstackThreeDim {ι : Type*} (x : EuclideanSpace ℝ (ι × Fin 3)) :
    ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 (fun k ↦ x (i, k))
theorem unstackThreeDim_def {ι : Type*} (x : EuclideanSpace ℝ (ι × Fin 3)) :
    unstackThreeDim x = fun i ↦ WithLp.toLp 2 (fun k ↦ x (i, k)) := rfl
@[simp, grind =] theorem unstackThreeDim_apply {ι : Type*} (x : EuclideanSpace ℝ (ι × Fin 3))
    (i : ι) (k : Fin 3) : unstackThreeDim x i k = x (i, k) := rfl
@[simp, grind =] theorem unstackThreeDim_stackThreeDim {ι : Type*}
    (u : ι → EuclideanSpace ℝ (Fin 3)) : unstackThreeDim (stackThreeDim u) = u := by ext i k; rfl
@[simp, grind =] theorem stackThreeDim_unstackThreeDim {ι : Type*}
    (x : EuclideanSpace ℝ (ι × Fin 3)) : stackThreeDim (unstackThreeDim x) = x := by
  ext ⟨i, k⟩; rfl
/-- Linear equivalence `(ι → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 3)`. -/
def stackThreeDimLinearEquiv (ι : Type*) :
    (ι → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 3) where
  toFun := stackThreeDim; invFun := unstackThreeDim
  map_add' _ _ := by ext ⟨i, k⟩; rfl
  map_smul' _ _ := by ext ⟨i, k⟩; rfl
  left_inv := unstackThreeDim_stackThreeDim; right_inv := stackThreeDim_unstackThreeDim
@[simp, grind =] theorem stackThreeDimLinearEquiv_apply {ι : Type*}
    (u : ι → EuclideanSpace ℝ (Fin 3)) : stackThreeDimLinearEquiv ι u = stackThreeDim u := rfl
@[simp, grind =] theorem stackThreeDimLinearEquiv_symm_apply {ι : Type*}
    (x : EuclideanSpace ℝ (ι × Fin 3)) :
    (stackThreeDimLinearEquiv ι).symm x = unstackThreeDim x := rfl
@[simp, grind =] theorem stackThreeDim_add {ι : Type*} (u w : ι → EuclideanSpace ℝ (Fin 3)) :
    stackThreeDim (u + w) = stackThreeDim u + stackThreeDim w :=
  (stackThreeDimLinearEquiv ι).map_add u w
@[simp, grind =] theorem stackThreeDim_smul {ι : Type*} (c : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin 3)) : stackThreeDim (c • u) = c • stackThreeDim u :=
  (stackThreeDimLinearEquiv ι).map_smul c u
local instance instContinuousSMulEuclideanSpace (α : Type*) :
    ContinuousSMul ℝ (EuclideanSpace ℝ α) :=
  (PiLp.homeomorph 2 (fun _ : α ↦ ℝ)).isInducing.continuousSMul continuous_id fun {_ _} ↦ rfl

section FiniteStacking
variable {ι : Type*} [Finite ι]
/-- Time derivative of `τ ↦ stackThreeDim (u τ)` in `HasDerivAt` form. -/
theorem hasDerivAt_stackThreeDim {u : ℝ → ι → EuclideanSpace ℝ (Fin 3)}
    {u' : ι → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) s) :
    HasDerivAt (fun τ ↦ stackThreeDim (u τ)) (stackThreeDim u') s := by
  have := Fintype.ofFinite ι
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  rintro ⟨i, k⟩
  exact ((hasFDerivWithinAt_euclidean.mp
    (hasDerivWithinAt_univ.mpr (hu i)).hasFDerivWithinAt k)).congr_fderiv (by ext; simp)
/-- Time derivative of `τ ↦ stackThreeDim (u τ)` in `deriv` form. -/
theorem deriv_stackThreeDim {u : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (fun τ ↦ u τ i) s) :
    deriv (fun τ ↦ stackThreeDim (u τ)) s = stackThreeDim (fun i ↦ deriv (fun τ ↦ u τ i) s) := by
  have := Fintype.ofFinite ι
  exact (hasDerivAt_stackThreeDim fun i ↦ (hu i).hasDerivAt).deriv
end FiniteStacking

section FintypeStacking
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Squared Euclidean norm of `stackThreeDim u` equals `∑ i, ‖u i‖²`. -/
@[simp, grind =] theorem norm_stackThreeDim_sq (u : ι → EuclideanSpace ℝ (Fin 3)) :
    ‖stackThreeDim u‖ ^ 2 = ∑ i : ι, ‖u i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ (EuclideanSpace.real_norm_sq_eq (u i)).symm
/-- Euclidean inner product of `stackThreeDim u` and `stackThreeDim w` equals `∑ i, ⟪u i, w i⟫`. -/
@[simp, grind =] theorem inner_stackThreeDim (u w : ι → EuclideanSpace ℝ (Fin 3)) :
    ⟪stackThreeDim u, stackThreeDim w⟫_ℝ = ∑ i : ι, ⟪u i, w i⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, stackThreeDim_apply]
variable (ι) in
/-- Linear isometric equivalence between `PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 3))` and
`EuclideanSpace ℝ (ι × Fin 3)`. -/
noncomputable def stackThreeDimIsometryEquiv :
    PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin 3) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 3))).trans
    (stackThreeDimLinearEquiv ι)
  norm_map' u := by
    simp only [LinearEquiv.trans_apply, WithLp.coe_linearEquiv, stackThreeDimLinearEquiv_apply]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_stackThreeDim_sq, PiLp.norm_sq_eq_of_L2]
@[simp, grind =] theorem stackThreeDimIsometryEquiv_apply
    (u : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 3))) :
    stackThreeDimIsometryEquiv ι u = stackThreeDim (WithLp.ofLp u) := rfl
/-- Coordinate-reindexing linear isometric equivalence on `EuclideanSpace ℝ`. -/
noncomputable def reindexEuclideanEquiv (e : ι ≃ κ) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
theorem reindexEuclideanEquiv_def (e : ι ≃ κ) :
    reindexEuclideanEquiv e = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e := rfl
@[simp, grind =] theorem reindexEuclideanEquiv_apply (e : ι ≃ κ)
    (x : EuclideanSpace ℝ ι) (k : κ) : reindexEuclideanEquiv e x k = x (e.symm k) := rfl
@[simp, grind =] theorem reindexEuclideanEquiv_symm (e : ι ≃ κ) :
    (reindexEuclideanEquiv e).symm = reindexEuclideanEquiv e.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm e
/-- Evaluating `reindexEuclideanEquiv e x` at `e i` recovers `x i`. -/
@[grind =] theorem reindexEuclideanEquiv_apply_same (e : ι ≃ κ)
    (x : EuclideanSpace ℝ ι) (i : ι) : reindexEuclideanEquiv e x (e i) = x i := by simp
end FintypeStacking

/-- Canonical order-preserving bijection `t.InternalNode ≃ Fin t.numBranches`. -/
def internalNodeEquivFin {α : Type*} :
    (t : BinaryTreeShape α) → t.InternalNode ≃ Fin t.numBranches
  | .leaf _ => { toFun := isEmptyElim, invFun := Fin.elim0
                 left_inv := isEmptyElim, right_inv := fun j ↦ j.elim0 }
  | .branch l r =>
    (BinaryTreeShape.internalEquivUnitSum l r).trans <|
      (Equiv.sumCongr finOneEquiv.symm
        (Equiv.sumCongr (internalNodeEquivFin l) (internalNodeEquivFin r))).trans <|
        (Equiv.sumAssoc (Fin 1) (Fin l.numBranches) (Fin r.numBranches)).symm.trans <|
          (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans <|
            finSumFinEquiv.trans (finCongr (by simp [BinaryTreeShape.numBranches_branch]; omega))
/-- Canonical index bijection `(t.InternalNode × Fin 3) ≃ Fin (3 * (N - 1))`. -/
def internalProdThreeEquivFin {α : Type*} (t : BinaryTreeShape α) {N : ℕ}
    (hbr : t.numBranches = N - 1) : (t.InternalNode × Fin 3) ≃ Fin (3 * (N - 1)) :=
  (((internalNodeEquivFin t).trans (finCongr hbr)).prodCongr (Equiv.refl (Fin 3))).trans <|
    finProdFinEquiv.trans (finCongr (Nat.mul_comm (N - 1) 3))
/-- Linear isometric equivalence onto `EuclideanSpace ℝ (Fin (3 * (N - 1)))`. -/
noncomputable def jacobiSpaceEquivFin {α : Type*} (t : BinaryTreeShape α) {N : ℕ}
    (hbr : t.numBranches = N - 1) :
    EuclideanSpace ℝ (t.InternalNode × Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * (N - 1))) :=
  reindexEuclideanEquiv (internalProdThreeEquivFin t hbr)
/-- Dimension `3 * N - 3` of `EuclideanSpace ℝ (t.InternalNode × Fin 3)` for `2 ≤ N`. -/
theorem finrank_jacobiSpace_eq {α : Type*} (t : BinaryTreeShape α) {N : ℕ} (hN : 2 ≤ N)
    (hbr : t.numBranches = N - 1) :
    Module.finrank ℝ (EuclideanSpace ℝ (t.InternalNode × Fin 3)) = 3 * N - 3 := by
  rw [(jacobiSpaceEquivFin t hbr).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]; omega
/-- Stacked mass-weighted Jacobi coordinate `ρ_MW`. -/
noncomputable def stackedMassWeightedCoord {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (q : t.LeafNode → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (t.InternalNode × Fin 3) :=
  stackThreeDim (massWeightedJacobiCoord t m (treeReducedMass t m) q)
theorem stackedMassWeightedCoord_def {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (q : t.LeafNode → EuclideanSpace ℝ (Fin 3)) :
    stackedMassWeightedCoord t m q =
      stackThreeDim (massWeightedJacobiCoord t m (treeReducedMass t m) q) := rfl
@[simp, grind =] theorem stackedMassWeightedCoord_apply {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (q : t.LeafNode → EuclideanSpace ℝ (Fin 3))
    (p : t.InternalNode × Fin 3) :
    stackedMassWeightedCoord t m q p =
      massWeightedJacobiCoord t m (treeReducedMass t m) q p.1 p.2 := rfl
/-- Stacked mass-weighted conjugate Jacobi momentum `P_MW`. -/
noncomputable def stackedMassWeightedMomentum {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (p : t.LeafNode → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (t.InternalNode × Fin 3) :=
  stackThreeDim (massWeightedJacobiMomentum t m (treeReducedMass t m) p)
theorem stackedMassWeightedMomentum_def {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (p : t.LeafNode → EuclideanSpace ℝ (Fin 3)) :
    stackedMassWeightedMomentum t m p =
      stackThreeDim (massWeightedJacobiMomentum t m (treeReducedMass t m) p) := rfl
@[simp, grind =] theorem stackedMassWeightedMomentum_apply {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (p : t.LeafNode → EuclideanSpace ℝ (Fin 3))
    (idx : t.InternalNode × Fin 3) :
    stackedMassWeightedMomentum t m p idx =
      massWeightedJacobiMomentum t m (treeReducedMass t m) p idx.1 idx.2 := rfl
/-- Mass-weighted `N`-body kinetic energy splitting. -/
theorem sum_norm_sq_div_two_mul_mass_eq_stackedMassWeighted {α : Type*} (t : BinaryTreeShape α)
    {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) (p : t.LeafNode → EuclideanSpace ℝ (Fin 3)) :
    (∑ ℓ : t.LeafNode, ‖p ℓ‖ ^ 2 / (2 * m ℓ)) =
      ‖∑ ℓ : t.LeafNode, p ℓ‖ ^ 2 / (2 * clusterMass Finset.univ m) +
        ‖stackedMassWeightedMomentum t m p‖ ^ 2 / (2 * treeReducedMass t m) := by
  rw [sum_norm_sq_div_two_mul_mass_eq_jacobi t hm p,
    sum_norm_sq_div_two_mul_jacobiReducedMass_eq t hm (treeReducedMass_pos t hm) p,
    stackedMassWeightedMomentum_def, norm_stackThreeDim_sq]
/-- Center-of-mass Hamiltonian reduction to `oneBodyHamiltonian`. -/
theorem nBodyHamiltonian_eq_oneBodyHamiltonian_of_cm_zero {α : Type*} (t : BinaryTreeShape α)
    {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (V_MW : EuclideanSpace ℝ (t.InternalNode × Fin 3) → ℝ)
    (q : t.LeafNode → EuclideanSpace ℝ (Fin 3))
    {p : t.LeafNode → EuclideanSpace ℝ (Fin 3)} (hcm : ∑ ℓ : t.LeafNode, p ℓ = 0) :
    (∑ ℓ : t.LeafNode, ‖p ℓ‖ ^ 2 / (2 * m ℓ)) + V_MW (stackedMassWeightedCoord t m q) =
      oneBodyHamiltonian (treeReducedMass t m) V_MW
        (stackedMassWeightedCoord t m q) (stackedMassWeightedMomentum t m p) := by
  rw [sum_norm_sq_div_two_mul_mass_eq_stackedMassWeighted t hm p, hcm, oneBodyHamiltonian_def]; simp
/-- Transported `(3 N - 3)`D one-body Hamiltonian in `EuclideanSpace ℝ (Fin (3 * (N - 1)))`. -/
theorem nBodyHamiltonian_eq_oneBodyHamiltonian_fin {α : Type*} (t : BinaryTreeShape α) {N : ℕ}
    (hbr : t.numBranches = N - 1) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (V_fin : EuclideanSpace ℝ (Fin (3 * (N - 1))) → ℝ)
    (q : t.LeafNode → EuclideanSpace ℝ (Fin 3))
    {p : t.LeafNode → EuclideanSpace ℝ (Fin 3)} (hcm : ∑ ℓ : t.LeafNode, p ℓ = 0) :
    (∑ ℓ : t.LeafNode, ‖p ℓ‖ ^ 2 / (2 * m ℓ)) +
        V_fin (jacobiSpaceEquivFin t hbr (stackedMassWeightedCoord t m q)) =
      oneBodyHamiltonian (treeReducedMass t m) V_fin
        (jacobiSpaceEquivFin t hbr (stackedMassWeightedCoord t m q))
        (jacobiSpaceEquivFin t hbr (stackedMassWeightedMomentum t m p)) := by
  rw [nBodyHamiltonian_eq_oneBodyHamiltonian_of_cm_zero t hm
      (fun x ↦ V_fin (jacobiSpaceEquivFin t hbr x)) q hcm,
    oneBodyHamiltonian_def, oneBodyHamiltonian_def, LinearIsometryEquiv.norm_map]
private lemma hasDerivAt_massWeightedJacobiCoord {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) (μ : ℝ) {q : ℝ → t.LeafNode → EuclideanSpace ℝ (Fin 3)}
    {q' : t.LeafNode → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hq : ∀ ℓ, HasDerivAt (fun τ ↦ q τ ℓ) (q' ℓ) s) (v : t.InternalNode) :
    HasDerivAt (fun τ ↦ massWeightedJacobiCoord t m μ (q τ) v)
      (massWeightedJacobiCoord t m μ q' v) s := by
  have hbary (u : Finset t.LeafNode) :
      HasDerivAt (fun τ ↦ clusterBarycenter u m (q τ)) (clusterBarycenter u m q') s := by
    simp only [clusterBarycenter_def]
    exact (HasDerivAt.fun_sum fun ℓ _ ↦ (hq ℓ).const_smul (m ℓ)).const_smul (clusterMass u m)⁻¹
  simp only [massWeightedJacobiCoord_def, jacobiCoord_def]
  exact ((hbary (t.rightLeaves v)).fun_sub (hbary (t.leftLeaves v))).const_smul
    (Real.sqrt (jacobiReducedMass t m v / μ))
/-- `HasDerivAt` formula for `τ ↦ stackedMassWeightedCoord t m (q τ)`. -/
theorem hasDerivAt_stackedMassWeightedCoord {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) {q : ℝ → t.LeafNode → EuclideanSpace ℝ (Fin 3)}
    {q' : t.LeafNode → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hq : ∀ ℓ, HasDerivAt (fun τ ↦ q τ ℓ) (q' ℓ) s) :
    HasDerivAt (fun τ ↦ stackedMassWeightedCoord t m (q τ))
      (stackedMassWeightedCoord t m q') s :=
  hasDerivAt_stackThreeDim fun v ↦ hasDerivAt_massWeightedJacobiCoord t m (treeReducedMass t m) hq v
/-- Differentiability of `τ ↦ stackedMassWeightedCoord t m (q τ)`. -/
theorem differentiableAt_stackedMassWeightedCoord {α : Type*} (t : BinaryTreeShape α)
    (m : t.LeafNode → ℝ) {q : ℝ → t.LeafNode → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hq : ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s) :
    DifferentiableAt ℝ (fun τ ↦ stackedMassWeightedCoord t m (q τ)) s :=
  (hasDerivAt_stackedMassWeightedCoord t m fun ℓ ↦ (hq ℓ).hasDerivAt).differentiableAt
/-- Dynamical velocity-momentum bridge `P_MW(s) = μ ρ'_MW(s)`. -/
theorem stackedMassWeightedMomentum_eq_treeReducedMass_smul_deriv {α : Type*}
    (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    {q p : ℝ → t.LeafNode → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hq : ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s)
    (hp : ∀ ℓ, p s ℓ = m ℓ • deriv (fun τ ↦ q τ ℓ) s) :
    stackedMassWeightedMomentum t m (p s) =
      treeReducedMass t m • deriv (fun τ ↦ stackedMassWeightedCoord t m (q τ)) s := by
  have hp_eq : p s = fun ℓ ↦ m ℓ • deriv (fun τ ↦ q τ ℓ) s := funext hp
  have hderiv : deriv (fun τ ↦ stackedMassWeightedCoord t m (q τ)) s =
      stackedMassWeightedCoord t m (fun ℓ ↦ deriv (fun τ ↦ q τ ℓ) s) :=
    (hasDerivAt_stackedMassWeightedCoord t m fun ℓ ↦ (hq ℓ).hasDerivAt).deriv
  rw [hp_eq, hderiv, stackedMassWeightedMomentum_def, stackedMassWeightedCoord_def,
    ← stackThreeDim_smul]
  congr 1; ext v k
  exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k)
    (massWeightedJacobiMomentum_velocity t hm (treeReducedMass_pos t hm)
      (fun ℓ ↦ deriv (fun τ ↦ q τ ℓ) s) v)
end EuclideanStacking

/-! ### 5. Four-Body Caterpillar vs Balanced Jacobi Trees (Fig. 1, lines 154–262) -/

section FourBodyTrees
/-- First reduced mass `μ_{1,2} = m₀ m₁ / (m₀ + m₁)` of `caterpillarFourTree`. -/
theorem jacobiReducedMass_caterpillarFourTree_12 (m : Fin 4 → ℝ) :
    jacobiReducedMass caterpillarFourTree (m ∘ caterpillarFourTree.leafLabel)
        (.left (.left .root)) = m 0 * m 1 / (m 0 + m 1) := by simp [clusterMass_def]
/-- Second reduced mass `μ_{12,3} = (m₀ + m₁) m₂ / (m₀ + m₁ + m₂)` of `caterpillarFourTree`. -/
theorem jacobiReducedMass_caterpillarFourTree_123 (m : Fin 4 → ℝ) :
    jacobiReducedMass caterpillarFourTree (m ∘ caterpillarFourTree.leafLabel) (.left .root) =
      (m 0 + m 1) * m 2 / (m 0 + m 1 + m 2) := by simp [clusterMass_def]
/-- Root reduced mass `μ_{123,4}` of `caterpillarFourTree`. -/
theorem jacobiReducedMass_caterpillarFourTree_1234 (m : Fin 4 → ℝ) :
    jacobiReducedMass caterpillarFourTree (m ∘ caterpillarFourTree.leafLabel) .root =
      (m 0 + m 1 + m 2) * m 3 / (m 0 + m 1 + m 2 + m 3) := by simp [clusterMass_def]
/-- Left-cherry reduced mass `μ_{1,2}` of `balancedFourTree`. -/
theorem jacobiReducedMass_balancedFourTree_12 (m : Fin 4 → ℝ) :
    jacobiReducedMass balancedFourTree (m ∘ balancedFourTree.leafLabel) (.left .root) =
      m 0 * m 1 / (m 0 + m 1) := by simp [clusterMass_def]
/-- Right-cherry reduced mass `μ_{3,4}` of `balancedFourTree`. -/
theorem jacobiReducedMass_balancedFourTree_34 (m : Fin 4 → ℝ) :
    jacobiReducedMass balancedFourTree (m ∘ balancedFourTree.leafLabel) (.right .root) =
      m 2 * m 3 / (m 2 + m 3) := by simp [clusterMass_def]
/-- Root reduced mass `μ_{12,34} = (m₀ + m₁)(m₂ + m₃)/M` of `balancedFourTree`. -/
theorem jacobiReducedMass_balancedFourTree_12_34 (m : Fin 4 → ℝ) :
    jacobiReducedMass balancedFourTree (m ∘ balancedFourTree.leafLabel) .root =
      (m 0 + m 1) * (m 2 + m 3) / (m 0 + m 1 + m 2 + m 3) := by
  simp only [jacobiReducedMass_root, clusterMass_def, sum_leafNode_branch, Finset.univ_unique,
    Finset.sum_singleton, default_leafNode_eq_here, Function.comp_apply,
    BinaryTreeShape.leafLabel_left, BinaryTreeShape.leafLabel_right,
    BinaryTreeShape.leafLabel_here]; ring
/-- Root Jacobi vector `ρ_{12,34} = R_{34} - R_{12}` of `balancedFourTree`. -/
theorem jacobiCoord_balancedFourTree_root (m : Fin 4 → ℝ) (r : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    jacobiCoord balancedFourTree (m ∘ balancedFourTree.leafLabel)
        (r ∘ balancedFourTree.leafLabel) .root =
      twoBodyCM (m 2) (m 3) (r 2) (r 3) - twoBodyCM (m 0) (m 1) (r 0) (r 1) := by
  simp [clusterBarycenter_def, clusterMass_def, twoBodyCM_def]
/-- Tree-independence of `treeReducedMass` across `caterpillarFourTree` and `balancedFourTree`. -/
theorem treeReducedMass_caterpillarFourTree_eq_balancedFourTree (m : Fin 4 → ℝ) :
    treeReducedMass caterpillarFourTree (m ∘ caterpillarFourTree.leafLabel) =
      treeReducedMass balancedFourTree (m ∘ balancedFourTree.leafLabel) := by
  rw [treeReducedMass_eq_smithReducedMass (by decide) (by decide) m,
    treeReducedMass_eq_smithReducedMass (by decide) (by decide) m]
end FourBodyTrees

end Papers.arxiv_2405_05233
