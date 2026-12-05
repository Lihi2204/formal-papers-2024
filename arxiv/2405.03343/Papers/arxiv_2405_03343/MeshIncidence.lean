module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Pragliola, Daniela Calvetti, and Erkki
   Somersalo, "An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023",
   arXiv:2405.03343 (v1), https://arxiv.org/abs/2405.03343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.FiniteElement.PlanarTriangle
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Piecewise-Linear Nodal Conductivity, Mesh Incidence Operators, and Weighted Pseudoinverses

This module formalizes the finite-element conductivity discretization, interior-edge mesh incidence
matrix, Moore–Penrose reconstruction identities, weighted incidence reparametrization, stacked
multi-injection forward observation vector, and concrete planar mesh and acquisition geometry from
Monica Pragliola, Daniela Calvetti, and Erkki Somersalo, *An efficient hierarchical Bayesian method
for the Kuopio tomography challenge 2023* (`arXiv:2405.03343v1`).

## Main declarations

- **Piecewise-linear nodal conductivity expansion**:
  - `Papers.«arxiv-2405.03343».nodalConductivity`: expansion `σ(x) = σ₀ + ∑ ν, ξ ν * φ ν x` of
    the conductivity over interior nodal basis functions `φ` with background value `σ₀`.
  - `Papers.«arxiv-2405.03343».nodalConductivity_at_node`: cardinal Lagrange interpolation property
    `nodalConductivity σ₀ φ ξ (p μ) = σ₀ + ξ μ`.
  - `Papers.«arxiv-2405.03343».nodalConductivity_on_boundary`: boundary anchoring
    `nodalConductivity σ₀ φ ξ x = σ₀` where all interior basis functions vanish.
  - `Papers.«arxiv-2405.03343».nodalConductivity_bounds_of_partition`: uniform positivity/box bounds
    `σ₁ ≤ nodalConductivity σ₀ φ ξ x ∧ nodalConductivity σ₀ φ ξ x ≤ σ₂` from a nonnegative
    sub-partition of unity `∑ ν, φ ν x ≤ 1`.
- **Interior-edge incidence matrix and topological full-rank characterization**:
  - `Papers.«arxiv-2405.03343».extendByZero`: extension of interior nodal values
    `{v // isInterior v} → ℝ` by `0` on boundary vertices.
  - `Papers.«arxiv-2405.03343».meshIncidenceMatrix`: sparse edge-to-interior-node incidence matrix
    `L` with entries `(if (edge ℓ).1 = v.1 then 1 else 0) - (if (edge ℓ).2 = v.1 then 1 else 0)`.
  - `Papers.«arxiv-2405.03343».meshIncidenceMatrix_mulVec_apply`,
    `Papers.«arxiv-2405.03343».card_support_meshIncidenceMatrix_row_le_two`,
    `Papers.«arxiv-2405.03343».dotProduct_meshIncidenceMatrix_mulVec_self`: edge-difference
    evaluation, row sparsity (`≤ 2` nonzeros per row), and sum-of-squared-increments energy
    identity.
  - `Papers.«arxiv-2405.03343».meshGraph`,
    `Papers.«arxiv-2405.03343».injective_mulVec_meshIncidenceMatrix_iff`,
    `Papers.«arxiv-2405.03343».rank_meshIncidenceMatrix_eq_card_iff`: exact equivalence between full
    column rank of `meshIncidenceMatrix` and reachability of at least one boundary vertex from every
    interior vertex in the undirected mesh graph.
  - `Papers.«arxiv-2405.03343».posDef_transpose_mul_self_of_injective_mulVec`,
    `Papers.«arxiv-2405.03343».isUnit_transpose_mul_self_of_injective_mulVec`,
    `Papers.«arxiv-2405.03343».pinv_eq_inv_transpose_mul_self_mul_transpose`,
    `Papers.«arxiv-2405.03343».pinv_mul_self_of_injective_mulVec`,
    `Papers.«arxiv-2405.03343».pinv_mulVec_mulVec_of_injective_mulVec`,
    `Papers.«arxiv-2405.03343».mem_range_mulVec_iff_mul_pinv`: Gram-matrix positive definiteness,
    left-inverse pseudoinverse formula `L⁺ = (Lᵀ * L)⁻¹ * Lᵀ`, exact nodal recovery `L⁺ (L ξ) = ξ`,
    and range characterization `ζ ∈ Set.range L.mulVec ↔ L *ᵥ (L.pinv *ᵥ ζ) = ζ`.
- **Weighted incidence matrix and automatic range constraint**:
  - `Papers.«arxiv-2405.03343».diagSqrt`, `Papers.«arxiv-2405.03343».diagInvSqrt`,
    `Papers.«arxiv-2405.03343».weightedIncidence`: diagonal variance-root scalings `D_θ^{1/2}`,
    `D_θ^{-1/2}`, and weighted incidence matrix `L_θ = D_θ^{-1/2} * L`.
  - `Papers.«arxiv-2405.03343».diagSqrt_mul_diagInvSqrt`,
    `Papers.«arxiv-2405.03343».diagInvSqrt_mul_diagSqrt`,
    `Papers.«arxiv-2405.03343».diagSqrt_mulVec_diagInvSqrt_mulVec`,
    `Papers.«arxiv-2405.03343».diagInvSqrt_mulVec_diagSqrt_mulVec`,
    `Papers.«arxiv-2405.03343».norm_sq_diagInvSqrt_mulVec`,
    `Papers.«arxiv-2405.03343».injective_mulVec_weightedIncidence`,
    `Papers.«arxiv-2405.03343».weightedIncidence_pinv_mulVec_eq`,
    `Papers.«arxiv-2405.03343».pinv_mulVec_eq_weightedIncidence_pinv_of_mem_range`: invertibility of
    positive variance scalings, full column rank of `L_θ`, and consistency `ξ = L⁺ ζ = L_θ⁺ α` on
    `α ∈ Set.range L_θ.mulVec`.
  - `Papers.«arxiv-2405.03343».weightedIncidence_pinv_mulVec_proj`,
    `Papers.«arxiv-2405.03343».norm_sq_weightedIncidence_proj_add`,
    `Papers.«arxiv-2405.03343».mem_range_weightedIncidence_of_isMin`: Moore–Penrose projection
    invariance, Pythagorean norm decomposition, and automatic membership
    `α* ∈ Set.range L_θ.mulVec` (hence `D_θ^{1/2} α* ∈ Set.range L.mulVec`) for every global
    minimizer of `α ↦ Φ(L_θ⁺ α) + ‖α‖₂²`, paired with
    `Papers.«arxiv-2405.03343».exists_pinv_diagSqrt_ne_weightedIncidence_pinv` demonstrating
    failure of `L⁺ (D_θ^{1/2} α) = L_θ⁺ α` off `Set.range L_θ.mulVec` for anisotropic `θ`.
- **Stacked observation vector, concrete planar `P_1` mesh witness, and KTC23 geometry**:
  - `Papers.«arxiv-2405.03343».stackCurrentResponses`,
    `Papers.«arxiv-2405.03343».card_stackedObs_eq`: concatenation of `L - 1` electrode voltage
    vectors `R *ᵥ I^k ∈ ℝ^L` into `ℝ^{L(L-1)}`.
  - `Papers.«arxiv-2405.03343».diamondVertex`, `Papers.«arxiv-2405.03343».isDiamondInterior`,
    `Papers.«arxiv-2405.03343».diamondCenter`, `Papers.«arxiv-2405.03343».diamondTriangle`,
    `Papers.«arxiv-2405.03343».diamondHat`, `Papers.«arxiv-2405.03343».diamondEdge`,
    `Papers.«arxiv-2405.03343».diamondIncidence`,
    `Papers.«arxiv-2405.03343».isPositivelyOriented_diamondTriangle`,
    `Papers.«arxiv-2405.03343».diamondHat_lagrange_and_boundary`,
    `Papers.«arxiv-2405.03343».p1Grad_diamondHat`,
    `Papers.«arxiv-2405.03343».injective_mulVec_diamondIncidence`,
    `Papers.«arxiv-2405.03343».transpose_mul_self_diamondIncidence`,
    `Papers.«arxiv-2405.03343».pinv_diamondIncidence`,
    `Papers.«arxiv-2405.03343».exists_not_injective_mulVec_meshIncidenceMatrix`: concrete 5-vertex,
    4-triangle planar mesh on the unit diamond with exact `P_1` basis gradients, full column rank,
    `Lᵀ * L = [4]`, and `L⁺ = [1/4, 1/4, 1/4, 1/4]`, plus an isolated-vertex sharpness witness.
  - `Papers.«arxiv-2405.03343».ktc23_geometry_arithmetic`: arithmetic verification of the KTC23
    32-electrode angular partition, boundary node count, and full stacked measurement dimension.

## Source correspondence

- Section 2 (`\label{sec:eit}`, lines 268–297, `\label{eq:inpb2}`): `nodalConductivity`,
  `nodalConductivity_at_node`, `nodalConductivity_on_boundary`,
  `nodalConductivity_bounds_of_partition`, `stackCurrentResponses`, `card_stackedObs_eq`.
- Section 3 (`\label{sec:bayes}`, lines 311–321, `\label{eq:zeta}`, and line 372): `extendByZero`,
  `meshIncidenceMatrix`, `meshIncidenceMatrix_mulVec_apply`,
  `card_support_meshIncidenceMatrix_row_le_two`, `dotProduct_meshIncidenceMatrix_mulVec_self`,
  `meshGraph`, `injective_mulVec_meshIncidenceMatrix_iff`, `rank_meshIncidenceMatrix_eq_card_iff`,
  `posDef_transpose_mul_self_of_injective_mulVec`, `pinv_eq_inv_transpose_mul_self_mul_transpose`,
  `pinv_mul_self_of_injective_mulVec`, `mem_range_mulVec_iff_mul_pinv`,
  `mem_range_weightedIncidence_of_isMin`.
- Section 4 (`\label{sec:ias}`, lines 486–506, `\label{eq:subzeta}`, `\label{eq:subalpha}`):
  `diagSqrt`, `diagInvSqrt`, `weightedIncidence`, `diagSqrt_mul_diagInvSqrt`,
  `diagInvSqrt_mul_diagSqrt`, `norm_sq_diagInvSqrt_mulVec`, `injective_mulVec_weightedIncidence`,
  `weightedIncidence_pinv_mulVec_eq`, `pinv_mulVec_eq_weightedIncidence_pinv_of_mem_range`,
  `weightedIncidence_pinv_mulVec_proj`, `norm_sq_weightedIncidence_proj_add`.
- Section 5 (`\label{sec:test}`, lines 559–574): `ktc23_geometry_arithmetic`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_03343

/-! ### 1. Piecewise-linear nodal conductivity expansion -/

section NodalConductivity

variable {VInt X : Type*} [Fintype VInt]

/-- Piecewise-linear finite-element conductivity expansion `σ(x) = σ₀ + ∑ ν, ξ ν * φ ν x` around a
constant background conductivity `σ₀` in terms of interior nodal basis functions `φ` and interior
perturbation coefficients `ξ`. -/
def nodalConductivity (σ₀ : ℝ) (φ : VInt → X → ℝ) (ξ : VInt → ℝ) (x : X) : ℝ :=
  σ₀ + ∑ ν : VInt, ξ ν * φ ν x

/-- Definitional expansion of `nodalConductivity`. -/
theorem nodalConductivity_def (σ₀ : ℝ) (φ : VInt → X → ℝ) (ξ : VInt → ℝ) (x : X) :
    nodalConductivity σ₀ φ ξ x = σ₀ + ∑ ν : VInt, ξ ν * φ ν x := rfl

@[simp, grind =]
theorem nodalConductivity_zero_perturbation (σ₀ : ℝ) (φ : VInt → X → ℝ) (x : X) :
    nodalConductivity σ₀ φ 0 x = σ₀ := by
  simp [nodalConductivity]

@[simp, grind =]
theorem nodalConductivity_zero_basis (σ₀ : ℝ) (ξ : VInt → ℝ) (x : X) :
    nodalConductivity σ₀ 0 ξ x = σ₀ := by
  simp [nodalConductivity]

/-- Subtracting the background conductivity `σ₀` from `nodalConductivity σ₀ φ ξ x` recovers the
nodal perturbation expansion `∑ ν, ξ ν * φ ν x`. -/
@[simp, grind =]
theorem nodalConductivity_sub_bg (σ₀ : ℝ) (φ : VInt → X → ℝ) (ξ : VInt → ℝ) (x : X) :
    nodalConductivity σ₀ φ ξ x - σ₀ = ∑ ν : VInt, ξ ν * φ ν x :=
  add_sub_cancel_left σ₀ _

/-- Cardinal Lagrange nodal interpolation: if `φ` satisfies the Kronecker delta condition
`φ ν (p μ) = if ν = μ then 1 else 0` at the interior mesh nodes `p`, then evaluating
`nodalConductivity σ₀ φ ξ` at `p μ` yields `σ₀ + ξ μ`. -/
theorem nodalConductivity_at_node [DecidableEq VInt] (σ₀ : ℝ) {φ : VInt → X → ℝ} {p : VInt → X}
    (hφ : ∀ ν μ : VInt, φ ν (p μ) = if ν = μ then 1 else 0) (ξ : VInt → ℝ) (μ : VInt) :
    nodalConductivity σ₀ φ ξ (p μ) = σ₀ + ξ μ := by
  rw [nodalConductivity_def]
  congr 1
  calc ∑ ν : VInt, ξ ν * φ ν (p μ)
      = ∑ ν : VInt, if ν = μ then ξ ν else 0 :=
        Finset.sum_congr rfl fun ν _ ↦ by rw [hφ ν μ]; split_ifs <;> ring
    _ = ξ μ := by simp

/-- Boundary anchoring: at any point `x` where every interior basis function `φ ν` vanishes (in
particular along the domain boundary `∂Ω`), `nodalConductivity σ₀ φ ξ x` equals `σ₀`. -/
theorem nodalConductivity_on_boundary (σ₀ : ℝ) {φ : VInt → X → ℝ} (ξ : VInt → ℝ) {x : X}
    (hφ : ∀ ν : VInt, φ ν x = 0) :
    nodalConductivity σ₀ φ ξ x = σ₀ := by
  rw [nodalConductivity_def, Finset.sum_eq_zero fun ν _ ↦ by rw [hφ ν, mul_zero], add_zero]

/-- Convex-combination decomposition of `nodalConductivity` into the boundary-deficit weight
`1 - ∑ ν, φ ν x` on `σ₀` and the interior nodal weights `φ ν x` on `σ₀ + ξ ν`. -/
theorem nodalConductivity_eq_convex_comb (σ₀ : ℝ) (φ : VInt → X → ℝ) (ξ : VInt → ℝ) (x : X) :
    nodalConductivity σ₀ φ ξ x =
      σ₀ * (1 - ∑ ν : VInt, φ ν x) + ∑ ν : VInt, (σ₀ + ξ ν) * φ ν x := by
  rw [nodalConductivity_def, mul_sub, mul_one, Finset.mul_sum]
  have hsplit : ∑ ν : VInt, (σ₀ + ξ ν) * φ ν x =
      (∑ ν : VInt, σ₀ * φ ν x) + ∑ ν : VInt, ξ ν * φ ν x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [hsplit]
  ring

/-- Pointwise box bounds for `nodalConductivity`: if at `x` the interior basis values `φ ν x` are
nonnegative with sum at most `1` (the restriction of a mesh partition of unity to interior nodes)
and both the background `σ₀` and all nodal conductivities `σ₀ + ξ ν` lie in `[σ₁, σ₂]`, then
`σ₁ ≤ nodalConductivity σ₀ φ ξ x ≤ σ₂`. -/
theorem nodalConductivity_bounds_of_partition {σ₀ σ₁ σ₂ : ℝ} {φ : VInt → X → ℝ} {ξ : VInt → ℝ}
    {x : X} (hφ_nonneg : ∀ ν : VInt, 0 ≤ φ ν x) (hφ_sum : ∑ ν : VInt, φ ν x ≤ 1)
    (hξ : ∀ ν : VInt, σ₁ ≤ σ₀ + ξ ν ∧ σ₀ + ξ ν ≤ σ₂) (hσ₀ : σ₁ ≤ σ₀ ∧ σ₀ ≤ σ₂) :
    σ₁ ≤ nodalConductivity σ₀ φ ξ x ∧ nodalConductivity σ₀ φ ξ x ≤ σ₂ := by
  have hw₀ : 0 ≤ 1 - ∑ ν : VInt, φ ν x := sub_nonneg.mpr hφ_sum
  rw [nodalConductivity_eq_convex_comb]
  refine ⟨?_, ?_⟩
  · calc σ₁ = σ₁ * (1 - ∑ ν : VInt, φ ν x) + ∑ ν : VInt, σ₁ * φ ν x := by
          rw [← Finset.mul_sum]; ring
      _ ≤ σ₀ * (1 - ∑ ν : VInt, φ ν x) + ∑ ν : VInt, (σ₀ + ξ ν) * φ ν x :=
          add_le_add (mul_le_mul_of_nonneg_right hσ₀.1 hw₀)
            (Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_right (hξ ν).1 (hφ_nonneg ν))
  · calc σ₀ * (1 - ∑ ν : VInt, φ ν x) + ∑ ν : VInt, (σ₀ + ξ ν) * φ ν x
        ≤ σ₂ * (1 - ∑ ν : VInt, φ ν x) + ∑ ν : VInt, σ₂ * φ ν x :=
          add_le_add (mul_le_mul_of_nonneg_right hσ₀.2 hw₀)
            (Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_right (hξ ν).2 (hφ_nonneg ν))
      _ = σ₂ := by rw [← Finset.mul_sum]; ring

end NodalConductivity

/-! ### 2. Interior-edge incidence matrix, full column rank, and Moore–Penrose pseudoinverse -/

section ExtendByZero

variable {V : Type*} (isInterior : V → Prop) [DecidablePred isInterior]

/-- Zero-extension of a vector `ξ : {v : V // isInterior v} → ℝ` defined on interior mesh vertices
to all vertices `V`, assigning `0` to every non-interior (boundary) vertex. -/
def extendByZero (ξ : {v : V // isInterior v} → ℝ) (v : V) : ℝ :=
  if h : isInterior v then ξ ⟨v, h⟩ else 0

/-- Definitional formula for `extendByZero`. -/
theorem extendByZero_def (ξ : {v : V // isInterior v} → ℝ) (v : V) :
    extendByZero isInterior ξ v = if h : isInterior v then ξ ⟨v, h⟩ else 0 := rfl

@[simp, grind =]
theorem extendByZero_coe (ξ : {v : V // isInterior v} → ℝ) (v : {v : V // isInterior v}) :
    extendByZero isInterior ξ v.1 = ξ v := by
  simp [extendByZero, v.2]

/-- At any interior vertex `v`, `extendByZero isInterior ξ v` evaluates to `ξ ⟨v, hv⟩`. -/
theorem extendByZero_of_isInterior (ξ : {v : V // isInterior v} → ℝ) {v : V} (hv : isInterior v) :
    extendByZero isInterior ξ v = ξ ⟨v, hv⟩ := by
  simp [extendByZero, hv]

@[simp, grind =]
theorem extendByZero_of_not_isInterior (ξ : {v : V // isInterior v} → ℝ) {v : V}
    (hv : ¬ isInterior v) : extendByZero isInterior ξ v = 0 := by
  simp [extendByZero, hv]

@[simp, grind =]
theorem extendByZero_zero : extendByZero isInterior 0 = 0 := by
  ext v; by_cases hv : isInterior v <;> simp [extendByZero, hv]

/-- Injectivity of `extendByZero isInterior`. -/
theorem extendByZero_injective : Function.Injective (extendByZero isInterior) := by
  intro ξ₁ ξ₂ h
  ext v
  simpa only [extendByZero_coe] using congrFun h v.1

end ExtendByZero

section MeshIncidenceMatrix

variable {V E : Type*}

/-- Sparse interior-edge incidence matrix `L : Matrix E {v : V // isInterior v} ℝ` associated with
an interior predicate `isInterior : V → Prop` and an oriented edge family `edge : E → V × V`, with
entry `(if (edge ℓ).1 = v.1 then 1 else 0) - (if (edge ℓ).2 = v.1 then 1 else 0)`. For any non-loop
edge `(p_μ, p_ν)`, row `ℓ` has `+1` at `p_μ` if interior, `-1` at `p_ν` if interior, and `0` at all
other interior vertices. -/
def meshIncidenceMatrix [DecidableEq V] (isInterior : V → Prop) (edge : E → V × V) :
    Matrix E {v : V // isInterior v} ℝ :=
  Matrix.of fun ℓ v ↦
    (if (edge ℓ).1 = v.1 then 1 else 0) - (if (edge ℓ).2 = v.1 then 1 else 0)

/-- Definitional formula for `meshIncidenceMatrix`. -/
theorem meshIncidenceMatrix_def [DecidableEq V] (isInterior : V → Prop) (edge : E → V × V) :
    meshIncidenceMatrix isInterior edge = Matrix.of fun ℓ v ↦
      (if (edge ℓ).1 = v.1 then 1 else 0) - (if (edge ℓ).2 = v.1 then 1 else 0) := rfl

@[simp, grind =]
theorem meshIncidenceMatrix_apply [DecidableEq V] (isInterior : V → Prop) (edge : E → V × V)
    (ℓ : E) (v : {v : V // isInterior v}) :
    meshIncidenceMatrix isInterior edge ℓ v =
      (if (edge ℓ).1 = v.1 then 1 else 0) - (if (edge ℓ).2 = v.1 then 1 else 0) := rfl

/-- Entry `+1` of `meshIncidenceMatrix` at an interior initial endpoint of a non-loop edge. -/
theorem meshIncidenceMatrix_apply_fst [DecidableEq V] (isInterior : V → Prop) (edge : E → V × V)
    {ℓ : E} {v : {v : V // isInterior v}} (hne : (edge ℓ).1 ≠ (edge ℓ).2)
    (hv : v.1 = (edge ℓ).1) : meshIncidenceMatrix isInterior edge ℓ v = 1 := by
  simp [hv, hne.symm]

/-- Entry `-1` of `meshIncidenceMatrix` at an interior terminal endpoint of a non-loop edge. -/
theorem meshIncidenceMatrix_apply_snd [DecidableEq V] (isInterior : V → Prop) (edge : E → V × V)
    {ℓ : E} {v : {v : V // isInterior v}} (hne : (edge ℓ).1 ≠ (edge ℓ).2)
    (hv : v.1 = (edge ℓ).2) : meshIncidenceMatrix isInterior edge ℓ v = -1 := by
  simp [hv, hne]

/-- Vanishing of `meshIncidenceMatrix` off the endpoints of edge `ℓ`. -/
theorem meshIncidenceMatrix_apply_of_ne [DecidableEq V] (isInterior : V → Prop) (edge : E → V × V)
    {ℓ : E} {v : {v : V // isInterior v}} (h1 : v.1 ≠ (edge ℓ).1) (h2 : v.1 ≠ (edge ℓ).2) :
    meshIncidenceMatrix isInterior edge ℓ v = 0 := by
  simp [h1.symm, h2.symm]

private lemma sum_ite_eq_extendByZero [Fintype V] [DecidableEq V] (isInterior : V → Prop)
    [DecidablePred isInterior] (ξ : {v : V // isInterior v} → ℝ) (u : V) :
    (∑ v : {v : V // isInterior v}, if u = v.1 then ξ v else 0) = extendByZero isInterior ξ u := by
  by_cases hu : isInterior u
  · rw [extendByZero_of_isInterior isInterior ξ hu]
    have hcongr : ∀ v : {v : V // isInterior v},
        (if u = v.1 then ξ v else 0) = if v = ⟨u, hu⟩ then ξ v else 0 := fun v ↦ by
      have heq : (u = v.1) ↔ (v = ⟨u, hu⟩) :=
        ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩
      simp [heq]
    simp [hcongr]
  · rw [extendByZero_of_not_isInterior isInterior ξ hu]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h
    · exact absurd (h ▸ v.2) hu
    · rfl

/-- Applying `meshIncidenceMatrix isInterior edge` to an interior nodal vector `ξ` produces at edge
`ℓ` the increment `extendByZero isInterior ξ (edge ℓ).1 - extendByZero isInterior ξ (edge ℓ).2`,
treating boundary vertices as anchored at zero. -/
@[simp, grind =]
theorem meshIncidenceMatrix_mulVec_apply [Fintype V] [DecidableEq V] (isInterior : V → Prop)
    [DecidablePred isInterior] (edge : E → V × V) (ξ : {v : V // isInterior v} → ℝ) (ℓ : E) :
    (meshIncidenceMatrix isInterior edge *ᵥ ξ) ℓ =
      extendByZero isInterior ξ (edge ℓ).1 - extendByZero isInterior ξ (edge ℓ).2 := by
  simp only [Matrix.mulVec, dotProduct, meshIncidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq_extendByZero, sum_ite_eq_extendByZero]

/-- Row sparsity of `meshIncidenceMatrix`: every row `ℓ` has at most `2` nonzero entries. -/
theorem card_support_meshIncidenceMatrix_row_le_two [Fintype V] [DecidableEq V]
    (isInterior : V → Prop) [DecidablePred isInterior] (edge : E → V × V) (ℓ : E) :
    ({v : {v : V // isInterior v} | meshIncidenceMatrix isInterior edge ℓ v ≠ 0} :
        Finset {v : V // isInterior v}).card ≤ 2 := by
  let S : Finset {v : V // isInterior v} :=
    Finset.univ.filter fun v ↦ meshIncidenceMatrix isInterior edge ℓ v ≠ 0
  change S.card ≤ 2
  have hsub : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ {(edge ℓ).1, (edge ℓ).2} := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
    have hne : meshIncidenceMatrix isInterior edge ℓ v ≠ 0 := (Finset.mem_filter.mp hv).2
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hne (meshIncidenceMatrix_apply_of_ne isInterior edge hnot.1 hnot.2)
  calc S.card = (S.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
    _ ≤ ({(edge ℓ).1, (edge ℓ).2} : Finset V).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Squared Euclidean norm of the edge-increment vector `L *ᵥ ξ` as the sum of squared differences
of `extendByZero isInterior ξ` across all mesh edges. -/
theorem dotProduct_meshIncidenceMatrix_mulVec_self [Fintype V] [DecidableEq V] [Fintype E]
    (isInterior : V → Prop) [DecidablePred isInterior] (edge : E → V × V)
    (ξ : {v : V // isInterior v} → ℝ) :
    (meshIncidenceMatrix isInterior edge *ᵥ ξ) ⬝ᵥ (meshIncidenceMatrix isInterior edge *ᵥ ξ) =
      ∑ ℓ : E, (extendByZero isInterior ξ (edge ℓ).1 - extendByZero isInterior ξ (edge ℓ).2) ^ 2 :=
  Finset.sum_congr rfl fun ℓ _ ↦ by rw [meshIncidenceMatrix_mulVec_apply, sq]

/-- Undirected simple graph on `V` induced by the mesh edge family `edge : E → V × V`, discarding
self-loops and edge orientations. -/
def meshGraph (edge : E → V × V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {s | ∃ ℓ : E, s = s((edge ℓ).1, (edge ℓ).2)}

/-- Definitional formula for `meshGraph`. -/
theorem meshGraph_def (edge : E → V × V) :
    meshGraph edge = SimpleGraph.fromEdgeSet {s | ∃ ℓ : E, s = s((edge ℓ).1, (edge ℓ).2)} := rfl

@[simp, grind =]
theorem meshGraph_adj (edge : E → V × V) (u v : V) :
    (meshGraph edge).Adj u v ↔
      u ≠ v ∧ ∃ ℓ : E,
        (u = (edge ℓ).1 ∧ v = (edge ℓ).2) ∨ (u = (edge ℓ).2 ∧ v = (edge ℓ).1) := by
  rw [meshGraph_def, SimpleGraph.fromEdgeSet_adj, and_comm]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Sym2.eq_iff]

private lemma extendByZero_eq_of_walk_of_mulVec_eq_zero [Fintype V] [DecidableEq V]
    {isInterior : V → Prop} [DecidablePred isInterior] {edge : E → V × V}
    {ξ : {v : V // isInterior v} → ℝ} (hξ : meshIncidenceMatrix isInterior edge *ᵥ ξ = 0)
    {u v : V} (p : (meshGraph edge).Walk u v) :
    extendByZero isInterior ξ u = extendByZero isInterior ξ v := by
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    refine Eq.trans ?_ ih
    rcases (meshGraph_adj edge a b).mp hadj with ⟨_, ℓ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact sub_eq_zero.mp (by simpa [meshIncidenceMatrix_mulVec_apply] using congrFun hξ ℓ)
    · exact (sub_eq_zero.mp (by simpa [meshIncidenceMatrix_mulVec_apply] using congrFun hξ ℓ)).symm

private lemma extendByZero_eq_of_reachable_of_mulVec_eq_zero [Fintype V] [DecidableEq V]
    {isInterior : V → Prop} [DecidablePred isInterior] {edge : E → V × V}
    {ξ : {v : V // isInterior v} → ℝ} (hξ : meshIncidenceMatrix isInterior edge *ᵥ ξ = 0)
    {u v : V} (hr : (meshGraph edge).Reachable u v) :
    extendByZero isInterior ξ u = extendByZero isInterior ξ v :=
  hr.elim (extendByZero_eq_of_walk_of_mulVec_eq_zero hξ)

/-- **Topological characterization of full column rank of `meshIncidenceMatrix`.** The linear map
`(meshIncidenceMatrix isInterior edge).mulVec` is injective if and only if every interior vertex can
reach at least one non-interior (boundary) vertex in `meshGraph edge`. -/
theorem injective_mulVec_meshIncidenceMatrix_iff [Fintype V] [DecidableEq V]
    (isInterior : V → Prop) [DecidablePred isInterior] (edge : E → V × V) :
    Function.Injective (meshIncidenceMatrix isInterior edge).mulVec ↔
      ∀ v : V, isInterior v → ∃ b : V, ¬ isInterior b ∧ (meshGraph edge).Reachable v b := by
  refine ⟨fun hinj v₀ hv₀ ↦ ?_, fun hconn ξ₁ ξ₂ hmul ↦ ?_⟩
  · by_contra hno
    push Not at hno
    classical
    let ξ : {v : V // isInterior v} → ℝ :=
      fun v ↦ if (meshGraph edge).Reachable v₀ v.1 then 1 else 0
    have hext : ∀ u : V,
        extendByZero isInterior ξ u = if (meshGraph edge).Reachable v₀ u then 1 else 0 := by
      intro u
      by_cases hr : (meshGraph edge).Reachable v₀ u
      · have hu : isInterior u := by
          by_contra hnu
          exact hno u hnu hr
        simp [extendByZero_of_isInterior isInterior ξ hu, ξ, hr]
      · by_cases hu : isInterior u <;> simp [extendByZero, hu, ξ, hr]
    have hmul0 : meshIncidenceMatrix isInterior edge *ᵥ ξ =
        meshIncidenceMatrix isInterior edge *ᵥ 0 := by
      ext ℓ
      rw [Matrix.mulVec_zero, Pi.zero_apply, meshIncidenceMatrix_mulVec_apply, hext, hext]
      by_cases heq : (edge ℓ).1 = (edge ℓ).2
      · rw [heq, sub_self]
      · have hadj : (meshGraph edge).Adj (edge ℓ).1 (edge ℓ).2 :=
          (meshGraph_adj edge _ _).mpr ⟨heq, ℓ, Or.inl ⟨rfl, rfl⟩⟩
        have hiff : (meshGraph edge).Reachable v₀ (edge ℓ).1 ↔
            (meshGraph edge).Reachable v₀ (edge ℓ).2 :=
          ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        simp [hiff]
    have hξ0 : ξ = 0 := hinj hmul0
    have h10 : (1 : ℝ) = 0 := by
      simpa [ξ, SimpleGraph.Reachable.rfl] using congrFun hξ0 ⟨v₀, hv₀⟩
    exact one_ne_zero h10
  · have hsub : meshIncidenceMatrix isInterior edge *ᵥ (ξ₁ - ξ₂) = 0 := by
      rw [Matrix.mulVec_sub, hmul, sub_self]
    ext v
    obtain ⟨b, hb, hreach⟩ := hconn v.1 v.2
    have hval := extendByZero_eq_of_reachable_of_mulVec_eq_zero hsub hreach
    rw [extendByZero_coe, extendByZero_of_not_isInterior _ _ hb] at hval
    exact sub_eq_zero.mp hval

/-- Rank characterization of `meshIncidenceMatrix`: `meshIncidenceMatrix isInterior edge` has full
column rank `Fintype.card {v : V // isInterior v}` if and only if every interior vertex reaches a
boundary vertex in `meshGraph edge`. -/
theorem rank_meshIncidenceMatrix_eq_card_iff [Fintype V] [DecidableEq V]
    (isInterior : V → Prop) [DecidablePred isInterior] (edge : E → V × V) :
    (meshIncidenceMatrix isInterior edge).rank = Fintype.card {v : V // isInterior v} ↔
      ∀ v : V, isInterior v → ∃ b : V, ¬ isInterior b ∧ (meshGraph edge).Reachable v b := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective (meshIncidenceMatrix isInterior edge),
    injective_mulVec_meshIncidenceMatrix_iff]

end MeshIncidenceMatrix

section FullColumnRankPinv

variable {E VInt : Type*} [Fintype E] [Fintype VInt]

/-- For any real matrix `L : Matrix E VInt ℝ` with injective `L.mulVec`, the Gram matrix `Lᵀ * L`
is positive definite. -/
theorem posDef_transpose_mul_self_of_injective_mulVec {L : Matrix E VInt ℝ}
    (hL : Function.Injective L.mulVec) : (Lᵀ * L).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self L hL

/-- For any real matrix `L : Matrix E VInt ℝ` with injective `L.mulVec`, the Gram matrix `Lᵀ * L`
is invertible (`IsUnit (Lᵀ * L)`). -/
theorem isUnit_transpose_mul_self_of_injective_mulVec [DecidableEq VInt] {L : Matrix E VInt ℝ}
    (hL : Function.Injective L.mulVec) : IsUnit (Lᵀ * L) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mpr hL

/-- Explicit Moore–Penrose pseudoinverse formula `L.pinv = (Lᵀ * L)⁻¹ * Lᵀ` for any real matrix `L`
with full column rank (`Function.Injective L.mulVec`). -/
theorem pinv_eq_inv_transpose_mul_self_mul_transpose [DecidableEq VInt] {L : Matrix E VInt ℝ}
    (hL : Function.Injective L.mulVec) : L.pinv = (Lᵀ * L)⁻¹ * Lᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hL

/-- Left-inverse identity `L.pinv * L = 1` for any real matrix `L` with injective `L.mulVec`. -/
theorem pinv_mul_self_of_injective_mulVec [DecidableEq VInt] {L : Matrix E VInt ℝ}
    (hL : Function.Injective L.mulVec) : L.pinv * L = 1 := by
  have hdet : IsUnit (Lᵀ * L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective_mulVec hL)
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.mul_assoc,
    (Lᵀ * L).nonsing_inv_mul hdet]

/-- Exact vector recovery `L.pinv *ᵥ (L *ᵥ ξ) = ξ` from increments `ζ = L *ᵥ ξ` when `L.mulVec` is
injective. -/
theorem pinv_mulVec_mulVec_of_injective_mulVec {L : Matrix E VInt ℝ}
    (hL : Function.Injective L.mulVec) (ξ : VInt → ℝ) : L.pinv *ᵥ (L *ᵥ ξ) = ξ := by
  classical
  rw [Matrix.mulVec_mulVec, pinv_mul_self_of_injective_mulVec hL, Matrix.one_mulVec]

/-- Range characterization via the Moore–Penrose pseudoinverse: a vector `ζ : E → ℝ` lies in the
column space `Set.range L.mulVec` if and only if `L *ᵥ (L.pinv *ᵥ ζ) = ζ`. -/
theorem mem_range_mulVec_iff_mul_pinv (L : Matrix E VInt ℝ) (ζ : E → ℝ) :
    ζ ∈ Set.range L.mulVec ↔ L *ᵥ (L.pinv *ᵥ ζ) = ζ :=
  (Matrix.isMoorePenroseInverse_pinv L).isInnerInverse.exists_mulVec_eq_iff

end FullColumnRankPinv

/-! ### 3. Weighted incidence matrix and automatic range membership -/

section WeightedIncidence

variable {E VInt : Type*}

/-- Diagonal square-root scaling matrix `D_θ^{1/2} = diag(√(θ_j))` on edge indices `E`. -/
noncomputable def diagSqrt [DecidableEq E] (θ : E → ℝ) : Matrix E E ℝ :=
  Matrix.diagonal fun j ↦ √(θ j)

/-- Definitional formula for `diagSqrt`. -/
theorem diagSqrt_def [DecidableEq E] (θ : E → ℝ) :
    diagSqrt θ = Matrix.diagonal fun j ↦ √(θ j) := rfl

@[simp, grind =]
theorem diagSqrt_apply_same [DecidableEq E] (θ : E → ℝ) (j : E) :
    diagSqrt θ j j = √(θ j) :=
  Matrix.diagonal_apply_eq _ j

/-- Off-diagonal entries of `diagSqrt θ` vanish. -/
theorem diagSqrt_apply_of_ne [DecidableEq E] (θ : E → ℝ) {i j : E} (h : i ≠ j) :
    diagSqrt θ i j = 0 :=
  Matrix.diagonal_apply_ne _ h

@[simp, grind =]
theorem diagSqrt_mulVec_apply [Fintype E] [DecidableEq E] (θ α : E → ℝ) (j : E) :
    (diagSqrt θ *ᵥ α) j = √(θ j) * α j :=
  Matrix.mulVec_diagonal _ α j

/-- Diagonal inverse-square-root scaling matrix `D_θ^{-1/2} = diag((√(θ_j))⁻¹)` on edge indices
`E`. -/
noncomputable def diagInvSqrt [DecidableEq E] (θ : E → ℝ) : Matrix E E ℝ :=
  Matrix.diagonal fun j ↦ (√(θ j))⁻¹

/-- Definitional formula for `diagInvSqrt`. -/
theorem diagInvSqrt_def [DecidableEq E] (θ : E → ℝ) :
    diagInvSqrt θ = Matrix.diagonal fun j ↦ (√(θ j))⁻¹ := rfl

@[simp, grind =]
theorem diagInvSqrt_apply_same [DecidableEq E] (θ : E → ℝ) (j : E) :
    diagInvSqrt θ j j = (√(θ j))⁻¹ :=
  Matrix.diagonal_apply_eq _ j

/-- Off-diagonal entries of `diagInvSqrt θ` vanish. -/
theorem diagInvSqrt_apply_of_ne [DecidableEq E] (θ : E → ℝ) {i j : E} (h : i ≠ j) :
    diagInvSqrt θ i j = 0 :=
  Matrix.diagonal_apply_ne _ h

@[simp, grind =]
theorem diagInvSqrt_mulVec_apply [Fintype E] [DecidableEq E] (θ ζ : E → ℝ) (j : E) :
    (diagInvSqrt θ *ᵥ ζ) j = (√(θ j))⁻¹ * ζ j :=
  Matrix.mulVec_diagonal _ ζ j

/-- For strictly positive prior variances `θ`, `D_θ^{1/2} * D_θ^{-1/2} = 1`. -/
theorem diagSqrt_mul_diagInvSqrt [Fintype E] [DecidableEq E] {θ : E → ℝ} (hθ : ∀ j, 0 < θ j) :
    diagSqrt θ * diagInvSqrt θ = 1 := by
  rw [diagSqrt_def, diagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext j
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hθ j)).ne'

/-- For strictly positive prior variances `θ`, `D_θ^{-1/2} * D_θ^{1/2} = 1`. -/
theorem diagInvSqrt_mul_diagSqrt [Fintype E] [DecidableEq E] {θ : E → ℝ} (hθ : ∀ j, 0 < θ j) :
    diagInvSqrt θ * diagSqrt θ = 1 := by
  rw [diagInvSqrt_def, diagSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext j
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hθ j)).ne'

/-- Vector cancellation `D_θ^{1/2} *ᵥ (D_θ^{-1/2} *ᵥ ζ) = ζ` for strictly positive variances `θ`. -/
theorem diagSqrt_mulVec_diagInvSqrt_mulVec [Fintype E] [DecidableEq E] {θ : E → ℝ}
    (hθ : ∀ j, 0 < θ j) (ζ : E → ℝ) :
    diagSqrt θ *ᵥ (diagInvSqrt θ *ᵥ ζ) = ζ := by
  rw [Matrix.mulVec_mulVec, diagSqrt_mul_diagInvSqrt hθ, Matrix.one_mulVec]

/-- Vector cancellation `D_θ^{-1/2} *ᵥ (D_θ^{1/2} *ᵥ α) = α` for strictly positive variances `θ`. -/
theorem diagInvSqrt_mulVec_diagSqrt_mulVec [Fintype E] [DecidableEq E] {θ : E → ℝ}
    (hθ : ∀ j, 0 < θ j) (α : E → ℝ) :
    diagInvSqrt θ *ᵥ (diagSqrt θ *ᵥ α) = α := by
  rw [Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hθ, Matrix.one_mulVec]

/-- Squared Euclidean norm identity `‖D_θ^{-1/2} ζ‖₂² = ∑ j, (ζ j)^2 / θ j` for strictly positive
variances `θ`. -/
theorem norm_sq_diagInvSqrt_mulVec [Fintype E] [DecidableEq E] {θ : E → ℝ} (hθ : ∀ j, 0 < θ j)
    (ζ : E → ℝ) :
    ‖WithLp.toLp 2 (diagInvSqrt θ *ᵥ ζ)‖ ^ 2 = ∑ j : E, (ζ j) ^ 2 / θ j := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((diagInvSqrt θ *ᵥ ζ) j) ^ 2 = (ζ j) ^ 2 / θ j
  rw [diagInvSqrt_mulVec_apply, mul_pow, inv_pow, Real.sq_sqrt (hθ j).le, inv_mul_eq_div]

/-- Weighted incidence matrix `L_θ = D_θ^{-1/2} * L` scaling each row `j` of `L` by `(√(θ j))⁻¹`. -/
noncomputable def weightedIncidence [Fintype E] [DecidableEq E] (L : Matrix E VInt ℝ)
    (θ : E → ℝ) : Matrix E VInt ℝ :=
  diagInvSqrt θ * L

/-- Definitional formula for `weightedIncidence`. -/
theorem weightedIncidence_def [Fintype E] [DecidableEq E] (L : Matrix E VInt ℝ) (θ : E → ℝ) :
    weightedIncidence L θ = diagInvSqrt θ * L := rfl

@[simp, grind =]
theorem weightedIncidence_apply [Fintype E] [DecidableEq E] (L : Matrix E VInt ℝ) (θ : E → ℝ)
    (j : E) (v : VInt) :
    weightedIncidence L θ j v = (√(θ j))⁻¹ * L j v := by
  rw [weightedIncidence_def, diagInvSqrt_def, Matrix.diagonal_mul]

@[simp, grind =]
theorem weightedIncidence_mulVec [Fintype E] [DecidableEq E] [Fintype VInt]
    (L : Matrix E VInt ℝ) (θ : E → ℝ) (ξ : VInt → ℝ) :
    weightedIncidence L θ *ᵥ ξ = diagInvSqrt θ *ᵥ (L *ᵥ ξ) := by
  rw [weightedIncidence_def, Matrix.mulVec_mulVec]

/-- Left-multiplying `weightedIncidence L θ` by `diagSqrt θ` recovers `L` when `∀ j, 0 < θ j`. -/
theorem diagSqrt_mul_weightedIncidence [Fintype E] [DecidableEq E] {L : Matrix E VInt ℝ}
    {θ : E → ℝ} (hθ : ∀ j, 0 < θ j) :
    diagSqrt θ * weightedIncidence L θ = L := by
  rw [weightedIncidence_def, ← Matrix.mul_assoc, diagSqrt_mul_diagInvSqrt hθ, Matrix.one_mul]

/-- If `∀ j, 0 < θ j` and `L.mulVec` is injective, then `(weightedIncidence L θ).mulVec` is also
injective. -/
theorem injective_mulVec_weightedIncidence [Fintype E] [DecidableEq E] [Fintype VInt]
    {L : Matrix E VInt ℝ} {θ : E → ℝ} (hθ : ∀ j, 0 < θ j) (hL : Function.Injective L.mulVec) :
    Function.Injective (weightedIncidence L θ).mulVec := by
  intro ξ₁ ξ₂ h
  apply hL
  have hmul := congrArg (diagSqrt θ).mulVec h
  simpa only [Matrix.mulVec_mulVec, diagSqrt_mul_weightedIncidence hθ] using hmul

/-- Weighted pseudoinverse recovery `L_θ⁺ (D_θ^{-1/2} (L ξ)) = ξ` for positive variances `θ` and
full-column-rank `L`. -/
theorem weightedIncidence_pinv_mulVec_eq [Fintype E] [DecidableEq E] [Fintype VInt]
    {L : Matrix E VInt ℝ} {θ : E → ℝ} (hθ : ∀ j, 0 < θ j) (hL : Function.Injective L.mulVec)
    (ξ : VInt → ℝ) :
    (weightedIncidence L θ).pinv *ᵥ (diagInvSqrt θ *ᵥ (L *ᵥ ξ)) = ξ := by
  rw [← weightedIncidence_mulVec]
  exact pinv_mulVec_mulVec_of_injective_mulVec (injective_mulVec_weightedIncidence hθ hL) ξ

/-- On the range `α ∈ Set.range (weightedIncidence L θ).mulVec`, the rescaled increment vector
`ζ = diagSqrt θ *ᵥ α` lies in `Set.range L.mulVec` and satisfies `L⁺ ζ = L_θ⁺ α`. -/
theorem pinv_mulVec_eq_weightedIncidence_pinv_of_mem_range [Fintype E] [DecidableEq E]
    [Fintype VInt] {L : Matrix E VInt ℝ} {θ α : E → ℝ} (hθ : ∀ j, 0 < θ j)
    (hL : Function.Injective L.mulVec) (hα : α ∈ Set.range (weightedIncidence L θ).mulVec) :
    L.pinv *ᵥ (diagSqrt θ *ᵥ α) = (weightedIncidence L θ).pinv *ᵥ α ∧
      diagSqrt θ *ᵥ α ∈ Set.range L.mulVec := by
  rcases hα with ⟨ξ, rfl⟩
  have hζ : diagSqrt θ *ᵥ (weightedIncidence L θ *ᵥ ξ) = L *ᵥ ξ := by
    rw [Matrix.mulVec_mulVec, diagSqrt_mul_weightedIncidence hθ]
  rw [hζ, pinv_mulVec_mulVec_of_injective_mulVec hL,
    pinv_mulVec_mulVec_of_injective_mulVec (injective_mulVec_weightedIncidence hθ hL)]
  exact ⟨rfl, ⟨ξ, rfl⟩⟩

/-- Applying `L_θ⁺` after the orthogonal range projector `L_θ * L_θ⁺` leaves `L_θ⁺ *ᵥ α`
unchanged. -/
theorem weightedIncidence_pinv_mulVec_proj [Fintype E] [DecidableEq E] [Fintype VInt]
    (L : Matrix E VInt ℝ) (θ α : E → ℝ) :
    (weightedIncidence L θ).pinv *ᵥ (weightedIncidence L θ *ᵥ ((weightedIncidence L θ).pinv *ᵥ α)) =
      (weightedIncidence L θ).pinv *ᵥ α := by
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

private lemma dotProduct_mul_pinv_orthogonal [Fintype E] [Fintype VInt]
    (A : Matrix E VInt ℝ) (α : E → ℝ) :
    (A *ᵥ (A.pinv *ᵥ α)) ⬝ᵥ (α - A *ᵥ (A.pinv *ᵥ α)) = 0 := by
  let P : Matrix E E ℝ := A * A.pinv
  have hP_symm : Pᵀ = P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv A).eq
  have hP_idem : P * P = P :=
    (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left
  have hp : A *ᵥ (A.pinv *ᵥ α) = P *ᵥ α := Matrix.mulVec_mulVec α A A.pinv
  rw [hp, dotProduct_sub]
  have hself : (P *ᵥ α) ⬝ᵥ (P *ᵥ α) = (P *ᵥ α) ⬝ᵥ α := by
    calc (P *ᵥ α) ⬝ᵥ (P *ᵥ α)
        = (α ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ α) := by rw [Matrix.vecMul_transpose]
      _ = (α ᵥ* P) ⬝ᵥ (P *ᵥ α) := by rw [hP_symm]
      _ = α ⬝ᵥ (P *ᵥ (P *ᵥ α)) := (Matrix.dotProduct_mulVec α P (P *ᵥ α)).symm
      _ = α ⬝ᵥ (P *ᵥ α) := by rw [Matrix.mulVec_mulVec, hP_idem]
      _ = (P *ᵥ α) ⬝ᵥ α := dotProduct_comm _ _
  exact sub_eq_zero.mpr hself.symm

/-- Pythagorean Euclidean norm decomposition of any `α : E → ℝ` into its orthogonal projection
`P_θ α = L_θ *ᵥ (L_θ⁺ *ᵥ α)` onto `Set.range L_θ.mulVec` and its orthogonal residual `α - P_θ α`. -/
theorem norm_sq_weightedIncidence_proj_add [Fintype E] [DecidableEq E] [Fintype VInt]
    (L : Matrix E VInt ℝ) (θ α : E → ℝ) :
    ‖WithLp.toLp 2 α‖ ^ 2 =
      ‖WithLp.toLp 2 (weightedIncidence L θ *ᵥ ((weightedIncidence L θ).pinv *ᵥ α))‖ ^ 2 +
        ‖WithLp.toLp 2 (α - weightedIncidence L θ *ᵥ ((weightedIncidence L θ).pinv *ᵥ α))‖ ^ 2 := by
  let p : E → ℝ := weightedIncidence L θ *ᵥ ((weightedIncidence L θ).pinv *ᵥ α)
  let q : E → ℝ := α - p
  have horth : p ⬝ᵥ q = 0 := dotProduct_mul_pinv_orthogonal (weightedIncidence L θ) α
  have hsum : ∀ v : E → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ sq (v j)
  rw [hsum α, hsum p, hsum q]
  have hα : α = p + q := (add_sub_cancel p α).symm
  calc α ⬝ᵥ α = (p + q) ⬝ᵥ (p + q) := by rw [← hα]
    _ = p ⬝ᵥ p + p ⬝ᵥ q + (q ⬝ᵥ p + q ⬝ᵥ q) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add]
    _ = p ⬝ᵥ p + q ⬝ᵥ q := by rw [horth, dotProduct_comm q p, horth]; ring

/-- **Automatic range constraint for the `α`-reparametrized IAS subproblem.** For any data-misfit
functional `Φ : (VInt → ℝ) → ℝ`, every global minimizer `αStar : E → ℝ` of
`α ↦ Φ (L_θ⁺ *ᵥ α) + ‖α‖₂²` over all `E → ℝ` automatically satisfies
`αStar ∈ Set.range (weightedIncidence L θ).mulVec`; when `∀ j, 0 < θ j`, the corresponding
increment vector `ζ* = diagSqrt θ *ᵥ αStar` automatically lies in `Set.range L.mulVec`. -/
theorem mem_range_weightedIncidence_of_isMin [Fintype E] [DecidableEq E] [Fintype VInt]
    {L : Matrix E VInt ℝ} {θ αStar : E → ℝ} (hθ : ∀ j, 0 < θ j) {Φ : (VInt → ℝ) → ℝ}
    (hmin : ∀ α : E → ℝ,
      Φ ((weightedIncidence L θ).pinv *ᵥ αStar) + ‖WithLp.toLp 2 αStar‖ ^ 2 ≤
        Φ ((weightedIncidence L θ).pinv *ᵥ α) + ‖WithLp.toLp 2 α‖ ^ 2) :
    αStar ∈ Set.range (weightedIncidence L θ).mulVec ∧
      diagSqrt θ *ᵥ αStar ∈ Set.range L.mulVec := by
  let p : E → ℝ := weightedIncidence L θ *ᵥ ((weightedIncidence L θ).pinv *ᵥ αStar)
  have hcomp := hmin p
  rw [weightedIncidence_pinv_mulVec_proj, norm_sq_weightedIncidence_proj_add L θ αStar] at hcomp
  have hres_le : ‖WithLp.toLp 2 (αStar - p)‖ ^ 2 ≤ 0 := by linarith
  have hres_eq_zero : ‖WithLp.toLp 2 (αStar - p)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hres_le (sq_nonneg _))
  have hp_eq : αStar = p :=
    sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hres_eq_zero))
  have hmem : αStar ∈ Set.range (weightedIncidence L θ).mulVec :=
    ⟨(weightedIncidence L θ).pinv *ᵥ αStar, hp_eq.symm⟩
  refine ⟨hmem, ⟨(weightedIncidence L θ).pinv *ᵥ αStar, ?_⟩⟩
  calc L *ᵥ ((weightedIncidence L θ).pinv *ᵥ αStar)
      = (diagSqrt θ * weightedIncidence L θ) *ᵥ ((weightedIncidence L θ).pinv *ᵥ αStar) := by
          rw [diagSqrt_mul_weightedIncidence hθ]
    _ = diagSqrt θ *ᵥ p := (Matrix.mulVec_mulVec _ _ _).symm
    _ = diagSqrt θ *ᵥ αStar := by rw [← hp_eq]

/-- **Sharpness witness for the `α`-reparametrization under anisotropic variances.** There exist a
full-column-rank `2 × 1` matrix `L`, strictly positive nonconstant variances `θ = ![1, 4]`, and a
vector `α = ![1, -2] ∉ Set.range (weightedIncidence L θ).mulVec` for which
`L.pinv *ᵥ (diagSqrt θ *ᵥ α) ≠ (weightedIncidence L θ).pinv *ᵥ α`. -/
theorem exists_pinv_diagSqrt_ne_weightedIncidence_pinv :
    ∃ (L : Matrix (Fin 2) (Fin 1) ℝ) (θ α : Fin 2 → ℝ),
      (∀ j, 0 < θ j) ∧ Function.Injective L.mulVec ∧
        α ∉ Set.range (weightedIncidence L θ).mulVec ∧
        L.pinv *ᵥ (diagSqrt θ *ᵥ α) ≠ (weightedIncidence L θ).pinv *ᵥ α := by
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let θ : Fin 2 → ℝ := ![1, 4]
  let α : Fin 2 → ℝ := ![1, -2]
  have hθ : ∀ j : Fin 2, 0 < θ j := fun j ↦ by fin_cases j <;> norm_num [θ]
  have hL : Function.Injective L.mulVec := by
    intro x y hxy
    ext i; fin_cases i
    simpa [L, Matrix.mulVec, dotProduct] using congrFun hxy 0
  have hsqrt0 : √(θ 0) = 1 := by norm_num [θ]
  have hsqrt1 : √(θ 1) = 2 := by
    rw [show θ 1 = (2 : ℝ) ^ 2 by norm_num [θ], Real.sqrt_sq (by norm_num)]
  refine ⟨L, θ, α, hθ, hL, ?_, ?_⟩
  · rintro ⟨ξ, hξ⟩
    have h0 := congrFun hξ 0
    have h1 := congrFun hξ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, weightedIncidence_apply, hsqrt0, hsqrt1,
      L, Matrix.of_apply, mul_one, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    linarith
  · intro heq
    have hN1 := congrFun (Matrix.conjTranspose_mul_self_mulVec_pinv L (diagSqrt θ *ᵥ α)) 0
    have hN2 := congrFun (Matrix.conjTranspose_mul_self_mulVec_pinv (weightedIncidence L θ) α) 0
    rw [heq] at hN1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, L, Matrix.of_apply, diagSqrt_def,
      Matrix.diagonal_apply, weightedIncidence_apply, hsqrt0, hsqrt1, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hN1 hN2
    norm_num at hN1 hN2
    linarith

end WeightedIncidence

/-! ### 4. Stacked forward observation model, concrete planar mesh witness, and KTC23 geometry -/

section StackedObservations

/-- Stacked discrete EIT forward response collecting `L - 1` electrode voltage vectors
`R *ᵥ I k : Fin L → ℝ` into a single vector indexed by `Fin (L - 1) × Fin L`. -/
def stackCurrentResponses {L : ℕ} (R : Matrix (Fin L) (Fin L) ℝ)
    (I : Fin (L - 1) → Fin L → ℝ) : Fin (L - 1) × Fin L → ℝ :=
  fun p ↦ (R *ᵥ I p.1) p.2

/-- Definitional formula for `stackCurrentResponses`. -/
theorem stackCurrentResponses_def {L : ℕ} (R : Matrix (Fin L) (Fin L) ℝ)
    (I : Fin (L - 1) → Fin L → ℝ) :
    stackCurrentResponses R I = fun p ↦ (R *ᵥ I p.1) p.2 := rfl

@[simp, grind =]
theorem stackCurrentResponses_apply {L : ℕ} (R : Matrix (Fin L) (Fin L) ℝ)
    (I : Fin (L - 1) → Fin L → ℝ) (k : Fin (L - 1)) (ℓ : Fin L) :
    stackCurrentResponses R I (k, ℓ) = (R *ᵥ I k) ℓ := rfl

/-- Total number of scalar measurements in the stacked `L`-electrode observation vector across
`L - 1` current injection patterns equals `L * (L - 1)`. -/
theorem card_stackedObs_eq (L : ℕ) :
    Fintype.card (Fin (L - 1) × Fin L) = L * (L - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

end StackedObservations

section ConcretePlanarMesh

/-- Planar coordinates of the 5-vertex triangulation of the unit diamond `{(x, y) : |x| + |y| ≤ 1}`:
interior vertex `0 ↦ (0, 0)` and boundary vertices `(1, 0), (0, 1), (-1, 0), (0, -1)`. -/
def diamondVertex : Fin 5 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)

/-- Predicate selecting the unique interior vertex `0` of the 5-vertex diamond mesh. -/
def isDiamondInterior (v : Fin 5) : Prop := v = 0

/-- Definitional characterization of `isDiamondInterior`. -/
theorem isDiamondInterior_def (v : Fin 5) : isDiamondInterior v ↔ v = 0 := Iff.rfl

@[simp, grind =]
theorem isDiamondInterior_iff {v : Fin 5} : isDiamondInterior v ↔ v = 0 := Iff.rfl

/-- Decidability of `isDiamondInterior` on `Fin 5`. -/
instance instDecidablePredIsDiamondInterior : DecidablePred isDiamondInterior :=
  fun v ↦ decEq v 0

/-- The unique interior vertex `⟨0, rfl⟩` of the 5-vertex diamond mesh. -/
def diamondCenter : {v : Fin 5 // isDiamondInterior v} := ⟨0, rfl⟩

/-- Definitional formula for `diamondCenter`. -/
theorem diamondCenter_def : diamondCenter = ⟨0, rfl⟩ := rfl

/-- Every interior vertex of the diamond mesh equals `diamondCenter`. -/
theorem eq_diamondCenter (v : {v : Fin 5 // isDiamondInterior v}) : v = diamondCenter :=
  Subtype.ext v.2

/-- The four positively oriented quadrant triangles partitioning `{(x, y) : |x| + |y| ≤ 1}` around
`(0, 0)`. -/
def diamondTriangle : Fin 4 → Fin 3 → ℝ × ℝ
  | 0 => ![diamondVertex 0, diamondVertex 1, diamondVertex 2]
  | 1 => ![diamondVertex 0, diamondVertex 2, diamondVertex 3]
  | 2 => ![diamondVertex 0, diamondVertex 3, diamondVertex 4]
  | 3 => ![diamondVertex 0, diamondVertex 4, diamondVertex 1]

/-- Each of the four triangles of the diamond mesh has signed area `1 / 2` and is positively
oriented. -/
theorem isPositivelyOriented_diamondTriangle (f : Fin 4) :
    FiniteElement.PlanarTriangle.IsPositivelyOriented (diamondTriangle f) := by
  rw [FiniteElement.PlanarTriangle.isPositivelyOriented_iff,
    FiniteElement.PlanarTriangle.signedArea_def]
  fin_cases f <;> norm_num [diamondTriangle, diamondVertex]

/-- Piecewise-linear interior hat basis function `φ_0(x, y) = max 0 (1 - |x| - |y|)` on `ℝ × ℝ`
for the unique interior node of the diamond mesh. -/
def diamondHat (_ : {v : Fin 5 // isDiamondInterior v}) (p : ℝ × ℝ) : ℝ :=
  max 0 (1 - |p.1| - |p.2|)

/-- Definitional formula for `diamondHat`. -/
theorem diamondHat_def (ν : {v : Fin 5 // isDiamondInterior v}) (p : ℝ × ℝ) :
    diamondHat ν p = max 0 (1 - |p.1| - |p.2|) := rfl

/-- Cardinal Lagrange property of `diamondHat` at interior vertices of the diamond mesh, together
with exact vanishing along the diamond boundary `|x| + |y| = 1`. -/
theorem diamondHat_lagrange_and_boundary :
    (∀ ν μ : {v : Fin 5 // isDiamondInterior v},
      diamondHat ν (diamondVertex μ.1) = if ν = μ then 1 else 0) ∧
    (∀ (p : ℝ × ℝ), |p.1| + |p.2| = 1 →
      ∀ ν : {v : Fin 5 // isDiamondInterior v}, diamondHat ν p = 0) := by
  refine ⟨fun ν μ ↦ ?_, fun p hp ν ↦ ?_⟩
  · rw [eq_diamondCenter ν, eq_diamondCenter μ]
    norm_num [diamondHat, diamondCenter, diamondVertex]
  · rw [diamondHat_def, show 1 - |p.1| - |p.2| = 1 - (|p.1| + |p.2|) by ring, hp, sub_self,
      max_self]

/-- Exact `P_1` basis gradients of `diamondHat` on the four triangles of the diamond mesh via
`FiniteElement.PlanarTriangle.p1Grad`. -/
theorem p1Grad_diamondHat :
    let u := fun (f : Fin 4) (k : Fin 3) ↦ diamondHat diamondCenter (diamondTriangle f k)
    FiniteElement.PlanarTriangle.p1Grad (diamondTriangle 0) (u 0) = (-1, -1) ∧
      FiniteElement.PlanarTriangle.p1Grad (diamondTriangle 1) (u 1) = (1, -1) ∧
      FiniteElement.PlanarTriangle.p1Grad (diamondTriangle 2) (u 2) = (1, 1) ∧
      FiniteElement.PlanarTriangle.p1Grad (diamondTriangle 3) (u 3) = (-1, 1) := by
  intro u
  have hval : ∀ f : Fin 4, u f = ![1, 0, 0] := by
    intro f; ext k
    fin_cases f <;> fin_cases k <;> norm_num [u, diamondHat, diamondTriangle, diamondVertex]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [hval, FiniteElement.PlanarTriangle.p1Grad_def,
        FiniteElement.PlanarTriangle.unnormalizedP1Grad_def,
        FiniteElement.PlanarTriangle.signedArea_def, Fin.sum_univ_three]
     ext <;> norm_num [diamondTriangle, diamondVertex,
       FiniteElement.PlanarTriangle.oppositeEdge_apply])

/-- The four interior-to-boundary edges `(0, 1), (0, 2), (0, 3), (0, 4)` of the diamond mesh. -/
def diamondEdge : Fin 4 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)

/-- Interior-edge incidence matrix `L : Matrix (Fin 4) {v : Fin 5 // isDiamondInterior v} ℝ` of the
5-vertex diamond mesh. -/
def diamondIncidence : Matrix (Fin 4) {v : Fin 5 // isDiamondInterior v} ℝ :=
  meshIncidenceMatrix isDiamondInterior diamondEdge

/-- Definitional formula for `diamondIncidence`. -/
theorem diamondIncidence_def :
    diamondIncidence = meshIncidenceMatrix isDiamondInterior diamondEdge := rfl

@[simp, grind =]
theorem diamondIncidence_apply (ℓ : Fin 4) (v : {v : Fin 5 // isDiamondInterior v}) :
    diamondIncidence ℓ v = 1 := by
  rw [eq_diamondCenter v, diamondIncidence_def]
  fin_cases ℓ <;> norm_num [meshIncidenceMatrix_apply, diamondEdge, diamondCenter]

/-- Every interior vertex of the diamond mesh reaches boundary vertex `1` in
`meshGraph diamondEdge`, so `diamondIncidence.mulVec` is injective. -/
theorem injective_mulVec_diamondIncidence : Function.Injective diamondIncidence.mulVec := by
  rw [diamondIncidence_def, injective_mulVec_meshIncidenceMatrix_iff]
  intro v hv
  rw [isDiamondInterior_iff] at hv
  subst hv
  refine ⟨1, by decide, (SimpleGraph.Adj.reachable ?_)⟩
  rw [meshGraph_adj]
  exact ⟨by decide, 0, Or.inl ⟨rfl, rfl⟩⟩

/-- Normal matrix `Lᵀ * L = [4]` for `diamondIncidence`. -/
theorem transpose_mul_self_diamondIncidence :
    diamondIncidenceᵀ * diamondIncidence = Matrix.of fun _ _ ↦ 4 := by
  ext i j
  rw [eq_diamondCenter i, eq_diamondCenter j]
  simp [Matrix.mul_apply]

/-- Explicit Moore–Penrose pseudoinverse `diamondIncidence.pinv = [1/4, 1/4, 1/4, 1/4]`. -/
theorem pinv_diamondIncidence :
    diamondIncidence.pinv = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ℓ v
    rw [eq_diamondCenter v]
    simp [Matrix.mul_apply]
  · ext v ℓ
    rw [eq_diamondCenter v]
    simp [Matrix.mul_apply]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp [Matrix.mul_apply]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    rw [eq_diamondCenter i, eq_diamondCenter j]
    simp

/-- Sharpness witness for `injective_mulVec_meshIncidenceMatrix_iff`: when an interior vertex has
no edges reaching a boundary vertex, `(meshIncidenceMatrix isInterior edge).mulVec` is not
injective. -/
theorem exists_not_injective_mulVec_meshIncidenceMatrix :
    ∃ (isInterior : Fin 2 → Prop) (_ : DecidablePred isInterior) (edge : Fin 1 → Fin 2 × Fin 2),
      ¬ Function.Injective (meshIncidenceMatrix isInterior edge).mulVec := by
  refine ⟨(· = 0), fun v ↦ decEq v 0, fun _ ↦ (0, 0), ?_⟩
  rw [injective_mulVec_meshIncidenceMatrix_iff]
  push Not
  refine ⟨0, rfl, fun b hb hreach ↦ hb ?_⟩
  refine hreach.elim fun p ↦ ?_
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ =>
    rcases (meshGraph_adj _ 0 w).mp hadj with ⟨hne, _, ⟨_, hw⟩ | ⟨_, hw⟩⟩ <;>
      exact absurd hw.symm hne

end ConcretePlanarMesh

section KTC23Geometry

/-- Arithmetic verification of the KTC23 acquisition geometry and mesh dimensions: 32 equidistant
electrodes with `5.625°` electrode arc and `5.625°` inter-electrode gap partition the `360°`
circular boundary, `1602` total mesh nodes with `1473` interior nodes leave `129` boundary nodes,
and `L = 32` electrodes with `L - 1 = 31` current injections yield `32 * 31 = 992` stacked voltage
entries. -/
theorem ktc23_geometry_arithmetic :
    (32 : ℝ) * (5.625 + 5.625) = 360 ∧
      1602 - 1473 = 129 ∧
      32 * 31 = 992 ∧
      Fintype.card (Fin (32 - 1) × Fin 32) = 992 := by
  refine ⟨by norm_num, by omega, by omega, ?_⟩
  rw [card_stackedObs_eq]

end KTC23Geometry

end Papers.arxiv_2405_03343
