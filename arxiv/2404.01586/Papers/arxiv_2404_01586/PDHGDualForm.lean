module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.DomainCalculus
public import Papers.arxiv_2404_01586.StoichiometryMobility
public import Papers.arxiv_2404_01586.FiniteElementSpaces
public import Papers.arxiv_2404_01586.DiscreteQuadrature

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Discrete PDHG Dual Proximal Formulation and Elliptic Variational Equivalence

Formalizes the discrete spacetime differential-stoichiometric pairing, the symmetric nonnegative
dual bilinear form, the G-prox Primal-Dual Hybrid Gradient (PDHG) dual proximal gradient ascent
step, and its equivalence to the coupled elliptic variational problem on `[V_h^{deg+1}]^N`
(`arXiv:2404.01586v1`, Section 3.2 and Section 3.2.1). All declarations depend only on standard
Lean axioms.

## Main declarations

* `SpaceField`, `SpacetimeScalar`, `SpacetimeVec`, `PrimalTuple`, `DualTuple`: spatial and
  spacetime field type abbreviations.
* `discretePDEPairing`, `discretePDEPairing_eq_discreteSpacetimeIntegral`,
  `discreteDualBilinearForm`, `discreteDualBilinearForm_comm`,
  `discreteDualBilinearForm_self_nonneg`: discrete primal-dual differential pairing and symmetric
  nonnegative dual metric form.
* `pdhgDualObjective`, `pdhgDualMinObjective`, `pdhgDualMinObjective_eq_neg`,
  `isMaxOn_pdhgDualObjective_iff_isMinOn`, `isMinOn_pdhgDualMinObjective_iff_variational`,
  `isMaxOn_pdhgDualObjective_iff_variational`: Step 1 dual optimization objective and exact
  equivalence to the discrete elliptic variational system.
* `dsi_combo`, `dsi_congr`, `dsti_combo`, `dsti_congr`, `diffAt_time_quad`, `diffAt_space_quad`,
  `discretePDEPairing_combo_left`, `discretePDEPairing_combo`,
  `discreteDualBilinearForm_combo_right`, `discreteDualBilinearForm_combo_self`,
  `discreteSlice_combo`: shared quadrature linearity and finite-element differentiability helpers.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.2, eq. `(3.8a)`, Section 3.2.1, eqs. `(3.9)` and `(3.10)`:
  `discretePDEPairing`, `discreteDualBilinearForm`, `pdhgDualObjective`, `pdhgDualMinObjective`,
  `isMaxOn_pdhgDualObjective_iff_isMinOn`, `isMinOn_pdhgDualMinObjective_iff_variational`,
  `isMaxOn_pdhgDualObjective_iff_variational`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-- Spatial scalar field on `EuclideanSpace ℝ (Fin d)`. -/
abbrev SpaceField (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) → ℝ
/-- Spacetime scalar field on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
abbrev SpacetimeScalar (d : ℕ) : Type := ℝ → EuclideanSpace ℝ (Fin d) → ℝ
/-- Spacetime vector field valued in `EuclideanSpace ℝ (Fin d)`. -/
abbrev SpacetimeVec (d : ℕ) : Type := ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
/-- Tuple `(ρ_h, m_h, s_h)` of discrete multi-species density, flux, and reaction source fields. -/
abbrev PrimalTuple (d N : ℕ) : Type :=
  (Fin N → SpacetimeScalar d) × (Fin N → SpacetimeVec d) × (Fin N → SpacetimeScalar d)
/-- Multi-species dual potential tuple `φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ`. -/
abbrev DualTuple (d N : ℕ) : Type := Fin N → SpacetimeScalar d

/-! ### 1. Dual Proximal Step and Elliptic Variational Equivalence -/

section DualStep

variable {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

/-- Linear-combination identity for `discreteSpatialIntegral`. -/
theorem dsi_combo (c₁ c₂ : ℝ) (g₁ g₂ : SpaceField d) :
    discreteSpatialIntegral a b M deg (fun x ↦ c₁ * g₁ x + c₂ * g₂ x) =
      c₁ * discreteSpatialIntegral a b M deg g₁ + c₂ * discreteSpatialIntegral a b M deg g₂ := by
  simp only [discreteSpatialIntegral_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal congruence for `discreteSpatialIntegral` at all spatial quadrature points. -/
theorem dsi_congr {g₁ g₂ : SpaceField d}
    (h : ∀ j, g₁ (spaceQuadNode a b M deg j) = g₂ (spaceQuadNode a b M deg j)) :
    discreteSpatialIntegral a b M deg g₁ = discreteSpatialIntegral a b M deg g₂ := by
  simp only [discreteSpatialIntegral_def]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Linear-combination identity for `discreteSpacetimeIntegral`. -/
theorem dsti_combo (c₁ c₂ : ℝ) (f₁ f₂ : SpacetimeScalar d) :
    discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ c₁ * f₁ t x + c₂ * f₂ t x) =
      c₁ * discreteSpacetimeIntegral T a b N_T M deg f₁ +
        c₂ * discreteSpacetimeIntegral T a b N_T M deg f₂ := by
  simp only [discreteSpacetimeIntegral_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal congruence for `discreteSpacetimeIntegral` at all spacetime quadrature points. -/
theorem dsti_congr {f₁ f₂ : SpacetimeScalar d}
    (h : ∀ ti xj, f₁ (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) =
      f₂ (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) :
    discreteSpacetimeIntegral T a b N_T M deg f₁ =
      discreteSpacetimeIntegral T a b N_T M deg f₂ := by
  simp only [discreteSpacetimeIntegral_def]
  exact Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun xj _ ↦ by rw [h ti xj]

/-- Temporal differentiability of a function in `spacetimeFESpaceV` at every interior quadrature
point. -/
theorem diffAt_time_quad {k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) {v : SpacetimeScalar d} (hv : v ∈ spacetimeFESpaceV T a b N_T M k)
    (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg) :
    DifferentiableAt ℝ (fun τ ↦ v τ (spaceQuadNode a b M deg xj)) (timeQuadNode T N_T deg ti) :=
  show DifferentiableAt ℝ (Function.uncurry v ∘ fun τ ↦ (τ, spaceQuadNode a b M deg xj))
      (timeQuadNode T N_T deg ti) from
    DifferentiableAt.comp (timeQuadNode T N_T deg ti)
      ((contDiffAt_of_mem_spacetimeFESpaceV hv ti.1 xj.1 (timeQuadNode_mem_openTimeCell hT hNT ti)
        (spaceQuadNode_mem_openSpaceCell hab hM xj)).differentiableAt (by simp))
      (differentiableAt_id.prodMk (differentiableAt_const _))

/-- Spatial differentiability of a function in `spacetimeFESpaceV` at every interior quadrature
point. -/
theorem diffAt_space_quad {k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) {v : SpacetimeScalar d} (hv : v ∈ spacetimeFESpaceV T a b N_T M k)
    (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg) :
    DifferentiableAt ℝ (v (timeQuadNode T N_T deg ti)) (spaceQuadNode a b M deg xj) :=
  ((((contDiffAt_of_mem_spacetimeFESpaceV hv ti.1 xj.1 (timeQuadNode_mem_openTimeCell hT hNT ti)
    (spaceQuadNode_mem_openSpaceCell hab hM xj)).differentiableAt
    (by simp)).hasFDerivAt).comp (spaceQuadNode a b M deg xj)
    ((hasFDerivAt_const (timeQuadNode T N_T deg ti) _).prodMk
      (hasFDerivAt_id (spaceQuadNode a b M deg xj)))).differentiableAt

private lemma linear_eq_zero_of_quad_nonneg {A B : ℝ} (h : ∀ ε : ℝ, 0 ≤ A * ε + B * ε ^ 2) :
    A = 0 := by
  by_cases hB : B ≤ 0
  · nlinarith [h (-A), mul_nonpos_of_nonpos_of_nonneg hB (sq_nonneg (-A)), sq_nonneg A]
  · push Not at hB; have h1 := h (-A / (2 * B))
    have hEq : A * (-A / (2 * B)) + B * (-A / (2 * B)) ^ 2 = -(A ^ 2) / (4 * B) := by
      have : B ≠ 0 := hB.ne'; field_simp; ring
    rw [hEq, le_div_iff₀ (by positivity : 0 < 4 * B), zero_mul] at h1; nlinarith [sq_nonneg A]

/-- Discrete spacetime pairing of physical variables `(ρ_h, m_h, s_h)` against the differential-
stoichiometric operator `(\partial_t \phi_h, \nabla \phi_h, \Gamma^\top \phi_h)`. -/
def discretePDEPairing (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (ρ_h : Fin N → SpacetimeScalar d) (m_h : Fin N → SpacetimeVec d) (s_h φ_h : DualTuple d N) :
    ℝ := ∑ i : Fin N, (discreteSpacetimeScalarPairing T a b N_T M deg (ρ_h i)
      (fun t x ↦ deriv (fun τ ↦ φ_h i τ x) t) +
    discreteSpacetimeVecPairing T a b N_T M deg (m_h i) (fun t x ↦ euclidGrad (φ_h i t) x) +
    discreteSpacetimeScalarPairing T a b N_T M deg (s_h i) (fun t x ↦ cycDiff (φ_h · t x) i))

theorem discretePDEPairing_def (ρ_h : Fin N → SpacetimeScalar d) (m_h : Fin N → SpacetimeVec d)
    (s_h φ_h : DualTuple d N) : discretePDEPairing T a b N_T M deg ρ_h m_h s_h φ_h =
      ∑ i : Fin N, (discreteSpacetimeScalarPairing T a b N_T M deg (ρ_h i)
          (fun t x ↦ deriv (fun τ ↦ φ_h i τ x) t) +
        discreteSpacetimeVecPairing T a b N_T M deg (m_h i) (fun t x ↦ euclidGrad (φ_h i t) x) +
        discreteSpacetimeScalarPairing T a b N_T M deg (s_h i)
          (fun t x ↦ cycDiff (φ_h · t x) i)) := by rfl

/-- Expresses `discretePDEPairing` as a single `discreteSpacetimeIntegral` of the species-summed
pointwise pairing. -/
theorem discretePDEPairing_eq_discreteSpacetimeIntegral (ρ_h : Fin N → SpacetimeScalar d)
    (m_h : Fin N → SpacetimeVec d) (s_h φ_h : DualTuple d N) :
    discretePDEPairing T a b N_T M deg ρ_h m_h s_h φ_h =
      discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ ∑ i : Fin N,
        (ρ_h i t x * deriv (fun τ ↦ φ_h i τ x) t +
          ⟪m_h i t x, euclidGrad (φ_h i t) x⟫_ℝ +
          s_h i t x * cycDiff (φ_h · t x) i)) := by
  simp only [discretePDEPairing_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def, discreteSpacetimeIntegral_def, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun ti _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun xj _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left linearity of `discretePDEPairing` in `(ρ, m, s)`. -/
theorem discretePDEPairing_combo_left (c₁ c₂ : ℝ)
    (ρ₁ ρ₂ : Fin N → SpacetimeScalar d) (m₁ m₂ : Fin N → SpacetimeVec d)
    (s₁ s₂ φ : DualTuple d N) :
    discretePDEPairing T a b N_T M deg (c₁ • ρ₁ + c₂ • ρ₂) (c₁ • m₁ + c₂ • m₂)
        (c₁ • s₁ + c₂ • s₂) φ =
      c₁ * discretePDEPairing T a b N_T M deg ρ₁ m₁ s₁ φ +
        c₂ * discretePDEPairing T a b N_T M deg ρ₂ m₂ s₂ φ := by
  rw [discretePDEPairing_eq_discreteSpacetimeIntegral,
    discretePDEPairing_eq_discreteSpacetimeIntegral,
    discretePDEPairing_eq_discreteSpacetimeIntegral, ← dsti_combo]
  refine dsti_congr fun ti xj ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetric nonnegative discrete dual bilinear form combining spacetime differential pairings and
the summed terminal trace pairing. -/
def discreteDualBilinearForm (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (δφ ψ : DualTuple d N) : ℝ :=
  (∑ i : Fin N, (discreteSpacetimeScalarPairing T a b N_T M deg
      (fun t x ↦ deriv (fun τ ↦ δφ i τ x) t) (fun t x ↦ deriv (fun τ ↦ ψ i τ x) t) +
    discreteSpacetimeVecPairing T a b N_T M deg
      (fun t x ↦ euclidGrad (δφ i t) x) (fun t x ↦ euclidGrad (ψ i t) x) +
    discreteSpacetimeScalarPairing T a b N_T M deg
      (fun t x ↦ cycDiff (δφ · t x) i) (fun t x ↦ cycDiff (ψ · t x) i))) +
    discreteTerminalPairing T a b M deg (fun x ↦ ∑ i : Fin N, δφ i T x) ψ

theorem discreteDualBilinearForm_def (δφ ψ : DualTuple d N) :
    discreteDualBilinearForm T a b N_T M deg δφ ψ =
      (∑ i : Fin N, (discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ deriv (fun τ ↦ δφ i τ x) t) (fun t x ↦ deriv (fun τ ↦ ψ i τ x) t) +
        discreteSpacetimeVecPairing T a b N_T M deg
          (fun t x ↦ euclidGrad (δφ i t) x) (fun t x ↦ euclidGrad (ψ i t) x) +
        discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ cycDiff (δφ · t x) i) (fun t x ↦ cycDiff (ψ · t x) i))) +
        discreteTerminalPairing T a b M deg (fun x ↦ ∑ i : Fin N, δφ i T x) ψ := by rfl

/-- Symmetry of `discreteDualBilinearForm`. -/
theorem discreteDualBilinearForm_comm (δφ ψ : DualTuple d N) :
    discreteDualBilinearForm T a b N_T M deg δφ ψ =
      discreteDualBilinearForm T a b N_T M deg ψ δφ := by
  simp only [discreteDualBilinearForm_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def, discreteTerminalPairing_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dsti_congr (f₁ := fun t x ↦ deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ ψ i τ x) t)
        (f₂ := fun t x ↦ deriv (fun τ ↦ ψ i τ x) t * deriv (fun τ ↦ δφ i τ x) t)
        fun _ _ ↦ mul_comm _ _,
      dsti_congr (f₁ := fun t x ↦ ⟪euclidGrad (δφ i t) x, euclidGrad (ψ i t) x⟫_ℝ)
        (f₂ := fun t x ↦ ⟪euclidGrad (ψ i t) x, euclidGrad (δφ i t) x⟫_ℝ)
        fun _ _ ↦ real_inner_comm _ _,
      dsti_congr (f₁ := fun t x ↦ cycDiff (δφ · t x) i * cycDiff (ψ · t x) i)
        (f₂ := fun t x ↦ cycDiff (ψ · t x) i * cycDiff (δφ · t x) i) fun _ _ ↦ mul_comm _ _]
  · exact dsi_congr (g₁ := fun x ↦ (∑ i, δφ i T x) * ∑ i, ψ i T x)
      (g₂ := fun x ↦ (∑ i, ψ i T x) * ∑ i, δφ i T x) fun _ ↦ mul_comm _ _

/-- Nonnegativity of `discreteDualBilinearForm T a b N_T M deg δφ δφ`. -/
theorem discreteDualBilinearForm_self_nonneg (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (δφ : DualTuple d N) :
    0 ≤ discreteDualBilinearForm T a b N_T M deg δφ δφ := by
  have hst_nn (f : SpacetimeScalar d) (hf : ∀ ti xj, 0 ≤ f (timeQuadNode T N_T deg ti)
      (spaceQuadNode a b M deg xj)) : 0 ≤ discreteSpacetimeIntegral T a b N_T M deg f :=
    discreteSpacetimeIntegral_def T a b N_T M deg f ▸ Finset.sum_nonneg fun ti _ ↦
      Finset.sum_nonneg fun xj _ ↦ mul_nonneg (mul_pos (timeQuadWeight_pos hT hNT ti)
        (spaceQuadWeight_pos hab hM xj)).le (hf ti xj)
  simp only [discreteDualBilinearForm_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def, discreteTerminalPairing_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg
    (hst_nn _ fun _ _ ↦ mul_self_nonneg _) (hst_nn _ fun _ _ ↦ real_inner_self_nonneg))
    (hst_nn _ fun _ _ ↦ mul_self_nonneg _)) ?_
  rw [discreteSpatialIntegral_def]; exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (spaceQuadWeight_pos hab hM j).le (mul_self_nonneg _)

private lemma deriv_combo_eval {k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (c₁ c₂ : ℝ) {v₁ v₂ : SpacetimeScalar d}
    (hv₁ : v₁ ∈ spacetimeFESpaceV T a b N_T M k) (hv₂ : v₂ ∈ spacetimeFESpaceV T a b N_T M k)
    (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg) :
    deriv (fun τ ↦ c₁ * v₁ τ (spaceQuadNode a b M deg xj) +
        c₂ * v₂ τ (spaceQuadNode a b M deg xj)) (timeQuadNode T N_T deg ti) =
      c₁ * deriv (fun τ ↦ v₁ τ (spaceQuadNode a b M deg xj)) (timeQuadNode T N_T deg ti) +
        c₂ * deriv (fun τ ↦ v₂ τ (spaceQuadNode a b M deg xj)) (timeQuadNode T N_T deg ti) := by
  have hd1 := ((diffAt_time_quad (deg := deg) hT hNT hab hM hv₁ ti xj).const_mul c₁).hasDerivAt
  have hd2 := ((diffAt_time_quad (deg := deg) hT hNT hab hM hv₂ ti xj).const_mul c₂).hasDerivAt
  have heq : (fun τ ↦ c₁ * v₁ τ (spaceQuadNode a b M deg xj) +
      c₂ * v₂ τ (spaceQuadNode a b M deg xj)) =
      (fun τ ↦ c₁ * v₁ τ (spaceQuadNode a b M deg xj)) +
      (fun τ ↦ c₂ * v₂ τ (spaceQuadNode a b M deg xj)) := rfl
  rw [heq, (hd1.add hd2).deriv, deriv_const_mul_field, deriv_const_mul_field]

/-- Right linearity of `discretePDEPairing` over `spacetimeFESpaceV`. -/
theorem discretePDEPairing_combo (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (c₁ c₂ : ℝ) (ρ_h : Fin N → SpacetimeScalar d)
    (m_h : Fin N → SpacetimeVec d) (s_h : DualTuple d N) {φ₁ φ₂ : DualTuple d N}
    (hφ₁ : ∀ i, φ₁ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hφ₂ : ∀ i, φ₂ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discretePDEPairing T a b N_T M deg ρ_h m_h s_h (c₁ • φ₁ + c₂ • φ₂) =
      c₁ * discretePDEPairing T a b N_T M deg ρ_h m_h s_h φ₁ +
        c₂ * discretePDEPairing T a b N_T M deg ρ_h m_h s_h φ₂ := by
  simp only [discretePDEPairing_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
      ρ_h i t x * deriv (fun τ ↦ (c₁ • φ₁ + c₂ • φ₂) i τ x) t) =
      c₁ * discreteSpacetimeIntegral T a b N_T M deg
          (fun t x ↦ ρ_h i t x * deriv (fun τ ↦ φ₁ i τ x) t) +
        c₂ * discreteSpacetimeIntegral T a b N_T M deg
          (fun t x ↦ ρ_h i t x * deriv (fun τ ↦ φ₂ i τ x) t) := by
    rw [← dsti_combo]; refine dsti_congr fun ti xj ↦ ?_
    change ρ_h i _ _ * deriv (fun τ ↦ c₁ * φ₁ i τ _ + c₂ * φ₂ i τ _) _ = _
    rw [deriv_combo_eval hT hNT hab hM c₁ c₂ (hφ₁ i) (hφ₂ i) ti xj]; ring
  have h2 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
      ⟪m_h i t x, euclidGrad ((c₁ • φ₁ + c₂ • φ₂) i t) x⟫_ℝ) =
      c₁ * discreteSpacetimeIntegral T a b N_T M deg
          (fun t x ↦ ⟪m_h i t x, euclidGrad (φ₁ i t) x⟫_ℝ) +
        c₂ * discreteSpacetimeIntegral T a b N_T M deg
          (fun t x ↦ ⟪m_h i t x, euclidGrad (φ₂ i t) x⟫_ℝ) := by
    rw [← dsti_combo]; refine dsti_congr fun ti xj ↦ ?_
    change ⟪m_h i _ _, euclidGrad (fun y ↦ c₁ * φ₁ i _ y + c₂ * φ₂ i _ y) _⟫_ℝ = _
    rw [euclidGrad_add ((diffAt_space_quad hT hNT hab hM (hφ₁ i) ti xj).const_mul c₁)
      ((diffAt_space_quad hT hNT hab hM (hφ₂ i) ti xj).const_mul c₂),
      euclidGrad_smul_const, euclidGrad_smul_const, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have h3 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
      s_h i t x * cycDiff (fun r ↦ (c₁ • φ₁ + c₂ • φ₂) r t x) i) =
      c₁ * discreteSpacetimeIntegral T a b N_T M deg
          (fun t x ↦ s_h i t x * cycDiff (fun r ↦ φ₁ r t x) i) +
        c₂ * discreteSpacetimeIntegral T a b N_T M deg
          (fun t x ↦ s_h i t x * cycDiff (fun r ↦ φ₂ r t x) i) := by
    rw [← dsti_combo]; refine dsti_congr fun _ _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cycDiff_apply]; ring
  rw [h1, h2, h3]; ring

/-- Right linearity of `discreteDualBilinearForm` over `spacetimeFESpaceV`. -/
theorem discreteDualBilinearForm_combo_right (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (c₁ c₂ : ℝ) (δφ : DualTuple d N)
    {ψ₁ ψ₂ : DualTuple d N} (hψ₁ : ∀ i, ψ₁ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hψ₂ : ∀ i, ψ₂ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteDualBilinearForm T a b N_T M deg δφ (c₁ • ψ₁ + c₂ • ψ₂) =
      c₁ * discreteDualBilinearForm T a b N_T M deg δφ ψ₁ +
        c₂ * discreteDualBilinearForm T a b N_T M deg δφ ψ₂ := by
  simp only [discreteDualBilinearForm_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def, discreteTerminalPairing_def, mul_add]
  have hsum : (∑ i : Fin N,
      (discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ (c₁ • ψ₁ + c₂ • ψ₂) i τ x) t) +
        discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          ⟪euclidGrad (δφ i t) x, euclidGrad ((c₁ • ψ₁ + c₂ • ψ₂) i t) x⟫_ℝ) +
        discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          cycDiff (δφ · t x) i * cycDiff (fun r ↦ (c₁ • ψ₁ + c₂ • ψ₂) r t x) i))) =
      c₁ * ∑ i : Fin N,
        (discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ ψ₁ i τ x) t) +
          discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            ⟪euclidGrad (δφ i t) x, euclidGrad (ψ₁ i t) x⟫_ℝ) +
          discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            cycDiff (δφ · t x) i * cycDiff (fun r ↦ ψ₁ r t x) i)) +
      c₂ * ∑ i : Fin N,
        (discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ ψ₂ i τ x) t) +
          discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            ⟪euclidGrad (δφ i t) x, euclidGrad (ψ₂ i t) x⟫_ℝ) +
          discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            cycDiff (δφ · t x) i * cycDiff (fun r ↦ ψ₂ r t x) i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
        deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ (c₁ • ψ₁ + c₂ • ψ₂) i τ x) t) =
        c₁ * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ ψ₁ i τ x) t) +
          c₂ * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            deriv (fun τ ↦ δφ i τ x) t * deriv (fun τ ↦ ψ₂ i τ x) t) := by
      rw [← dsti_combo]; refine dsti_congr fun ti xj ↦ ?_
      change _ * deriv (fun τ ↦ c₁ * ψ₁ i τ _ + c₂ * ψ₂ i τ _) _ = _
      rw [deriv_combo_eval hT hNT hab hM c₁ c₂ (hψ₁ i) (hψ₂ i) ti xj]; ring
    have h2 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
        ⟪euclidGrad (δφ i t) x, euclidGrad ((c₁ • ψ₁ + c₂ • ψ₂) i t) x⟫_ℝ) =
        c₁ * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            ⟪euclidGrad (δφ i t) x, euclidGrad (ψ₁ i t) x⟫_ℝ) +
          c₂ * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            ⟪euclidGrad (δφ i t) x, euclidGrad (ψ₂ i t) x⟫_ℝ) := by
      rw [← dsti_combo]; refine dsti_congr fun ti xj ↦ ?_
      change ⟪_, euclidGrad (fun y ↦ c₁ * ψ₁ i _ y + c₂ * ψ₂ i _ y) _⟫_ℝ = _
      rw [euclidGrad_add ((diffAt_space_quad hT hNT hab hM (hψ₁ i) ti xj).const_mul c₁)
        ((diffAt_space_quad hT hNT hab hM (hψ₂ i) ti xj).const_mul c₂),
        euclidGrad_smul_const, euclidGrad_smul_const, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    have h3 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
        cycDiff (δφ · t x) i * cycDiff (fun r ↦ (c₁ • ψ₁ + c₂ • ψ₂) r t x) i) =
        c₁ * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            cycDiff (δφ · t x) i * cycDiff (fun r ↦ ψ₁ r t x) i) +
          c₂ * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
            cycDiff (δφ · t x) i * cycDiff (fun r ↦ ψ₂ r t x) i) := by
      rw [← dsti_combo]; refine dsti_congr fun _ _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cycDiff_apply]; ring
    rw [h1, h2, h3]; ring
  have hterm : discreteSpatialIntegral a b M deg
      (fun x ↦ (∑ i, δφ i T x) * ∑ i, (c₁ • ψ₁ + c₂ • ψ₂) i T x) =
      c₁ * discreteSpatialIntegral a b M deg (fun x ↦ (∑ i, δφ i T x) * ∑ i, ψ₁ i T x) +
        c₂ * discreteSpatialIntegral a b M deg (fun x ↦ (∑ i, δφ i T x) * ∑ i, ψ₂ i T x) := by
    rw [← dsi_combo]; refine dsi_congr fun _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum, hterm]; ring

/-- Quadratic expansion of `discreteDualBilinearForm` on `c₁ • φ₁ + c₂ • φ₂`. -/
theorem discreteDualBilinearForm_combo_self (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (c₁ c₂ : ℝ) {φ₁ φ₂ : DualTuple d N}
    (hφ₁ : ∀ i, φ₁ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hφ₂ : ∀ i, φ₂ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteDualBilinearForm T a b N_T M deg (c₁ • φ₁ + c₂ • φ₂) (c₁ • φ₁ + c₂ • φ₂) =
      c₁ ^ 2 * discreteDualBilinearForm T a b N_T M deg φ₁ φ₁ +
        2 * c₁ * c₂ * discreteDualBilinearForm T a b N_T M deg φ₁ φ₂ +
        c₂ ^ 2 * discreteDualBilinearForm T a b N_T M deg φ₂ φ₂ := by
  rw [discreteDualBilinearForm_combo_right hT hNT hab hM c₁ c₂ _ hφ₁ hφ₂,
    discreteDualBilinearForm_comm (c₁ • φ₁ + c₂ • φ₂) φ₁,
    discreteDualBilinearForm_combo_right hT hNT hab hM c₁ c₂ φ₁ hφ₁ hφ₂,
    discreteDualBilinearForm_comm (c₁ • φ₁ + c₂ • φ₂) φ₂,
    discreteDualBilinearForm_combo_right hT hNT hab hM c₁ c₂ φ₂ hφ₁ hφ₂,
    discreteDualBilinearForm_comm φ₂ φ₁]; ring

/-- Linearity of `discreteTerminalPairing` and `discreteInitialPairing` in the dual tuple. -/
theorem discreteSlice_combo (c₁ c₂ : ℝ) (ϱ_h : SpaceField d) (ρ0_h : Fin N → SpaceField d)
    (φ₁ φ₂ : DualTuple d N) :
    discreteTerminalPairing T a b M deg ϱ_h (c₁ • φ₁ + c₂ • φ₂) =
      c₁ * discreteTerminalPairing T a b M deg ϱ_h φ₁ +
        c₂ * discreteTerminalPairing T a b M deg ϱ_h φ₂ ∧
    discreteInitialPairing a b M deg ρ0_h (c₁ • φ₁ + c₂ • φ₂) =
      c₁ * discreteInitialPairing a b M deg ρ0_h φ₁ +
        c₂ * discreteInitialPairing a b M deg ρ0_h φ₂ := by
  refine ⟨?_, ?_⟩
  · simp only [discreteTerminalPairing_def, ← dsi_combo]
    refine dsi_congr fun _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp only [discreteInitialPairing_def, ← dsi_combo]
    refine dsi_congr fun _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dual proximal gradient ascent objective in the first step of PDHG. -/
def pdhgDualObjective (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) (σ_φ : ℝ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    (φ_curr φ_h : DualTuple d N) : ℝ :=
  -discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr φ_h +
    discreteTerminalPairing T a b M deg ϱ_curr φ_h - discreteInitialPairing a b M deg ρ0_h φ_h -
    (1 / (2 * σ_φ)) * discreteDualBilinearForm T a b N_T M deg (φ_h - φ_curr) (φ_h - φ_curr)

theorem pdhgDualObjective_def (σ_φ : ℝ) (ρ0_h : Fin N → SpaceField d)
    (ρ_curr : Fin N → SpacetimeScalar d) (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N)
    (ϱ_curr : SpaceField d) (φ_curr φ_h : DualTuple d N) :
    pdhgDualObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr φ_h =
      -discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr φ_h +
        discreteTerminalPairing T a b M deg ϱ_curr φ_h -
        discreteInitialPairing a b M deg ρ0_h φ_h -
        (1 / (2 * σ_φ)) *
          discreteDualBilinearForm T a b N_T M deg (φ_h - φ_curr) (φ_h - φ_curr) := by rfl

/-- Equivalent dual minimization objective equal to `-pdhgDualObjective`. -/
def pdhgDualMinObjective (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) (σ_φ : ℝ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    (φ_curr φ_h : DualTuple d N) : ℝ :=
  discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr φ_h -
    discreteTerminalPairing T a b M deg ϱ_curr φ_h + discreteInitialPairing a b M deg ρ0_h φ_h +
    (1 / (2 * σ_φ)) * discreteDualBilinearForm T a b N_T M deg (φ_h - φ_curr) (φ_h - φ_curr)

theorem pdhgDualMinObjective_def (σ_φ : ℝ) (ρ0_h : Fin N → SpaceField d)
    (ρ_curr : Fin N → SpacetimeScalar d) (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N)
    (ϱ_curr : SpaceField d) (φ_curr φ_h : DualTuple d N) :
    pdhgDualMinObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr φ_h =
      discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr φ_h -
        discreteTerminalPairing T a b M deg ϱ_curr φ_h +
        discreteInitialPairing a b M deg ρ0_h φ_h +
        (1 / (2 * σ_φ)) *
          discreteDualBilinearForm T a b N_T M deg (φ_h - φ_curr) (φ_h - φ_curr) := by rfl

@[simp, grind =] theorem pdhgDualMinObjective_eq_neg (σ_φ : ℝ) (ρ0_h : Fin N → SpaceField d)
    (ρ_curr : Fin N → SpacetimeScalar d) (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N)
    (ϱ_curr : SpaceField d) (φ_curr φ_h : DualTuple d N) :
    pdhgDualMinObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr φ_h =
      -pdhgDualObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr φ_h := by
  rw [pdhgDualMinObjective_def, pdhgDualObjective_def]; ring

/-- Maximizing `pdhgDualObjective` over `S` is equivalent to minimizing `pdhgDualMinObjective`. -/
theorem isMaxOn_pdhgDualObjective_iff_isMinOn (S : Set (DualTuple d N)) (σ_φ : ℝ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    (φ_curr φ_next : DualTuple d N) :
    IsMaxOn (pdhgDualObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr)
        S φ_next ↔
      IsMinOn (pdhgDualMinObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr)
        S φ_next := by
  simp only [isMaxOn_iff, isMinOn_iff, pdhgDualMinObjective_eq_neg, neg_le_neg_iff]

/-- Exact equivalence between minimizing `pdhgDualMinObjective` on `[V_h^{deg+1}]^N` and the
discrete elliptic variational equation for all test tuples `ψ ∈ [V_h^{deg+1}]^N`. -/
theorem isMinOn_pdhgDualMinObjective_iff_variational (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {σ_φ : ℝ} (hσ_φ : 0 < σ_φ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    {φ_curr φ_next : DualTuple d N}
    (hφ_curr : ∀ i, φ_curr i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hφ_next : ∀ i, φ_next i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    IsMinOn (pdhgDualMinObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr)
        {φ | ∀ i, φ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)} φ_next ↔
      ∀ ψ : DualTuple d N, (∀ i, ψ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) →
        discreteDualBilinearForm T a b N_T M deg (φ_next - φ_curr) ψ =
          -σ_φ * discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr ψ +
            σ_φ * discreteTerminalPairing T a b M deg ϱ_curr ψ -
            σ_φ * discreteInitialPairing a b M deg ρ0_h ψ := by
  have hδ : ∀ i, (φ_next - φ_curr) i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) :=
    fun i ↦ Submodule.sub_mem _ (hφ_next i) (hφ_curr i)
  have hexpand : ∀ (ε : ℝ) {ψ : DualTuple d N},
      (∀ i, ψ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) →
      pdhgDualMinObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr
          ((1 : ℝ) • φ_next + ε • ψ) -
        pdhgDualMinObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr φ_next =
      ((1 / σ_φ) * (discreteDualBilinearForm T a b N_T M deg (φ_next - φ_curr) ψ +
          σ_φ * discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr ψ -
          σ_φ * discreteTerminalPairing T a b M deg ϱ_curr ψ +
          σ_φ * discreteInitialPairing a b M deg ρ0_h ψ)) * ε +
        ((1 / (2 * σ_φ)) * discreteDualBilinearForm T a b N_T M deg ψ ψ) * ε ^ 2 :=
      fun ε {ψ} hψ ↦ by
    have hsh : (1 : ℝ) • φ_next + ε • ψ - φ_curr = (1 : ℝ) • (φ_next - φ_curr) + ε • ψ := by
      ext; simp [add_sub_right_comm]
    have hsl := discreteSlice_combo (T := T) (a := a) (b := b) (M := M) (deg := deg)
      1 ε ϱ_curr ρ0_h φ_next ψ
    rw [pdhgDualMinObjective_def, pdhgDualMinObjective_def, hsh,
      discretePDEPairing_combo hT hNT hab hM 1 ε _ _ _ hφ_next hψ, hsl.1, hsl.2,
      discreteDualBilinearForm_combo_self hT hNT hab hM 1 ε hδ hψ]
    have : σ_φ ≠ 0 := hσ_φ.ne'; field_simp; ring
  rw [isMinOn_iff]; refine ⟨fun hmin ψ hψ ↦ ?_, fun hvar φ hφ ↦ ?_⟩
  · have hquad : ∀ ε : ℝ, 0 ≤ _ * ε + _ * ε ^ 2 := fun ε ↦ by
      have hle := sub_nonneg.mpr (hmin ((1 : ℝ) • φ_next + ε • ψ) fun i ↦ Submodule.add_mem _
        (Submodule.smul_mem _ 1 (hφ_next i)) (Submodule.smul_mem _ ε (hψ i)))
      rwa [hexpand ε hψ] at hle
    linarith [(mul_eq_zero.mp (linear_eq_zero_of_quad_nonneg hquad)).resolve_left
      (one_div_ne_zero hσ_φ.ne')]
  · have hψ : ∀ i, (φ - φ_next) i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) :=
      fun i ↦ Submodule.sub_mem _ (hφ i) (hφ_next i)
    have hd := hexpand 1 hψ
    rw [show (1 : ℝ) • φ_next + (1 : ℝ) • (φ - φ_next) = φ by ext; simp, hvar _ hψ] at hd
    have hnn := mul_nonneg (by positivity : 0 ≤ 1 / (2 * σ_φ))
      (discreteDualBilinearForm_self_nonneg (deg := deg) hT hNT hab hM (φ - φ_next))
    linarith

/-- Exact equivalence between maximizing `pdhgDualObjective` on `[V_h^{deg+1}]^N` and the discrete
elliptic variational equation. -/
theorem isMaxOn_pdhgDualObjective_iff_variational (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {σ_φ : ℝ} (hσ_φ : 0 < σ_φ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    {φ_curr φ_next : DualTuple d N}
    (hφ_curr : ∀ i, φ_curr i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hφ_next : ∀ i, φ_next i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    IsMaxOn (pdhgDualObjective T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr φ_curr)
        {φ | ∀ i, φ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)} φ_next ↔
      ∀ ψ : DualTuple d N, (∀ i, ψ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) →
        discreteDualBilinearForm T a b N_T M deg (φ_next - φ_curr) ψ =
          -σ_φ * discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr ψ +
            σ_φ * discreteTerminalPairing T a b M deg ϱ_curr ψ -
            σ_φ * discreteInitialPairing a b M deg ρ0_h ψ :=
  (isMaxOn_pdhgDualObjective_iff_isMinOn _ _ _ _ _ _ _ _ _).trans
    (isMinOn_pdhgDualMinObjective_iff_variational hT hNT hab hM hσ_φ ρ0_h ρ_curr m_curr s_curr
      ϱ_curr hφ_curr hφ_next)

end DualStep

end Papers.arxiv_2404_01586
end
end
