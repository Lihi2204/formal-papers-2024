module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_09311.SimplicialMesh
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Scalar Conservation Law Finite Element Discretization and Nodal Viscosity Scheme

Formalizes the continuous scalar conservation law, semi-discrete continuous piecewise-linear (`P₁`)
Galerkin formulation, exact cellwise/patchwise/global/interval `L^∞` flux-derivative suprema,
first-order scalar nodal artificial viscosity, unregularized and viscosity-regularized lumped-mass
forward-Euler schemes, chain-rule flux divergence identity, and convex-combination decomposition
from Dao–Nazarov (`arXiv:2404.09311v1`, 2024-04-14), proved under standard Lean axioms:

1. **Continuous and semi-discrete scalar conservation laws**: `SolvesScalarConservationLaw`,
   `SatisfiesDiscreteBounds`, `cellFluxDiv`, `SolvesSemiDiscreteScalarGalerkin`, and
   `unregularizedScalarEulerUpdate`.
2. **Exact `L^∞` flux-derivative suprema**: `cellFluxSup`, `patchFluxSup`, `meshFluxSup`, and
   `intervalFluxSup`, with nonnegativity, compact supremum bounds, monotonicity, and constant-speed
   evaluations.
3. **Gradient/quality invariants and scalar nodal viscosity**: `patchGradMaxInclusive`,
   `globalMaxGradNorm` (`0 < globalMaxGradNorm M`), `globalMaxMeshQuality`
   (`1 ≤ globalMaxMeshQuality M`), `scalarNodalViscosity`, `scalarNodalViscosityInclusive`, and 1D
   identities (`scalarNodalViscosity_eq_inclusive_dim_one`).
4. **Chain-rule divergence identity and convex-combination structure**: `cellFluxDiv_eq_inner_deriv`
   (`∇ · f(q_h^n) = f'(q_h^n) · ∇q_h^n`), `cellConvectiveIntegral`, `scalarEulerUpdate`,
   `diagCoeff`, `offDiagCoeff`, `scalarEulerUpdate_eq_linear_comb`, and
   `diagCoeff_add_sum_offDiagCoeff_eq_one`.

## Source correspondence

* Staged source `mhd2.tex`: Appendix A (`\label{Sec:scalar}`, lines 1185–1365 and 1479–1522).

## Formalization Notes

* In dimensions `d ≥ 2`, `\label{eq:eps:scal}` prints `max_{i ≠ j ∈ I(S_i)} |∇φ_j|`, whereas line
  1446 uses `max_{j ∈ I(S_i)} |∇φ_j|`. Both `scalarNodalViscosity` and
  `scalarNodalViscosityInclusive` are defined here and proved equal in `d = 1`
  (`scalarNodalViscosity_eq_inclusive_dim_one`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory Set FiniteElement
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Continuous Scalar Conservation Law, Galerkin Formulation, and Unregularized Euler -/

section ContinuousAndGalerkin

/-- Spatial divergence `∇ · (f ∘ u)(x)` of a nonlinear scalar flux `f : ℝ → ℝ^d` composed with a
scalar field `u : ℝ^d → ℝ`, computed from coordinate Fréchet derivatives. -/
def scalarFluxDiv {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, fderiv ℝ (fun y ↦ f (u y) k) x (EuclideanSpace.single k 1)
theorem scalarFluxDiv_def {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : scalarFluxDiv f u =
      fun x ↦ ∑ k : Fin d, fderiv ℝ (fun y ↦ f (u y) k) x (EuclideanSpace.single k 1) := by rfl
@[simp, grind =] theorem scalarFluxDiv_apply {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarFluxDiv f u x =
      ∑ k : Fin d, fderiv ℝ (fun y ↦ f (u y) k) x (EuclideanSpace.single k 1) := by rfl

/-- Classical solution predicate for the initial-value scalar conservation law
`∂_t q + ∇ · f(q) = 0` on `Ω × [0, ∞)` with initial data `q(0, x) = q₀(x)` on `Ω`. -/
def SolvesScalarConservationLaw {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, q 0 x = q₀ x) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, deriv (fun s ↦ q s x) t + scalarFluxDiv f (q t) x = 0
@[simp, grind =] theorem solvesScalarConservationLaw_iff {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesScalarConservationLaw f Ω q₀ q ↔ (∀ x ∈ Ω, q 0 x = q₀ x) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, deriv (fun s ↦ q s x) t + scalarFluxDiv f (q t) x = 0 := by rfl

theorem solvesScalarConservationLaw_const {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    SolvesScalarConservationLaw f Ω (fun _ ↦ c) (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ by simp [scalarFluxDiv_apply]⟩

/-- Nodal discrete maximum-principle enclosure `qMin ≤ Q_j ≤ qMax` across all mesh nodes `j : ι`. -/
def SatisfiesDiscreteBounds {ι : Type*} (Q : ι → ℝ) (qMin qMax : ℝ) : Prop :=
  ∀ j : ι, qMin ≤ Q j ∧ Q j ≤ qMax
@[simp, grind =] theorem satisfiesDiscreteBounds_iff {ι : Type*} (Q : ι → ℝ) (qMin qMax : ℝ) :
    SatisfiesDiscreteBounds Q qMin qMax ↔ ∀ j : ι, qMin ≤ Q j ∧ Q j ≤ qMax := by rfl

theorem satisfiesDiscreteBounds_iff_inf_le_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → ℝ) (qMin qMax : ℝ) :
    SatisfiesDiscreteBounds Q qMin qMax ↔
      qMin ≤ Finset.univ.inf' Finset.univ_nonempty Q ∧
        Finset.univ.inf' Finset.univ_nonempty Q ≤ Finset.univ.sup' Finset.univ_nonempty Q ∧
        Finset.univ.sup' Finset.univ_nonempty Q ≤ qMax := by
  refine ⟨fun h ↦ ?_, fun ⟨hlo, _, hhi⟩ j ↦ ⟨hlo.trans (Finset.inf'_le Q (Finset.mem_univ j)),
    (Finset.le_sup' Q (Finset.mem_univ j)).trans hhi⟩⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ⟨(Finset.le_inf'_iff _ _).mpr fun j _ ↦ (h j).1,
    (Finset.inf'_le Q (Finset.mem_univ j₀)).trans (Finset.le_sup' Q (Finset.mem_univ j₀)),
    (Finset.sup'_le_iff _ _).mpr fun j _ ↦ (h j).2⟩

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Cellwise flux divergence `(∇ · f(q_h|_K))(x)` on cell `K` for nodal state `Q : ι → ℝ`. -/
def cellFluxDiv (M : SimplicialP1Mesh d κ ι) (f : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (K : κ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, fderiv ℝ (fun y ↦ f (M.evalOnCell K Q y) k) x (EuclideanSpace.single k 1)
theorem cellFluxDiv_def (M : SimplicialP1Mesh d κ ι) (f : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (K : κ) (x : EuclideanSpace ℝ (Fin d)) : cellFluxDiv M f Q K x =
      ∑ k : Fin d, fderiv ℝ (fun y ↦ f (M.evalOnCell K Q y) k) x (EuclideanSpace.single k 1) := by
  rfl
@[simp] theorem cellFluxDiv_eq_scalarFluxDiv (M : SimplicialP1Mesh d κ ι)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (K : κ) (x : EuclideanSpace ℝ (Fin d)) :
    cellFluxDiv M f Q K x = scalarFluxDiv f (M.evalOnCell K Q) x := by rfl

/-- Semi-discrete `P₁` Galerkin formulation `(∂_t q_h + ∇ · f(q_h), v_h) = 0` for all `v_h ∈ X_h`.
-/
def SolvesSemiDiscreteScalarGalerkin (M : SimplicialP1Mesh d κ ι)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ V : ι → ℝ, ∑ K : κ, ∫ x in (M.cell K).closedInterior,
    (M.evalOnCell K (fun j ↦ deriv (fun s ↦ Q s j) t) x + cellFluxDiv M f (Q t) K x) *
      M.evalOnCell K V x ∂volume = 0
@[simp, grind =] theorem solvesSemiDiscreteScalarGalerkin_iff (M : SimplicialP1Mesh d κ ι)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ℝ → ι → ℝ) :
    SolvesSemiDiscreteScalarGalerkin M f Q ↔ ∀ t : ℝ, 0 ≤ t → ∀ V : ι → ℝ,
      ∑ K : κ, ∫ x in (M.cell K).closedInterior,
        (M.evalOnCell K (fun j ↦ deriv (fun s ↦ Q s j) t) x + cellFluxDiv M f (Q t) K x) *
          M.evalOnCell K V x ∂volume = 0 := by rfl

/-- Unregularized lumped-mass forward-Euler update solving
`m_i (Q^{n+1}_i - Q^n_i) / τ + ∫_{S_i} (∇ · f(q_h^n)) φ_i dx = 0` for `Q^{n+1}_i`. -/
def unregularizedScalarEulerUpdate (M : SimplicialP1Mesh d κ ι)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (Q : ι → ℝ) (i : ι) : ℝ :=
  Q i - (τ / M.lumpedMass i) * ∑ K ∈ M.patchCells i,
    ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume
theorem unregularizedScalarEulerUpdate_def (M : SimplicialP1Mesh d κ ι)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    unregularizedScalarEulerUpdate M f τ Q i = Q i - (τ / M.lumpedMass i) * ∑ K ∈ M.patchCells i,
      ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume := by rfl

theorem eq_unregularizedScalarEulerUpdate_iff (M : SimplicialP1Mesh d κ ι)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ≠ 0) (Q Q_next : ι → ℝ) (i : ι) :
    Q_next i = unregularizedScalarEulerUpdate M f τ Q i ↔
      M.lumpedMass i * ((Q_next i - Q i) / τ) + (∑ K ∈ M.patchCells i,
        ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume) = 0 :=
  by
  rw [unregularizedScalarEulerUpdate_def]
  have hm : M.lumpedMass i ≠ 0 := (M.lumpedMass_pos i).ne'
  set I := ∑ K ∈ M.patchCells i,
    ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume
  refine ⟨fun h ↦ by rw [h]; field_simp [hm, hτ]; ring, fun h ↦ ?_⟩
  have hmul : (τ / M.lumpedMass i) * (M.lumpedMass i * ((Q_next i - Q i) / τ) + I) = 0 := by
    rw [h, mul_zero]
  have hsimp : (τ / M.lumpedMass i) * (M.lumpedMass i * ((Q_next i - Q i) / τ) + I) =
      Q_next i - Q i + (τ / M.lumpedMass i) * I := by field_simp [hm, hτ]
  linarith

end ContinuousAndGalerkin

/-! ### 2. Exact Cellwise, Patchwise, Meshwise, and Interval `L^∞` Flux-Derivative Suprema -/

section FluxSuprema

private lemma real_sSup_nonneg_of_forall {s : Set ℝ} (h : ∀ y ∈ s, 0 ≤ y) : 0 ≤ sSup s := by
  by_cases hs : s.Nonempty
  · by_cases hbdd : BddAbove s
    · obtain ⟨y, hy⟩ := hs; exact (h y hy).trans (le_csSup hbdd hy)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Cellwise supremum `‖f'(q_h|_K)‖_{L^∞(K)}` over the closed simplex `(M.cell K).closedInterior`.
-/
def cellFluxSup (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (K : κ) : ℝ :=
  sSup ((fun x ↦ ‖fDeriv (M.evalOnCell K Q x)‖) '' (M.cell K).closedInterior)
theorem cellFluxSup_def (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (K : κ) : cellFluxSup M fDeriv Q K =
      sSup ((fun x ↦ ‖fDeriv (M.evalOnCell K Q x)‖) '' (M.cell K).closedInterior) := by rfl

/-- Patchwise supremum `λ_{max,i}(q_h) = ‖f'(q_h)‖_{L^∞(S_i)} = max_{K ∈ S_i} cellFluxSup K`. -/
def patchFluxSup (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (i : ι) : ℝ :=
  (M.patchCells i).sup' (M.patchCells_nonempty i) (cellFluxSup M fDeriv Q)
theorem patchFluxSup_def (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (i : ι) : patchFluxSup M fDeriv Q i =
      (M.patchCells i).sup' (M.patchCells_nonempty i) (cellFluxSup M fDeriv Q) := by rfl

/-- Global meshwise supremum `‖f'(q_h)‖_{L^∞(Ω)} = max_{K ∈ T_h} cellFluxSup K`. -/
def meshFluxSup [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) : ℝ :=
  Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
    (cellFluxSup M fDeriv Q)
theorem meshFluxSup_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) : meshFluxSup M fDeriv Q =
      Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
        (cellFluxSup M fDeriv Q) := by rfl

/-- State-interval supremum `sup_{q ∈ [qMin, qMax]} ‖f'(q)‖` over a compact invariant interval. -/
def intervalFluxSup {d' : ℕ} (fDeriv : ℝ → EuclideanSpace ℝ (Fin d')) (qMin qMax : ℝ) : ℝ :=
  sSup ((fun q ↦ ‖fDeriv q‖) '' Set.Icc qMin qMax)
theorem intervalFluxSup_def {d' : ℕ} (fDeriv : ℝ → EuclideanSpace ℝ (Fin d')) (qMin qMax : ℝ) :
    intervalFluxSup fDeriv qMin qMax = sSup ((fun q ↦ ‖fDeriv q‖) '' Set.Icc qMin qMax) := by rfl

theorem cellFluxSup_nonneg (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (K : κ) : 0 ≤ cellFluxSup M fDeriv Q K := by
  rw [cellFluxSup_def]; exact real_sSup_nonneg_of_forall fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
theorem patchFluxSup_nonneg (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (Q : ι → ℝ) (i : ι) : 0 ≤ patchFluxSup M fDeriv Q i := by
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (cellFluxSup_nonneg M fDeriv Q K).trans (Finset.le_sup' (cellFluxSup M fDeriv Q) hK)
theorem meshFluxSup_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) : 0 ≤ meshFluxSup M fDeriv Q := by
  obtain ⟨K⟩ := M.nonempty_cell_of_nonempty_node
  exact (cellFluxSup_nonneg M fDeriv Q K).trans
    (Finset.le_sup' (cellFluxSup M fDeriv Q) (Finset.mem_univ K))
theorem intervalFluxSup_nonneg {d' : ℕ} (fDeriv : ℝ → EuclideanSpace ℝ (Fin d'))
    (qMin qMax : ℝ) : 0 ≤ intervalFluxSup fDeriv qMin qMax := by
  rw [intervalFluxSup_def]; exact real_sSup_nonneg_of_forall fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

theorem norm_fDeriv_le_cellFluxSup (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ) (K : κ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell K).closedInterior) :
    ‖fDeriv (M.evalOnCell K Q x)‖ ≤ cellFluxSup M fDeriv Q K := by
  rw [cellFluxSup_def]
  have hcont : Continuous fun y ↦ ‖fDeriv (M.evalOnCell K Q y)‖ :=
    (hf.comp (M.evalOnCell K Q).continuous_of_finiteDimensional).norm
  exact le_csSup ((M.cellClosedInterior_isCompact K).bddAbove_image hcont.continuousOn)
    (Set.mem_image_of_mem _ hx)

theorem cellFluxSup_le_of_forall (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (K : κ) {c : ℝ}
    (hc : ∀ x ∈ (M.cell K).closedInterior, ‖fDeriv (M.evalOnCell K Q x)‖ ≤ c) :
    cellFluxSup M fDeriv Q K ≤ c := by
  rw [cellFluxSup_def]
  exact csSup_le ((M.cellClosedInterior_nonempty K).image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hc x hx
theorem cellFluxSup_le_patchFluxSup (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) {K : κ} {l : ι}
    (hK : K ∈ M.patchCells l) : cellFluxSup M fDeriv Q K ≤ patchFluxSup M fDeriv Q l :=
  Finset.le_sup' (cellFluxSup M fDeriv Q) hK
theorem norm_fDeriv_le_patchFluxSup (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {K : κ} {l : ι} (hK : K ∈ M.patchCells l)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell K).closedInterior) :
    ‖fDeriv (M.evalOnCell K Q x)‖ ≤ patchFluxSup M fDeriv Q l :=
  (norm_fDeriv_le_cellFluxSup M hf Q K hx).trans (cellFluxSup_le_patchFluxSup M fDeriv Q hK)
theorem cellFluxSup_le_meshFluxSup [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (K : κ) :
    cellFluxSup M fDeriv Q K ≤ meshFluxSup M fDeriv Q :=
  Finset.le_sup' (cellFluxSup M fDeriv Q) (Finset.mem_univ K)
theorem patchFluxSup_le_meshFluxSup [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    patchFluxSup M fDeriv Q i ≤ meshFluxSup M fDeriv Q := by
  rw [patchFluxSup_def, Finset.sup'_le_iff]; exact fun K _ ↦ cellFluxSup_le_meshFluxSup M fDeriv Q K
theorem norm_fDeriv_le_meshFluxSup [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ) (K : κ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell K).closedInterior) :
    ‖fDeriv (M.evalOnCell K Q x)‖ ≤ meshFluxSup M fDeriv Q :=
  (norm_fDeriv_le_cellFluxSup M hf Q K hx).trans (cellFluxSup_le_meshFluxSup M fDeriv Q K)
theorem norm_fDeriv_le_intervalFluxSup {d' : ℕ} {fDeriv : ℝ → EuclideanSpace ℝ (Fin d')}
    (hf : Continuous fDeriv) {q qMin qMax : ℝ} (hq : q ∈ Set.Icc qMin qMax) :
    ‖fDeriv q‖ ≤ intervalFluxSup fDeriv qMin qMax := by
  rw [intervalFluxSup_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hf.norm.continuousOn) (Set.mem_image_of_mem _ hq)
theorem intervalFluxSup_le_of_forall {d' : ℕ} (fDeriv : ℝ → EuclideanSpace ℝ (Fin d'))
    {qMin qMax c : ℝ} (hle : qMin ≤ qMax) (hc : ∀ q ∈ Set.Icc qMin qMax, ‖fDeriv q‖ ≤ c) :
    intervalFluxSup fDeriv qMin qMax ≤ c := by
  rw [intervalFluxSup_def]
  exact csSup_le ((Set.nonempty_Icc.mpr hle).image _) fun _ ⟨q, hq, hy⟩ ↦ hy ▸ hc q hq
theorem meshFluxSup_le_intervalFluxSup [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv)
    {Q : ι → ℝ} {qMin qMax : ℝ} (hQ : ∀ j : ι, qMin ≤ Q j ∧ Q j ≤ qMax) :
    meshFluxSup M fDeriv Q ≤ intervalFluxSup fDeriv qMin qMax := by
  rw [meshFluxSup_def, Finset.sup'_le_iff]
  exact fun K _ ↦ cellFluxSup_le_of_forall M fDeriv Q K fun x hx ↦
    norm_fDeriv_le_intervalFluxSup hf (M.evalOnCell_mem_Icc K (fun j _ ↦ hQ j) hx)

@[simp] theorem cellFluxSup_const (M : SimplicialP1Mesh d κ ι)
    (v : EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (K : κ) :
    cellFluxSup M (fun _ ↦ v) Q K = ‖v‖ := by
  rw [cellFluxSup_def, (M.cellClosedInterior_nonempty K).image_const, csSup_singleton]
@[simp] theorem patchFluxSup_const (M : SimplicialP1Mesh d κ ι)
    (v : EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    patchFluxSup M (fun _ ↦ v) Q i = ‖v‖ := by simp [patchFluxSup_def]
@[simp] theorem meshFluxSup_const [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (v : EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) :
    meshFluxSup M (fun _ ↦ v) Q = ‖v‖ := by simp [meshFluxSup_def]
@[simp] theorem intervalFluxSup_const {d' : ℕ} (v : EuclideanSpace ℝ (Fin d'))
    {qMin qMax : ℝ} (hle : qMin ≤ qMax) :
    intervalFluxSup (fun _ ↦ v) qMin qMax = ‖v‖ := by
  rw [intervalFluxSup_def, (Set.nonempty_Icc.mpr hle).image_const, csSup_singleton]

end FluxSuprema

/-! ### 3. Gradient/Quality Invariants, Scalar Nodal Viscosity, and One-Dimensional Identities -/

section ScalarNodalViscosity

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Inclusive patch gradient maximum `max_{j ∈ I(S_i)} |∇φ_j|` across all vertices in `S_i`. -/
def patchGradMaxInclusive (M : SimplicialP1Mesh d κ ι) (i : ι) : ℝ :=
  (M.patchVerts i).sup' (M.patchVerts_nonempty i) M.shapeGradNorm
theorem patchGradMaxInclusive_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    patchGradMaxInclusive M i =
      (M.patchVerts i).sup' (M.patchVerts_nonempty i) M.shapeGradNorm := by rfl
theorem shapeGradNorm_le_patchGradMaxInclusive (M : SimplicialP1Mesh d κ ι) {i j : ι}
    (hj : j ∈ M.patchVerts i) : M.shapeGradNorm j ≤ patchGradMaxInclusive M i :=
  Finset.le_sup' M.shapeGradNorm hj
theorem patchGradMaxInclusive_pos (M : SimplicialP1Mesh d κ ι) (i : ι) :
    0 < patchGradMaxInclusive M i :=
  (M.shapeGradNorm_pos i).trans_le
    (shapeGradNorm_le_patchGradMaxInclusive M (M.mem_patchVerts_self i))
theorem patchGradMaxInclusive_nonneg (M : SimplicialP1Mesh d κ ι) (i : ι) :
    0 ≤ patchGradMaxInclusive M i := (patchGradMaxInclusive_pos M i).le
theorem patchGradIndicator_le_patchGradMaxInclusive (M : SimplicialP1Mesh d κ ι) (i : ι) :
    patchGradIndicator M i ≤ patchGradMaxInclusive M i := by
  rw [patchGradIndicator_def, Finset.sup'_le_iff]
  exact fun _ hj ↦ shapeGradNorm_le_patchGradMaxInclusive M ((M.mem_patchNeighbors_iff).mp hj).2

/-- Global maximum shape-function gradient norm `max_{j ∈ V} |∇φ_j|`. -/
def globalMaxGradNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M.shapeGradNorm
theorem globalMaxGradNorm_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    globalMaxGradNorm M = Finset.univ.sup' Finset.univ_nonempty M.shapeGradNorm := by rfl
theorem shapeGradNorm_le_globalMaxGradNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (j : ι) :
    M.shapeGradNorm j ≤ globalMaxGradNorm M :=
  Finset.le_sup' M.shapeGradNorm (Finset.mem_univ j)
theorem patchGradMaxInclusive_le_globalMaxGradNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (i : ι) : patchGradMaxInclusive M i ≤ globalMaxGradNorm M := by
  rw [patchGradMaxInclusive_def, Finset.sup'_le_iff]
  exact fun j _ ↦ shapeGradNorm_le_globalMaxGradNorm M j
theorem patchGradIndicator_le_globalMaxGradNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (i : ι) : patchGradIndicator M i ≤ globalMaxGradNorm M :=
  (patchGradIndicator_le_patchGradMaxInclusive M i).trans
    (patchGradMaxInclusive_le_globalMaxGradNorm M i)
theorem globalMaxGradNorm_pos [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    0 < globalMaxGradNorm M := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (M.shapeGradNorm_pos j).trans_le (shapeGradNorm_le_globalMaxGradNorm M j)
theorem globalMaxGradNorm_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    0 ≤ globalMaxGradNorm M := (globalMaxGradNorm_pos M).le

/-- Global maximum nodal mesh quality `ϰ = max_{j ∈ V} ϰ_j`. -/
def globalMaxMeshQuality [Nonempty ι] (M : SimplicialP1Mesh d κ ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M.meshQuality
theorem globalMaxMeshQuality_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    globalMaxMeshQuality M = Finset.univ.sup' Finset.univ_nonempty M.meshQuality := by rfl
theorem meshQuality_le_globalMaxMeshQuality [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (j : ι) :
    M.meshQuality j ≤ globalMaxMeshQuality M :=
  Finset.le_sup' M.meshQuality (Finset.mem_univ j)
theorem one_le_globalMaxMeshQuality [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    1 ≤ globalMaxMeshQuality M := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (M.one_le_meshQuality j).trans (meshQuality_le_globalMaxMeshQuality M j)
theorem globalMaxMeshQuality_pos [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    0 < globalMaxMeshQuality M := zero_lt_one.trans_le (one_le_globalMaxMeshQuality M)
theorem globalMaxMeshQuality_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    0 ≤ globalMaxMeshQuality M := (globalMaxMeshQuality_pos M).le

/-- First-order scalar nodal artificial viscosity
`ε_i(q_h) = C_i * m_i * ‖f'(q_h)‖_{L^∞(S_i)} * max_{j ∈ I(S_i) \ {i}} |∇φ_j|`. -/
def scalarNodalViscosity (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) : ℝ :=
  nodalViscosityConst M i * M.lumpedMass i * patchFluxSup M fDeriv Q i * patchGradIndicator M i
theorem scalarNodalViscosity_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    scalarNodalViscosity M fDeriv Q i =
      nodalViscosityConst M i * M.lumpedMass i * patchFluxSup M fDeriv Q i *
        patchGradIndicator M i := by rfl

/-- Inclusive-patch first-order scalar nodal artificial viscosity
`ε_i(q_h) = C_i * m_i * ‖f'(q_h)‖_{L^∞(S_i)} * max_{j ∈ I(S_i)} |∇φ_j|`. -/
def scalarNodalViscosityInclusive (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) : ℝ :=
  nodalViscosityConst M i * M.lumpedMass i * patchFluxSup M fDeriv Q i * patchGradMaxInclusive M i
theorem scalarNodalViscosityInclusive_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    scalarNodalViscosityInclusive M fDeriv Q i =
      nodalViscosityConst M i * M.lumpedMass i * patchFluxSup M fDeriv Q i *
        patchGradMaxInclusive M i := by rfl

theorem scalarNodalViscosity_nonneg (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    0 ≤ scalarNodalViscosity M fDeriv Q i := by
  rw [scalarNodalViscosity_def]; have := nodalViscosityConst_pos M i; have := M.lumpedMass_pos i
  have := patchFluxSup_nonneg M fDeriv Q i; have := patchGradIndicator_nonneg M i; positivity
theorem scalarNodalViscosityInclusive_nonneg (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    0 ≤ scalarNodalViscosityInclusive M fDeriv Q i := by
  rw [scalarNodalViscosityInclusive_def]; have := nodalViscosityConst_pos M i
  have := M.lumpedMass_pos i; have := patchFluxSup_nonneg M fDeriv Q i
  have := patchGradMaxInclusive_nonneg M i; positivity
theorem scalarNodalViscosity_le_inclusive (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    scalarNodalViscosity M fDeriv Q i ≤ scalarNodalViscosityInclusive M fDeriv Q i := by
  rw [scalarNodalViscosity_def, scalarNodalViscosityInclusive_def]
  refine mul_le_mul_of_nonneg_left (patchGradIndicator_le_patchGradMaxInclusive M i) ?_
  have := nodalViscosityConst_pos M i; have := M.lumpedMass_pos i
  have := patchFluxSup_nonneg M fDeriv Q i; positivity

theorem norm_cellShapeGrad_eq_of_dim_one {κ' ι' : Type*} [Fintype κ'] [Fintype ι']
    [DecidableEq κ'] [DecidableEq ι'] (M : SimplicialP1Mesh 1 κ' ι') {K : κ'} {i j : ι'}
    (hi : i ∈ M.cellVerts K) (hj : j ∈ M.cellVerts K) :
    ‖M.cellShapeGrad K i‖ = ‖M.cellShapeGrad K j‖ := by
  by_cases hij : i = j
  · subst hij; rfl
  · obtain ⟨a, rfl⟩ := (M.mem_cellVerts_iff).mp hi; obtain ⟨b, rfl⟩ := (M.mem_cellVerts_iff).mp hj
    have hab : a ≠ b := fun h ↦ hij (congrArg (M.vert K) h)
    have hsum := M.sum_cellShapeGrad_eq_zero K
    rw [M.cellVerts_def, Finset.sum_image (fun x _ y _ h ↦ M.vert_injective K h),
      Fin.sum_univ_two] at hsum
    have hneg : M.cellShapeGrad K (M.vert K a) = -M.cellShapeGrad K (M.vert K b) := by
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact eq_neg_of_add_eq_zero_left hsum
      · exact eq_neg_of_add_eq_zero_right hsum
      · exact (hab rfl).elim
    rw [hneg, norm_neg]

theorem patchGradIndicator_eq_patchGradMaxInclusive_dim_one {κ' ι' : Type*}
    [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι']
    (M : SimplicialP1Mesh 1 κ' ι') (i : ι') :
    patchGradIndicator M i = patchGradMaxInclusive M i := by
  refine le_antisymm (patchGradIndicator_le_patchGradMaxInclusive M i) ?_
  rw [patchGradMaxInclusive_def, Finset.sup'_le_iff]; intro j hj
  by_cases hji : j = i
  · subst hji; rw [M.shapeGradNorm_def, Finset.sup'_le_iff]; intro K hKi
    have hiK : j ∈ M.cellVerts K := (M.mem_patchCells_iff).mp hKi
    obtain ⟨a, ha⟩ := (M.mem_cellVerts_iff).mp hiK
    let b : Fin 2 := 1 - a
    have hba : b ≠ a := by fin_cases a <;> decide
    have hjb_ne : M.vert K b ≠ j := fun heq ↦ hba (M.vert_injective K (heq.trans ha.symm))
    have hjb_K : M.vert K b ∈ M.cellVerts K := (M.mem_cellVerts_iff).mpr ⟨b, rfl⟩
    have hjb_nb : M.vert K b ∈ M.patchNeighbors j :=
      (M.mem_patchNeighbors_iff).mpr ⟨hjb_ne, (M.mem_patchVerts_iff).mpr ⟨K, hKi, hjb_K⟩⟩
    exact (norm_cellShapeGrad_eq_of_dim_one M hiK hjb_K).trans_le
      ((M.norm_cellShapeGrad_le_shapeGradNorm ((M.mem_patchCells_iff).mpr hjb_K)).trans
        (shapeGradNorm_le_patchGradIndicator M hjb_nb))
  · exact shapeGradNorm_le_patchGradIndicator M ((M.mem_patchNeighbors_iff).mpr ⟨hji, hj⟩)

theorem scalarNodalViscosity_eq_inclusive_dim_one {κ' ι' : Type*}
    [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι']
    (M : SimplicialP1Mesh 1 κ' ι') (fDeriv : ℝ → EuclideanSpace ℝ (Fin 1))
    (Q : ι' → ℝ) (i : ι') :
    scalarNodalViscosity M fDeriv Q i = scalarNodalViscosityInclusive M fDeriv Q i := by
  rw [scalarNodalViscosity_def, scalarNodalViscosityInclusive_def,
    patchGradIndicator_eq_patchGradMaxInclusive_dim_one]

theorem scalarNodalViscosity_eq_inclusive_dim_one_fun {κ' ι' : Type*}
    [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι']
    (M : SimplicialP1Mesh 1 κ' ι') (fDeriv : ℝ → EuclideanSpace ℝ (Fin 1)) (Q : ι' → ℝ) :
    scalarNodalViscosity M fDeriv Q = scalarNodalViscosityInclusive M fDeriv Q :=
  funext (scalarNodalViscosity_eq_inclusive_dim_one M fDeriv Q)

end ScalarNodalViscosity

/-! ### 4. Chain-Rule Divergence Identity, Regularized Lumped Euler, and Convex Combination -/

section RegularizedScheme

private lemma hasFDerivAt_affineMap_euclidean {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt p p.linear.toContinuousLinearMap x := by
  have hp_eq : (p : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun y ↦ p.linear.toContinuousLinearMap y + p 0 := by
    ext y; simpa [vadd_eq_add] using p.map_vadd 0 y
  rw [hp_eq]; exact p.linear.toContinuousLinearMap.hasFDerivAt.add_const (p 0)

private lemma hasDerivAt_coord_euclidean {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hf : DifferentiableAt ℝ f q) (k : Fin d) :
    HasDerivAt (fun s ↦ f s k) (deriv f q k) q := by
  let projk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  exact (projk.hasFDerivAt.comp_hasDerivAt q hf.hasDerivAt :
    HasDerivAt (projk ∘ f) (projk (deriv f q)) q)

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Chain-rule flux divergence identity**: for differentiable `f : ℝ → ℝ^d`, the divergence of
`f(q_h|_K)` on cell `K` equals `⟪f'(q_h|_K(x)), ∇(q_h|_K)⟫`. -/
theorem cellFluxDiv_eq_inner_deriv (M : SimplicialP1Mesh d κ ι)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f)
    (Q : ι → ℝ) (K : κ) (x : EuclideanSpace ℝ (Fin d)) :
    cellFluxDiv M f Q K x = ⟪deriv f (M.evalOnCell K Q x), M.gradOnCell K Q⟫ := by
  rw [cellFluxDiv_def, M.gradOnCell_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : HasFDerivAt (fun y ↦ f (M.evalOnCell K Q y) k)
      ((deriv f (M.evalOnCell K Q x) k) • (M.evalOnCell K Q).linear.toContinuousLinearMap) x :=
    (hasDerivAt_coord_euclidean (hf (M.evalOnCell K Q x)) k).comp_hasFDerivAt x
      (hasFDerivAt_affineMap_euclidean (M.evalOnCell K Q) x)
  rw [hcomp.fderiv, smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul,
    RCLike.inner_apply, conj_trivial, affineGrad_ofLp, mul_comm]

/-- Cellwise convective integral `∫_K ⟪f'(q_h^n(x)), ∇q_h^n(x)⟫ φ_i(x) dx`. -/
def cellConvectiveIntegral (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (K : κ) (i : ι) : ℝ :=
  ∫ x in (M.cell K).closedInterior,
    ⟪fDeriv (M.evalOnCell K Q x), M.gradOnCell K Q⟫ * M.cellShape K i x ∂volume
theorem cellConvectiveIntegral_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (K : κ) (i : ι) :
    cellConvectiveIntegral M fDeriv Q K i = ∫ x in (M.cell K).closedInterior,
      ⟪fDeriv (M.evalOnCell K Q x), M.gradOnCell K Q⟫ * M.cellShape K i x ∂volume := by rfl

theorem setIntegral_cellFluxDiv_mul_cellShape_eq_cellConvectiveIntegral
    (M : SimplicialP1Mesh d κ ι) {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f)
    (Q : ι → ℝ) (K : κ) (i : ι) :
    ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume =
      cellConvectiveIntegral M (deriv f) Q K i := by
  simp_rw [cellFluxDiv_eq_inner_deriv M hf Q K, cellConvectiveIntegral_def]

/-- Viscosity-regularized lumped-mass forward-Euler update:
`Q^{n+1}_i = Q^n_i - (τ / m_i) * (∑_{K ∈ S_i} ∫_K (f'(q_h^n) · ∇q_h^n) φ_i dx + b(q_h^n, φ_i))`.
-/
def scalarEulerUpdate (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) : ℝ :=
  Q i - (τ / M.lumpedMass i) *
    ((∑ K ∈ M.patchCells i, cellConvectiveIntegral M fDeriv Q K i) +
      M.viscousForm ε Q (Pi.single i 1))
theorem scalarEulerUpdate_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    scalarEulerUpdate M fDeriv ε τ Q i = Q i - (τ / M.lumpedMass i) *
      ((∑ K ∈ M.patchCells i, cellConvectiveIntegral M fDeriv Q K i) +
        M.viscousForm ε Q (Pi.single i 1)) := by rfl

theorem unregularizedScalarEulerUpdate_eq_scalarEulerUpdate_zero (M : SimplicialP1Mesh d κ ι)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    unregularizedScalarEulerUpdate M f τ Q i = scalarEulerUpdate M (deriv f) 0 τ Q i := by
  rw [unregularizedScalarEulerUpdate_def, scalarEulerUpdate_def]
  simp_rw [setIntegral_cellFluxDiv_mul_cellShape_eq_cellConvectiveIntegral M hf Q _ i]
  have hvisc0 : M.viscousForm 0 Q (Pi.single i 1) = 0 := by
    rw [M.viscousForm_def]; refine Finset.sum_eq_zero fun K _ ↦ ?_
    rw [M.cellViscousForm_def]; simp [M.evalOnCell_apply]
  rw [hvisc0, add_zero]

theorem eq_scalarEulerUpdate_iff (M : SimplicialP1Mesh d κ ι)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f) (ε : ι → ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (Q Q_next : ι → ℝ) (i : ι) :
    Q_next i = scalarEulerUpdate M (deriv f) ε τ Q i ↔
      M.lumpedMass i * ((Q_next i - Q i) / τ) + (∑ K ∈ M.patchCells i,
        ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume) +
        M.viscousForm ε Q (Pi.single i 1) = 0 := by
  rw [scalarEulerUpdate_def]
  simp_rw [setIntegral_cellFluxDiv_mul_cellShape_eq_cellConvectiveIntegral M hf Q _ i]
  have hm : M.lumpedMass i ≠ 0 := (M.lumpedMass_pos i).ne'
  set R := (∑ K ∈ M.patchCells i, cellConvectiveIntegral M (deriv f) Q K i) +
    M.viscousForm ε Q (Pi.single i 1)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    have h1 : M.lumpedMass i * ((Q i - τ / M.lumpedMass i * R - Q i) / τ) = -R := by
      field_simp [hm, hτ]; ring
    linarith
  · have hR : M.lumpedMass i * ((Q_next i - Q i) / τ) + R = 0 := by linarith
    have hmul : (τ / M.lumpedMass i) * (M.lumpedMass i * ((Q_next i - Q i) / τ) + R) = 0 := by
      rw [hR, mul_zero]
    have hsimp : (τ / M.lumpedMass i) * (M.lumpedMass i * ((Q_next i - Q i) / τ) + R) =
        Q_next i - Q i + (τ / M.lumpedMass i) * R := by field_simp [hm, hτ]
    linarith

private def cellPairTerm (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε Q : ι → ℝ) (i : ι) (K : κ) (j : ι) : ℝ :=
  (∫ x in (M.cell K).closedInterior,
      ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume) +
    (∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
      ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
        M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume)

/-- Diagonal coefficient `a_i` of `Q^n_i` in the linear-combination expansion of
`scalarEulerUpdate`. -/
def diagCoeff (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) : ℝ :=
  1 - (τ / M.lumpedMass i) * ∑ K ∈ M.patchCells i,
    ((∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K i⟫ * M.cellShape K i x ∂volume) +
      (∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
        ⟪M.cellJacobianAdj K (M.cellShapeGrad K i),
          M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume))
theorem diagCoeff_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    diagCoeff M fDeriv ε τ Q i = 1 - (τ / M.lumpedMass i) * ∑ K ∈ M.patchCells i,
      ((∫ x in (M.cell K).closedInterior,
          ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K i⟫ * M.cellShape K i x ∂volume) +
        (∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K i),
            M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume)) := by rfl

/-- Off-diagonal coefficient `b_{K,j}` for cell `K ∈ S_i` and vertex `j ∈ I(K) \ {i}` in the
linear-combination expansion of `scalarEulerUpdate`. -/
def offDiagCoeff (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ)
    (i : ι) (K : κ) (j : ι) : ℝ :=
  (τ / M.lumpedMass i) *
    (-(∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume) -
      (∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
        ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
          M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume))
theorem offDiagCoeff_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ)
    (i : ι) (K : κ) (j : ι) : offDiagCoeff M fDeriv ε τ Q i K j = (τ / M.lumpedMass i) *
      (-(∫ x in (M.cell K).closedInterior,
          ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume) -
        (∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
            M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume)) := by rfl

private lemma diagCoeff_eq_cellPairTerm (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    diagCoeff M fDeriv ε τ Q i =
      1 - (τ / M.lumpedMass i) * ∑ K ∈ M.patchCells i, cellPairTerm M fDeriv ε Q i K i := rfl

private lemma offDiagCoeff_eq_cellPairTerm (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ)
    (i : ι) (K : κ) (j : ι) :
    offDiagCoeff M fDeriv ε τ Q i K j =
      -(τ / M.lumpedMass i) * cellPairTerm M fDeriv ε Q i K j := by
  rw [offDiagCoeff_def, cellPairTerm]; ring

theorem cellConvectiveIntegral_eq_sum (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    (K : κ) (i : ι) :
    cellConvectiveIntegral M fDeriv Q K i = ∑ j ∈ M.cellVerts K, Q j *
      ∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume := by
  rw [cellConvectiveIntegral_def]
  have hfun : (fun x ↦ ⟪fDeriv (M.evalOnCell K Q x), M.gradOnCell K Q⟫ * M.cellShape K i x) =
      fun x ↦ ∑ j ∈ M.cellVerts K,
        Q j * (⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x) := by
    ext x; rw [M.gradOnCell_eq_sum, inner_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]; ring
  rw [hfun]
  have hint : ∀ j ∈ M.cellVerts K, IntegrableOn
      (fun x ↦ Q j * (⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x))
      (M.cell K).closedInterior volume := fun j _ ↦
    ((((hf.comp (M.evalOnCell K Q).continuous_of_finiteDimensional).inner continuous_const).mul
      (M.cellShape K i).continuous_of_finiteDimensional).const_mul
      _).continuousOn.integrableOn_compact (M.cellClosedInterior_isCompact K)
  rw [MeasureTheory.integral_finsetSum (M.cellVerts K) hint]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

/-- **Convex-combination decomposition**: for continuous `f'`, the regularized forward-Euler update
satisfies `Q^{n+1}_i = a_i * Q^n_i + ∑_{K ∈ S_i} ∑_{j ∈ I(K) \ {i}} b_{K,j} * Q^n_j`. -/
theorem scalarEulerUpdate_eq_linear_comb (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv)
    (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    scalarEulerUpdate M fDeriv ε τ Q i = diagCoeff M fDeriv ε τ Q i * Q i +
      ∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
        offDiagCoeff M fDeriv ε τ Q i K j * Q j := by
  rw [scalarEulerUpdate_def, M.viscousForm_single_right, diagCoeff_eq_cellPairTerm]
  simp_rw [offDiagCoeff_eq_cellPairTerm]
  have hcell : ∀ K ∈ M.patchCells i,
      cellConvectiveIntegral M fDeriv Q K i + M.cellViscousForm K ε Q (Pi.single i 1) =
        Q i * cellPairTerm M fDeriv ε Q i K i +
          ∑ j ∈ (M.cellVerts K).erase i, Q j * cellPairTerm M fDeriv ε Q i K j := fun K hK ↦ by
    rw [cellConvectiveIntegral_eq_sum M hf, M.cellViscousForm_single_right,
      ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ ((M.mem_patchCells_iff).mp hK)]
    congr 1
    · rw [cellPairTerm]; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [cellPairTerm]; ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hcell, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have htail : ∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
        (-(τ / M.lumpedMass i) * cellPairTerm M fDeriv ε Q i K j) * Q j =
      -(τ / M.lumpedMass i) * ∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
        Q j * cellPairTerm M fDeriv ε Q i K j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htail]; ring

/-- **Partition-of-unity sum-to-one identity**:
`a_i + ∑_{K ∈ S_i} ∑_{j ∈ I(K) \ {i}} b_{K,j} = 1` for every continuous `f'`, nodal viscosity `ε`,
time step `τ`, nodal state `Q`, and vertex `i`. -/
theorem diagCoeff_add_sum_offDiagCoeff_eq_one (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv)
    (ε : ι → ℝ) (τ : ℝ) (Q : ι → ℝ) (i : ι) :
    diagCoeff M fDeriv ε τ Q i +
      ∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
        offDiagCoeff M fDeriv ε τ Q i K j = 1 := by
  have hcell_zero : ∀ K ∈ M.patchCells i,
      ∑ j ∈ M.cellVerts K, cellPairTerm M fDeriv ε Q i K j = 0 := fun K _ ↦ by
    simp only [cellPairTerm]; rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ M.cellVerts K, ∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume = 0 := by
      have hint : ∀ j ∈ M.cellVerts K, IntegrableOn
          (fun x ↦ ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x)
          (M.cell K).closedInterior volume := fun j _ ↦
        (((hf.comp (M.evalOnCell K Q).continuous_of_finiteDimensional).inner continuous_const).mul
          (M.cellShape K i).continuous_of_finiteDimensional).continuousOn.integrableOn_compact
          (M.cellClosedInterior_isCompact K)
      rw [← MeasureTheory.integral_finsetSum (M.cellVerts K) hint]
      have hzero : (fun x ↦ ∑ j ∈ M.cellVerts K,
          ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x) =
          fun _ ↦ (0 : ℝ) := by
        ext x; rw [← Finset.sum_mul, ← inner_sum, M.sum_cellShapeGrad_eq_zero, inner_zero_right,
          zero_mul]
      rw [hzero, integral_zero]
    have h2 : ∑ j ∈ M.cellVerts K, ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
        ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
          M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume = 0 := by
      have hint : ∀ j ∈ M.cellVerts K, IntegrableOn (fun x ↦ M.evalOnCell K ε x *
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K j), M.cellJacobianAdj K (M.cellShapeGrad K i)⟫)
          (M.cell K).closedInterior volume := fun j _ ↦
        ((M.evalOnCell K ε).continuous_of_finiteDimensional.mul_const
          _).continuousOn.integrableOn_compact (M.cellClosedInterior_isCompact K)
      rw [← MeasureTheory.integral_finsetSum (M.cellVerts K) hint]
      have hzero : (fun x ↦ ∑ j ∈ M.cellVerts K, M.evalOnCell K ε x *
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
            M.cellJacobianAdj K (M.cellShapeGrad K i)⟫) = fun _ ↦ (0 : ℝ) := by
        ext x; rw [← Finset.mul_sum, ← sum_inner, ← map_sum, M.sum_cellShapeGrad_eq_zero, map_zero,
          inner_zero_left, mul_zero]
      rw [hzero, integral_zero]
    rw [h1, h2, add_zero]
  rw [diagCoeff_eq_cellPairTerm]; simp_rw [offDiagCoeff_eq_cellPairTerm, ← Finset.mul_sum]
  have hsum_zero : (∑ K ∈ M.patchCells i, cellPairTerm M fDeriv ε Q i K i) +
      (∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i, cellPairTerm M fDeriv ε Q i K j) =
      0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun K hK ↦ ?_
    rw [Finset.add_sum_erase (M.cellVerts K) _ ((M.mem_patchCells_iff).mp hK)]
    exact hcell_zero K hK
  linarith [congrArg ((τ / M.lumpedMass i) * ·) hsum_zero]

end RegularizedScheme

end

end Papers.arxiv_2404_09311
