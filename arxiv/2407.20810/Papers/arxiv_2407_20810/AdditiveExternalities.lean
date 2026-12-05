module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_20810.DifferentialGame
public import Papers.arxiv_2407_20810.SymmetricOligopoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Externalities, Eigenvalue Structure, and Necessary Rationalization Conditions

Formalization of the first part of Appendix C of Juan Pablo Rincón-Zapatero,
*"What does a dynamic oligopoly maximize? The continuous time Markov case"*
(`arXiv:2407.20810v1`), under standard Lean axioms:

- Additive externality preferences $L^i(u) = L_{io}(u^i) + \sum_{j \ne i} L_{ir}(u^j)$, diagonal
  costate Jacobian $\Gamma_u$, reduced Hamiltonian $\mathcal{H}^i$, Arrow-Pratt indices $E_i$ and
  $E_{ij}$, $N \times N$ interaction matrix $A = F I_N + \Gamma_u^{-1} H_u$, and team-problem
  diagonal reduction (`\label{AppC}`, lines 800–828, 967).
- $2 \times 2$ duopoly eigenvalue and eigenspace classification (Lemma 4,
  lines 838–889), including the sign-swap correction when $E_1 - E_{12} < 0$ and
  $E_2 - E_{21} < 0$ (`duopolyAdditiveMatrix_mulVec_negative_factors`,
  `lemma_eigen_negative_factors_counterexample`).
- Necessary conditions for rationalizing a 2-player additive-externality MPNE by a single-agent
  optimal control problem (Proposition 1, lines 891–925).
-/

@[expose] public section

namespace Papers.arxiv_2407_20810

open Finset
open scoped Matrix

/-! ### Section 1: Additive Externality Utility, Partials, and $N \times N$ Interaction Matrix -/

/-- Additive externality utility $L^i(u^i, u_{-i}) = L_{io}(u^i) + \sum_{j \ne i} L_{ir}(u^j)$. -/
def additiveExternalityUtility {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) : ℝ :=
  L_io (u i) + ∑ j ∈ univ.erase i, L_ir (u j)

theorem additiveExternalityUtility_def {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    additiveExternalityUtility L_io L_ir i u = L_io (u i) + ∑ j ∈ univ.erase i, L_ir (u j) := rfl

@[simp, grind =]
theorem additiveExternalityUtility_apply {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    additiveExternalityUtility L_io L_ir i u = L_io (u i) + ∑ j ∈ univ.erase i, L_ir (u j) := rfl

/-- `additiveExternalityUtility` is symmetric in competitors' extraction rates $u_{-i}$. -/
theorem isSymmetricInOthers_additiveExternalityUtility {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) :
    IsSymmetricInOthers (additiveExternalityUtility L_io L_ir i) i := by
  rw [isSymmetricInOthers_iff]
  intro u π hπ
  simp only [additiveExternalityUtility_apply, Function.comp_apply, hπ]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ π j) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [mem_erase] at hj ⊢
    exact ⟨fun h ↦ hj.1 (π.injective (h.trans hπ.symm)), mem_univ _⟩
  · intro k hk; rw [mem_erase] at hk
    refine ⟨π.symm k, mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, π.apply_symm_apply k⟩
    exact hk.1 ((π.apply_symm_apply k).symm.trans ((congrArg π h).trans hπ))

/-- Updating player $i$'s own extraction rate in `additiveExternalityUtility`. -/
theorem additiveExternalityUtility_update_self {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) (z : ℝ) :
    additiveExternalityUtility L_io L_ir i (Function.update u i z) =
      L_io z + ∑ j ∈ univ.erase i, L_ir (u j) := by
  simp only [additiveExternalityUtility_apply, Function.update_self]; congr 1
  exact sum_congr rfl fun j hj ↦ congrArg L_ir (Function.update_of_ne (ne_of_mem_erase hj) z u)

/-- Updating a competitor $j \ne i$'s extraction rate in `additiveExternalityUtility`. -/
theorem additiveExternalityUtility_update_ne {N : ℕ} (L_io L_ir : ℝ → ℝ) {i j : Fin N}
    (hji : j ≠ i) (u : Fin N → ℝ) (z : ℝ) :
    additiveExternalityUtility L_io L_ir i (Function.update u j z) =
      L_ir z + (L_io (u i) + ∑ k ∈ (univ.erase i).erase j, L_ir (u k)) := by
  rw [additiveExternalityUtility_apply, Function.update_of_ne hji.symm]
  have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
  rw [← add_sum_erase (univ.erase i) (fun k ↦ L_ir (Function.update u j z k)) hj_mem,
    Function.update_self]
  have hrest : ∑ k ∈ (univ.erase i).erase j, L_ir (Function.update u j z k) =
      ∑ k ∈ (univ.erase i).erase j, L_ir (u k) :=
    sum_congr rfl fun k hk ↦ congrArg L_ir (Function.update_of_ne (ne_of_mem_erase hk) z u)
  rw [hrest]; ring

/-- Own first partial derivative $L^i_{u^i}(u) = L_{io}'(u^i)$. -/
theorem partialU_additiveExternalityUtility_self {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) :
    partialU (additiveExternalityUtility L_io L_ir i) i u = deriv L_io (u i) := by
  rw [partialU_apply, funext (additiveExternalityUtility_update_self L_io L_ir i u),
    deriv_add_const]

/-- Cross first partial derivative $L^i_{u^j}(u) = L_{ir}'(u^j)$ for $j \ne i$. -/
theorem partialU_additiveExternalityUtility_ne {N : ℕ} (L_io L_ir : ℝ → ℝ) {i j : Fin N}
    (hji : j ≠ i) (u : Fin N → ℝ) :
    partialU (additiveExternalityUtility L_io L_ir i) j u = deriv L_ir (u j) := by
  rw [partialU_apply, funext (additiveExternalityUtility_update_ne L_io L_ir hji u),
    deriv_add_const]

/-- Own second partial derivative $L^i_{u^i u^i}(u) = L_{io}''(u^i)$. -/
theorem partialUU_additiveExternalityUtility_self {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) :
    partialUU (additiveExternalityUtility L_io L_ir i) i i u = deriv (deriv L_io) (u i) := by
  rw [partialUU_apply]
  have hfun : (fun z ↦ partialU (additiveExternalityUtility L_io L_ir i) i
      (Function.update u i z)) = deriv L_io := by
    ext z; rw [partialU_additiveExternalityUtility_self, Function.update_self]
  rw [hfun]

/-- Mixed second partial derivative $L^i_{u^i u^j}(u) = 0$ for $j \ne i$. -/
theorem partialUU_additiveExternalityUtility_ne {N : ℕ} (L_io L_ir : ℝ → ℝ) {i j : Fin N}
    (hji : j ≠ i) (u : Fin N → ℝ) :
    partialUU (additiveExternalityUtility L_io L_ir i) i j u = 0 := by
  rw [partialUU_apply]
  have hfun : (fun z ↦ partialU (additiveExternalityUtility L_io L_ir i) i
      (Function.update u j z)) = fun _ ↦ deriv L_io (u i) := by
    ext z; rw [partialU_additiveExternalityUtility_self, Function.update_of_ne hji.symm]
  rw [hfun, deriv_const]

/-- Characterization of `IsIncreasingConcaveInOwn` for `additiveExternalityUtility`. -/
theorem isIncreasingConcaveInOwn_additiveExternalityUtility_iff {N : ℕ} (L_io L_ir : ℝ → ℝ)
    (i : Fin N) (u : Fin N → ℝ) :
    IsIncreasingConcaveInOwn (additiveExternalityUtility L_io L_ir i) i u ↔
      0 < deriv L_io (u i) ∧ deriv (deriv L_io) (u i) < 0 := by
  rw [isIncreasingConcaveInOwn_iff, partialU_additiveExternalityUtility_self,
    partialUU_additiveExternalityUtility_self]

/-- Costate function $\Gamma^i(x, u^i) = L_{io}'(u^i)$ for the additive externality game. -/
theorem scalarCostateGamma_additiveExternality {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N)
    (t x : ℝ) (u : Fin N → ℝ) :
    scalarCostateGamma (fun _ _ ↦ additiveExternalityUtility L_io L_ir i)
      (fun _ _ ↦ oligopolyDynamics) i t x u = deriv L_io (u i) := by
  rw [scalarCostateGamma_def]
  change -partialU (additiveExternalityUtility L_io L_ir i) i u /
    deriv (fun ui ↦ oligopolyDynamics (Function.update u i ui)) (u i) = deriv L_io (u i)
  rw [partialU_additiveExternalityUtility_self, deriv_oligopolyDynamics_update]; ring

/-- Diagonal costate Jacobian $\Gamma_u = \mathrm{diag}(L_{1o}''(u^1), \ldots, L_{No}''(u^N))$. -/
noncomputable def additiveCostateMatrix {N : ℕ} (L_io : Fin N → ℝ → ℝ) (u : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ deriv (deriv (L_io i)) (u i)

theorem additiveCostateMatrix_def {N : ℕ} (L_io : Fin N → ℝ → ℝ) (u : Fin N → ℝ) :
    additiveCostateMatrix L_io u = Matrix.diagonal fun i ↦ deriv (deriv (L_io i)) (u i) := rfl

/-- The $(i, j)$ entry of `additiveCostateMatrix` agrees with $L^i_{u^i u^j}(u)$. -/
theorem additiveCostateMatrix_eq_partialUU {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ) (u : Fin N → ℝ)
    (i j : Fin N) :
    additiveCostateMatrix L_io u i j =
      partialUU (additiveExternalityUtility (L_io i) (L_ir i) i) i j u := by
  unfold additiveCostateMatrix
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, partialUU_additiveExternalityUtility_self]
  · rw [Matrix.diagonal_apply_ne _ hij,
      partialUU_additiveExternalityUtility_ne (L_io i) (L_ir i) (Ne.symm hij)]

/-- Reduced Hamiltonian
$\mathcal{H}^i(x, (u^i \mid u_{-i})) = L_{io}(u^i) + \sum_{j \ne i} L_{ir}(u^j) -
L_{io}'(u^i) \sum_{j=1}^N u^j$. -/
noncomputable def additiveReducedHamiltonian {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) : ℝ :=
  L_io (u i) + (∑ j ∈ univ.erase i, L_ir (u j)) - deriv L_io (u i) * (∑ j : Fin N, u j)

theorem additiveReducedHamiltonian_def {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    additiveReducedHamiltonian L_io L_ir i u =
      L_io (u i) + (∑ j ∈ univ.erase i, L_ir (u j)) - deriv L_io (u i) * (∑ j : Fin N, u j) := rfl

@[simp, grind =]
theorem additiveReducedHamiltonian_apply {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    additiveReducedHamiltonian L_io L_ir i u =
      L_io (u i) + (∑ j ∈ univ.erase i, L_ir (u j)) - deriv L_io (u i) * (∑ j : Fin N, u j) := rfl

/-- Consistency of `additiveReducedHamiltonian` with `scalarReducedHamiltonian`. -/
theorem additiveReducedHamiltonian_eq_scalarReducedHamiltonian {N : ℕ} (L_io L_ir : ℝ → ℝ)
    (i : Fin N) (t x : ℝ) (u : Fin N → ℝ) :
    additiveReducedHamiltonian L_io L_ir i u =
      scalarReducedHamiltonian (fun _ _ ↦ additiveExternalityUtility L_io L_ir i)
        (fun _ _ ↦ oligopolyDynamics) i t x u := by
  rw [scalarReducedHamiltonian_apply, scalarCostateGamma_additiveExternality,
    additiveReducedHamiltonian_apply, additiveExternalityUtility_apply, oligopolyDynamics_apply]
  ring

/-- Player $i$'s unreduced Hamiltonian $H^i(u, p) = L^i(u) - p \sum_{j=1}^N u^j$. -/
def additivePlayerHamiltonian {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N) (p : ℝ)
    (u : Fin N → ℝ) : ℝ :=
  additiveExternalityUtility L_io L_ir i u - p * (∑ j : Fin N, u j)

/-- Own first-order condition $H^i_{u^i}(u, L_{io}'(u^i)) = 0$. -/
theorem deriv_additivePlayerHamiltonian_self {N : ℕ} {L_io : ℝ → ℝ} (L_ir : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) (hL : DifferentiableAt ℝ L_io (u i)) :
    deriv (fun z ↦ additivePlayerHamiltonian L_io L_ir i (deriv L_io (u i))
      (Function.update u i z)) (u i) = 0 := by
  have h1 : HasDerivAt (fun z ↦ additiveExternalityUtility L_io L_ir i (Function.update u i z))
      (deriv L_io (u i)) (u i) := by
    rw [funext (additiveExternalityUtility_update_self L_io L_ir i u)]
    exact hL.hasDerivAt.add_const _
  have h2 : HasDerivAt (fun z ↦ deriv L_io (u i) * ∑ j : Fin N, Function.update u i z j)
      (deriv L_io (u i)) (u i) := by
    have hneg := (hasDerivAt_oligopolyDynamics_update u i (u i)).neg
    have hfun : (-fun z ↦ oligopolyDynamics (Function.update u i z)) =
        fun z ↦ ∑ j : Fin N, Function.update u i z j := by ext z; simp
    rw [hfun, neg_neg] at hneg; simpa using hneg.const_mul (deriv L_io (u i))
  have hsub := h1.sub h2; rw [sub_self] at hsub; exact hsub.deriv

/-- Cross partial $H^i_{u^j}(u, L_{io}'(u^i)) = L_{ir}'(u^j) - L_{io}'(u^i)$ ($j \ne i$). -/
theorem deriv_additivePlayerHamiltonian_ne {N : ℕ} (L_io : ℝ → ℝ) {L_ir : ℝ → ℝ} {i j : Fin N}
    (hji : j ≠ i) (u : Fin N → ℝ) (hL : DifferentiableAt ℝ L_ir (u j)) :
    deriv (fun z ↦ additivePlayerHamiltonian L_io L_ir i (deriv L_io (u i))
      (Function.update u j z)) (u j) = deriv L_ir (u j) - deriv L_io (u i) := by
  have h1 : HasDerivAt (fun z ↦ additiveExternalityUtility L_io L_ir i (Function.update u j z))
      (deriv L_ir (u j)) (u j) := by
    rw [funext (additiveExternalityUtility_update_ne L_io L_ir hji u)]
    exact hL.hasDerivAt.add_const _
  have h2 : HasDerivAt (fun z ↦ deriv L_io (u i) * ∑ k : Fin N, Function.update u j z k)
      (deriv L_io (u i)) (u j) := by
    have hneg := (hasDerivAt_oligopolyDynamics_update u j (u j)).neg
    have hfun : (-fun z ↦ oligopolyDynamics (Function.update u j z)) =
        fun z ↦ ∑ k : Fin N, Function.update u j z k := by ext z; simp
    rw [hfun, neg_neg] at hneg; simpa using hneg.const_mul (deriv L_io (u i))
  exact (h1.sub h2).deriv

/-- Jacobian matrix $H_u = (H^i_{u^j})$ evaluated at $p^i = L_{io}'(u^i)$. -/
noncomputable def additiveHamiltonianPartialsMatrix {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ)
    (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else deriv (L_ir i) (u j) - deriv (L_io i) (u i)

theorem additiveHamiltonianPartialsMatrix_def {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ)
    (u : Fin N → ℝ) :
    additiveHamiltonianPartialsMatrix L_io L_ir u =
      Matrix.of fun i j ↦ if i = j then 0 else deriv (L_ir i) (u j) - deriv (L_io i) (u i) := rfl

/-- Arrow-Pratt own risk-seeking index $E_i(u^i) = -L_{io}'(u^i)/L_{io}''(u^i)$. -/
noncomputable def additiveOwnRiskIndex (L_io : ℝ → ℝ) (ui : ℝ) : ℝ :=
  - deriv L_io ui / deriv (deriv L_io) ui

theorem additiveOwnRiskIndex_def (L_io : ℝ → ℝ) (ui : ℝ) :
    additiveOwnRiskIndex L_io ui = - deriv L_io ui / deriv (deriv L_io) ui := rfl

@[simp, grind =]
theorem additiveOwnRiskIndex_apply (L_io : ℝ → ℝ) (ui : ℝ) :
    additiveOwnRiskIndex L_io ui = - deriv L_io ui / deriv (deriv L_io) ui := rfl

/-- Cross externality index $E_{ij}(u^i, u^j) = -L_{ir}'(u^j)/L_{io}''(u^i)$. -/
noncomputable def additiveCrossExternalityIndex (L_io L_ir : ℝ → ℝ) (ui uj : ℝ) : ℝ :=
  - deriv L_ir uj / deriv (deriv L_io) ui

theorem additiveCrossExternalityIndex_def (L_io L_ir : ℝ → ℝ) (ui uj : ℝ) :
    additiveCrossExternalityIndex L_io L_ir ui uj = - deriv L_ir uj / deriv (deriv L_io) ui := rfl

@[simp, grind =]
theorem additiveCrossExternalityIndex_apply (L_io L_ir : ℝ → ℝ) (ui uj : ℝ) :
    additiveCrossExternalityIndex L_io L_ir ui uj = - deriv L_ir uj / deriv (deriv L_io) ui := rfl

/-- `ownRiskIndex` on `additiveExternalityUtility` equals `additiveOwnRiskIndex`. -/
theorem ownRiskIndex_additiveExternalityUtility {N : ℕ} (L_io L_ir : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) :
    ownRiskIndex (additiveExternalityUtility L_io L_ir i) i u =
      additiveOwnRiskIndex L_io (u i) := by
  rw [ownRiskIndex_eq_arrowPratt_inv _ i u
    (fun j hji ↦ partialUU_additiveExternalityUtility_ne L_io L_ir hji u),
    partialU_additiveExternalityUtility_self, partialUU_additiveExternalityUtility_self,
    additiveOwnRiskIndex_apply]

/-- For $N > 1$, `externalityIndex` on `additiveExternalityUtility` is the average of
`additiveCrossExternalityIndex` over $j \ne i$. -/
theorem externalityIndex_additiveExternalityUtility {N : ℕ} (hN : 1 < N) (L_io L_ir : ℝ → ℝ)
    (i : Fin N) (u : Fin N → ℝ) :
    externalityIndex (additiveExternalityUtility L_io L_ir i) i u =
      (∑ j ∈ univ.erase i, additiveCrossExternalityIndex L_io L_ir (u i) (u j)) /
        ((N : ℝ) - 1) := by
  rw [externalityIndex_of_gt_one hN,
    ← add_sum_erase univ
      (fun j ↦ partialUU (additiveExternalityUtility L_io L_ir i) i j u) (mem_univ i),
    sum_eq_zero (fun j hj ↦
      partialUU_additiveExternalityUtility_ne L_io L_ir (ne_of_mem_erase hj) u),
    add_zero, partialUU_additiveExternalityUtility_self]
  have hsum : ∑ j ∈ univ.erase i, partialU (additiveExternalityUtility L_io L_ir i) j u =
      ∑ j ∈ univ.erase i, deriv L_ir (u j) :=
    sum_congr rfl fun j hj ↦ partialU_additiveExternalityUtility_ne L_io L_ir (ne_of_mem_erase hj) u
  rw [hsum]; simp only [additiveCrossExternalityIndex_apply, ← sum_div]
  rw [← Finset.sum_neg_distrib, div_div, mul_comm ((N : ℝ) - 1)]

/-- The $N \times N$ additive-externality interaction matrix $A$. -/
noncomputable def additiveInteractionMatrix {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ)
    (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then oligopolyDynamics u
    else additiveOwnRiskIndex (L_io i) (u i) -
      additiveCrossExternalityIndex (L_io i) (L_ir i) (u i) (u j)

theorem additiveInteractionMatrix_def {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ) (u : Fin N → ℝ) :
    additiveInteractionMatrix L_io L_ir u =
      Matrix.of fun i j ↦
        if i = j then oligopolyDynamics u
        else additiveOwnRiskIndex (L_io i) (u i) -
          additiveCrossExternalityIndex (L_io i) (L_ir i) (u i) (u j) := rfl

@[simp, grind =]
theorem additiveInteractionMatrix_apply {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ) (u : Fin N → ℝ)
    (i j : Fin N) :
    additiveInteractionMatrix L_io L_ir u i j =
      if i = j then oligopolyDynamics u
      else additiveOwnRiskIndex (L_io i) (u i) -
        additiveCrossExternalityIndex (L_io i) (L_ir i) (u i) (u j) := rfl

/-- $F I_N + \Gamma_u^{-1} H_u$ evaluates identically to `additiveInteractionMatrix`. -/
theorem interactionMatrix_additive_eq {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ) (u : Fin N → ℝ) :
    interactionMatrix (oligopolyDynamics u)
      (Matrix.diagonal fun i ↦ (deriv (deriv (L_io i)) (u i))⁻¹)
      (additiveHamiltonianPartialsMatrix L_io L_ir u) =
      additiveInteractionMatrix L_io L_ir u := by
  ext i j
  simp only [interactionMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.diagonal_mul, additiveHamiltonianPartialsMatrix_def, Matrix.of_apply,
    additiveInteractionMatrix_apply, additiveOwnRiskIndex_apply,
    additiveCrossExternalityIndex_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, mul_zero, zero_add]; ring

/-- Team-problem specialization (line 967): when $E_i(u^i) = E_{ij}(u^i, u^j)$ for all $i \ne j$,
$A = F(u) I_N$ is diagonal with sole eigenvalue $F(u)$. -/
theorem additiveInteractionMatrix_team_eq_diagonal {N : ℕ} (L_io L_ir : Fin N → ℝ → ℝ)
    (u : Fin N → ℝ)
    (hteam : ∀ i j : Fin N, i ≠ j →
      additiveOwnRiskIndex (L_io i) (u i) =
        additiveCrossExternalityIndex (L_io i) (L_ir i) (u i) (u j)) :
    additiveInteractionMatrix L_io L_ir u =
      oligopolyDynamics u • (1 : Matrix (Fin N) (Fin N) ℝ) ∧
      ∀ (ν : ℝ) (v : Fin N → ℝ), v ≠ 0 →
        (additiveInteractionMatrix L_io L_ir u *ᵥ v = ν • v ↔ ν = oligopolyDynamics u) := by
  have hmat : additiveInteractionMatrix L_io L_ir u =
      oligopolyDynamics u • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    simp only [additiveInteractionMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, hteam i j hij, sub_self, mul_zero]
  refine ⟨hmat, fun ν v hv ↦ ?_⟩
  rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  exact (mul_right_cancel₀ hi (congrFun h i)).symm

/-! ### Section 2: Lemma 4 — $2 \times 2$ Duopoly Eigenvalues and Eigenspaces -/

/-- The $2 \times 2$ interaction matrix
$A = \begin{pmatrix} F & E_1 - E_{12} \\ E_2 - E_{21} & F \end{pmatrix}$. -/
def duopolyAdditiveMatrix (F E₁ E₁₂ E₂ E₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![F, E₁ - E₁₂], ![E₂ - E₂₁, F]]

theorem duopolyAdditiveMatrix_def (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ = Matrix.of ![![F, E₁ - E₁₂], ![E₂ - E₂₁, F]] := rfl

@[simp, grind =] theorem duopolyAdditiveMatrix_zero_zero (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ 0 0 = F := rfl
@[simp, grind =] theorem duopolyAdditiveMatrix_zero_one (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ 0 1 = E₁ - E₁₂ := rfl
@[simp, grind =] theorem duopolyAdditiveMatrix_one_zero (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ 1 0 = E₂ - E₂₁ := rfl
@[simp, grind =] theorem duopolyAdditiveMatrix_one_one (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ 1 1 = F := rfl

/-- For $N = 2$, `additiveInteractionMatrix` coincides with `duopolyAdditiveMatrix`. -/
theorem additiveInteractionMatrix_two_eq_duopolyAdditiveMatrix
    (L_io L_ir : Fin 2 → ℝ → ℝ) (u : Fin 2 → ℝ) :
    additiveInteractionMatrix L_io L_ir u =
      duopolyAdditiveMatrix (oligopolyDynamics u)
        (additiveOwnRiskIndex (L_io 0) (u 0))
        (additiveCrossExternalityIndex (L_io 0) (L_ir 0) (u 0) (u 1))
        (additiveOwnRiskIndex (L_io 1) (u 1))
        (additiveCrossExternalityIndex (L_io 1) (L_ir 1) (u 1) (u 0)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Upper eigenvalue $\lambda = F + \sqrt{(E_1 - E_{12})(E_2 - E_{21})}$ of $A$. -/
noncomputable def duopolyEigenvaluePlus (F E₁ E₁₂ E₂ E₂₁ : ℝ) : ℝ :=
  F + Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))

theorem duopolyEigenvaluePlus_def (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ = F + Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) := rfl

@[simp, grind =]
theorem duopolyEigenvaluePlus_apply (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ = F + Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) := rfl

/-- Lower eigenvalue $\mu = F - \sqrt{(E_1 - E_{12})(E_2 - E_{21})}$ of $A$. -/
noncomputable def duopolyEigenvalueMinus (F E₁ E₁₂ E₂ E₂₁ : ℝ) : ℝ :=
  F - Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))

theorem duopolyEigenvalueMinus_def (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ = F - Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) := rfl

@[simp, grind =]
theorem duopolyEigenvalueMinus_apply (F E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ = F - Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) := rfl

/-- Candidate eigenspace generator
$s_\lambda = \left(1, \frac{\sqrt{|E_2 - E_{21}|}}{\sqrt{|E_1 - E_{12}|}}\right)^\top$. -/
noncomputable def duopolyEigenvectorPlus (E₁ E₁₂ E₂ E₂₁ : ℝ) : Fin 2 → ℝ :=
  ![1, Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|]

theorem duopolyEigenvectorPlus_def (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ =
      ![1, Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|] := rfl
@[simp, grind =] theorem duopolyEigenvectorPlus_zero (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ 0 = 1 := rfl
@[simp, grind =] theorem duopolyEigenvectorPlus_one (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ 1 = Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂| := rfl

/-- Candidate eigenspace generator
$s_\mu = \left(1, -\frac{\sqrt{|E_2 - E_{21}|}}{\sqrt{|E_1 - E_{12}|}}\right)^\top$. -/
noncomputable def duopolyEigenvectorMinus (E₁ E₁₂ E₂ E₂₁ : ℝ) : Fin 2 → ℝ :=
  ![1, -(Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|)]

theorem duopolyEigenvectorMinus_def (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ =
      ![1, -(Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|)] := rfl
@[simp, grind =] theorem duopolyEigenvectorMinus_zero (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ 0 = 1 := rfl
@[simp, grind =] theorem duopolyEigenvectorMinus_one (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ 1 = -(Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|) := rfl

/-- Sign-aware eigenvector for $\lambda = F + \sqrt{(E_1 - E_{12})(E_2 - E_{21})}$. -/
noncomputable def duopolySignedEigenvectorPlus (E₁ E₁₂ E₂ E₂₁ : ℝ) : Fin 2 → ℝ :=
  ![1, Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)]

theorem duopolySignedEigenvectorPlus_def (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolySignedEigenvectorPlus E₁ E₁₂ E₂ E₂₁ =
      ![1, Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)] := rfl

/-- Sign-aware eigenvector for $\mu = F - \sqrt{(E_1 - E_{12})(E_2 - E_{21})}$. -/
noncomputable def duopolySignedEigenvectorMinus (E₁ E₁₂ E₂ E₂₁ : ℝ) : Fin 2 → ℝ :=
  ![1, -Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)]

theorem duopolySignedEigenvectorMinus_def (E₁ E₁₂ E₂ E₂₁ : ℝ) :
    duopolySignedEigenvectorMinus E₁ E₁₂ E₂ E₂₁ =
      ![1, -Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)] := rfl

/-- Componentwise formula for matrix-vector multiplication by `duopolyAdditiveMatrix`. -/
theorem duopolyAdditiveMatrix_mulVec (F E₁ E₁₂ E₂ E₂₁ : ℝ) (v : Fin 2 → ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ v =
      ![F * v 0 + (E₁ - E₁₂) * v 1, (E₂ - E₂₁) * v 0 + F * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Characteristic determinant identity
$\det(A - \nu I_2) = (F - \nu)^2 - (E_1 - E_{12})(E_2 - E_{21})$. -/
theorem det_duopolyAdditiveMatrix_sub_smul (F E₁ E₁₂ E₂ E₂₁ ν : ℝ) :
    (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ - ν • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (F - ν) ^ 2 - (E₁ - E₁₂) * (E₂ - E₂₁) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
    Fin.isValue, duopolyAdditiveMatrix_zero_zero, duopolyAdditiveMatrix_zero_one,
    duopolyAdditiveMatrix_one_zero, duopolyAdditiveMatrix_one_one,
    (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mul_zero, sub_zero]
  ring

/-- When $(E_1 - E_{12})(E_2 - E_{21}) \ge 0$, $\det(A - \nu I_2) = 0 \iff \nu = \lambda \lor
\nu = \mu$. -/
theorem det_duopolyAdditiveMatrix_sub_eq_zero_iff {F E₁ E₁₂ E₂ E₂₁ : ℝ} (ν : ℝ)
    (hnonneg : 0 ≤ (E₁ - E₁₂) * (E₂ - E₂₁)) :
    (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ - ν • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      ν = duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ ∨
        ν = duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ := by
  rw [det_duopolyAdditiveMatrix_sub_smul, duopolyEigenvaluePlus_apply,
    duopolyEigenvalueMinus_apply]
  set s := Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))
  rw [← Real.sq_sqrt hnonneg, (by ring : (F - ν) ^ 2 - s ^ 2 = (ν - (F + s)) * (ν - (F - s))),
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- When $(E_1 - E_{12})(E_2 - E_{21}) > 0$, $\mu < F < \lambda$ and $\lambda \ne \mu$. -/
theorem duopolyEigenvalueMinus_lt_duopolyEigenvaluePlus {F E₁ E₁₂ E₂ E₂₁ : ℝ}
    (hpos : 0 < (E₁ - E₁₂) * (E₂ - E₂₁)) :
    duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ < F ∧
      F < duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ ∧
      duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ ≠ duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ := by
  have hs : 0 < Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) := Real.sqrt_pos.mpr hpos
  simp only [duopolyEigenvalueMinus_apply, duopolyEigenvaluePlus_apply]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sign-aware eigenvector equation for $\lambda$ whenever $(E_1 - E_{12})(E_2 - E_{21}) > 0$. -/
theorem duopolyAdditiveMatrix_mulVec_signedEigenvectorPlus {F E₁ E₁₂ E₂ E₂₁ : ℝ}
    (hpos : 0 < (E₁ - E₁₂) * (E₂ - E₂₁)) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ duopolySignedEigenvectorPlus E₁ E₁₂ E₂ E₂₁ =
      duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ • duopolySignedEigenvectorPlus E₁ E₁₂ E₂ E₂₁ := by
  have h1 : E₁ - E₁₂ ≠ 0 := fun h ↦ by simp [h] at hpos
  have hsq : Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) ^ 2 = (E₁ - E₁₂) * (E₂ - E₂₁) :=
    Real.sq_sqrt hpos.le
  rw [duopolyAdditiveMatrix_mulVec]; ext i; fin_cases i
  · simp only [Fin.zero_eta, duopolySignedEigenvectorPlus, duopolyEigenvaluePlus_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ h1]
  · simp only [Fin.mk_one, duopolySignedEigenvectorPlus, duopolyEigenvaluePlus_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    calc (E₂ - E₂₁) + F * (Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂))
        = ((E₁ - E₁₂) * (E₂ - E₂₁) + F * Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) / (E₁ - E₁₂) := by
          field_simp [h1]
      _ = (Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) ^ 2 +
            F * Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) / (E₁ - E₁₂) := by rw [hsq]
      _ = (F + Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) *
            (Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)) := by ring

/-- Sign-aware eigenvector equation for $\mu$ whenever $(E_1 - E_{12})(E_2 - E_{21}) > 0$. -/
theorem duopolyAdditiveMatrix_mulVec_signedEigenvectorMinus {F E₁ E₁₂ E₂ E₂₁ : ℝ}
    (hpos : 0 < (E₁ - E₁₂) * (E₂ - E₂₁)) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ duopolySignedEigenvectorMinus E₁ E₁₂ E₂ E₂₁ =
      duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ • duopolySignedEigenvectorMinus E₁ E₁₂ E₂ E₂₁ := by
  have h1 : E₁ - E₁₂ ≠ 0 := fun h ↦ by simp [h] at hpos
  have hsq : Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) ^ 2 = (E₁ - E₁₂) * (E₂ - E₂₁) :=
    Real.sq_sqrt hpos.le
  rw [duopolyAdditiveMatrix_mulVec]; ext i; fin_cases i
  · simp only [Fin.zero_eta, duopolySignedEigenvectorMinus, duopolyEigenvalueMinus_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [neg_div, mul_neg, mul_div_cancel₀ _ h1]; ring
  · simp only [Fin.mk_one, duopolySignedEigenvectorMinus, duopolyEigenvalueMinus_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    calc (E₂ - E₂₁) + F * (-Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂))
        = ((E₁ - E₁₂) * (E₂ - E₂₁) - F * Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) / (E₁ - E₁₂) := by
          field_simp [h1]; ring
      _ = (Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) ^ 2 -
            F * Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) / (E₁ - E₁₂) := by rw [hsq]
      _ = (F - Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) *
            (-Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)) := by ring

private theorem sqrt_abs_ratio_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt |b| / Real.sqrt |a| = Real.sqrt (a * b) / a := by
  rw [abs_of_pos ha, abs_of_pos hb, Real.sqrt_mul ha.le]
  have hsa : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  rw [← mul_div_mul_left (Real.sqrt b) (Real.sqrt a) hsa, Real.mul_self_sqrt ha.le]

private theorem sqrt_abs_ratio_eq_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    Real.sqrt |b| / Real.sqrt |a| = -Real.sqrt (a * b) / a := by
  have hna : 0 < -a := neg_pos.mpr ha
  rw [abs_of_neg ha, abs_of_neg hb, (by ring : a * b = (-a) * (-b)), Real.sqrt_mul hna.le]
  have hsa : Real.sqrt (-a) ≠ 0 := Real.sqrt_ne_zero'.mpr hna
  rw [← mul_div_mul_left (Real.sqrt (-b)) (Real.sqrt (-a)) hsa, Real.mul_self_sqrt hna.le]; ring

/-- When $E_1 - E_{12} > 0$ and $E_2 - E_{21} > 0$, $A s_\lambda = \lambda s_\lambda$. -/
theorem duopolyAdditiveMatrix_mulVec_eigenvectorPlus_of_pos (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (h1 : 0 < E₁ - E₁₂) (h2 : 0 < E₂ - E₂₁) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ =
      duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ • duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ := by
  have heq : duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ = duopolySignedEigenvectorPlus E₁ E₁₂ E₂ E₂₁ := by
    ext i; fin_cases i <;>
      simp [duopolyEigenvectorPlus, duopolySignedEigenvectorPlus, sqrt_abs_ratio_eq_of_pos h1 h2]
  rw [heq]; exact duopolyAdditiveMatrix_mulVec_signedEigenvectorPlus (mul_pos h1 h2)

/-- When $E_1 - E_{12} > 0$ and $E_2 - E_{21} > 0$, $A s_\mu = \mu s_\mu$. -/
theorem duopolyAdditiveMatrix_mulVec_eigenvectorMinus_of_pos (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (h1 : 0 < E₁ - E₁₂) (h2 : 0 < E₂ - E₂₁) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ =
      duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ • duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ := by
  have heq :
      duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ = duopolySignedEigenvectorMinus E₁ E₁₂ E₂ E₂₁ := by
    ext i; fin_cases i <;>
      simp [duopolyEigenvectorMinus, duopolySignedEigenvectorMinus,
        sqrt_abs_ratio_eq_of_pos h1 h2, neg_div]
  rw [heq]; exact duopolyAdditiveMatrix_mulVec_signedEigenvectorMinus (mul_pos h1 h2)

/-- Eigenspace characterization $A v = \lambda v \iff v = v_0 s_\lambda$ when
$E_1 - E_{12} > 0$ and $E_2 - E_{21} > 0$. -/
theorem duopolyAdditiveMatrix_eigenspacePlus_iff_of_pos (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (h1 : 0 < E₁ - E₁₂) (h2 : 0 < E₂ - E₂₁) (v : Fin 2 → ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ v =
      duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ • v ↔
      v = v 0 • duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by
    rw [hv, Matrix.mulVec_smul, duopolyAdditiveMatrix_mulVec_eigenvectorPlus_of_pos F h1 h2,
      smul_comm]⟩
  have h0 : F * v 0 + (E₁ - E₁₂) * v 1 =
      (F + Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) * v 0 := by
    simpa [duopolyAdditiveMatrix_mulVec, duopolyEigenvaluePlus_apply] using congrFun h 0
  have hv1 : v 1 = v 0 * (Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)) := by
    rw [← mul_div_assoc, eq_div_iff h1.ne']; linarith
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, Pi.smul_apply, duopolyEigenvectorPlus_one, smul_eq_mul,
      sqrt_abs_ratio_eq_of_pos h1 h2, hv1]

/-- Eigenspace characterization $A v = \mu v \iff v = v_0 s_\mu$ when
$E_1 - E_{12} > 0$ and $E_2 - E_{21} > 0$. -/
theorem duopolyAdditiveMatrix_eigenspaceMinus_iff_of_pos (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (h1 : 0 < E₁ - E₁₂) (h2 : 0 < E₂ - E₂₁) (v : Fin 2 → ℝ) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ v =
      duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ • v ↔
      v = v 0 • duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by
    rw [hv, Matrix.mulVec_smul, duopolyAdditiveMatrix_mulVec_eigenvectorMinus_of_pos F h1 h2,
      smul_comm]⟩
  have h0 : F * v 0 + (E₁ - E₁₂) * v 1 =
      (F - Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁))) * v 0 := by
    simpa [duopolyAdditiveMatrix_mulVec, duopolyEigenvalueMinus_apply] using congrFun h 0
  have hv1 : v 1 = v 0 * (-Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) / (E₁ - E₁₂)) := by
    rw [← mul_div_assoc, eq_div_iff h1.ne']; linarith
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, Pi.smul_apply, duopolyEigenvectorMinus_one, smul_eq_mul,
      sqrt_abs_ratio_eq_of_pos h1 h2, hv1, neg_div]

/-- Negative-factors eigenvalue swap: when $E_1 - E_{12} < 0$ and $E_2 - E_{21} < 0$,
$A s_\lambda = \mu s_\lambda$ and $A s_\mu = \lambda s_\mu$. -/
theorem duopolyAdditiveMatrix_mulVec_negative_factors (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (h1 : E₁ - E₁₂ < 0) (h2 : E₂ - E₂₁ < 0) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ =
      duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ • duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ ∧
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ =
      duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ • duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ := by
  have heqPlus :
      duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁ = duopolySignedEigenvectorMinus E₁ E₁₂ E₂ E₂₁ := by
    ext i; fin_cases i <;>
      simp [duopolyEigenvectorPlus, duopolySignedEigenvectorMinus, sqrt_abs_ratio_eq_of_neg h1 h2]
  have heqMinus :
      duopolyEigenvectorMinus E₁ E₁₂ E₂ E₂₁ = duopolySignedEigenvectorPlus E₁ E₁₂ E₂ E₂₁ := by
    ext i; fin_cases i <;>
      simp [duopolyEigenvectorMinus, duopolySignedEigenvectorPlus,
        sqrt_abs_ratio_eq_of_neg h1 h2, neg_div]
  have hpos : 0 < (E₁ - E₁₂) * (E₂ - E₂₁) := mul_pos_of_neg_of_neg h1 h2
  exact ⟨heqPlus ▸ duopolyAdditiveMatrix_mulVec_signedEigenvectorMinus hpos,
    heqMinus ▸ duopolyAdditiveMatrix_mulVec_signedEigenvectorPlus hpos⟩

/-- Counterexample to the negative-factors case of Lemma 4 (`\label{lemma:eigen}`, lines
838–856): with $L_{io}(u^i) = -e^{-u^i}$ and $L_{ir}(u^j) = 2 u^j$ at $u = (0, 0)$,
$(E_1 - E_{12})(E_2 - E_{21}) = 1 > 0$ yet $A s_\lambda = \mu s_\lambda \ne \lambda s_\lambda$. -/
theorem lemma_eigen_negative_factors_counterexample (F : ℝ) :
    let L_io : ℝ → ℝ := fun z ↦ -Real.exp (-z)
    let L_ir : ℝ → ℝ := fun z ↦ 2 * z
    let u : Fin 2 → ℝ := ![0, 0]
    let E₁ := additiveOwnRiskIndex L_io (u 0)
    let E₁₂ := additiveCrossExternalityIndex L_io L_ir (u 0) (u 1)
    let E₂ := additiveOwnRiskIndex L_io (u 1)
    let E₂₁ := additiveCrossExternalityIndex L_io L_ir (u 1) (u 0)
    let A := duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁
    let lam := duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁
    let mu := duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁
    let s_lam := duopolyEigenvectorPlus E₁ E₁₂ E₂ E₂₁
    (∀ i : Fin 2, IsIncreasingConcaveInOwn (additiveExternalityUtility L_io L_ir i) i u) ∧
      0 < E₁ ∧ 0 < E₂ ∧
      (E₁ - E₁₂) * (E₂ - E₂₁) = 1 ∧
      0 < (E₁ - E₁₂) * (E₂ - E₂₁) ∧
      A *ᵥ s_lam = mu • s_lam ∧
      A *ᵥ s_lam ≠ lam • s_lam := by
  dsimp only
  have hd1 : deriv (fun w ↦ -Real.exp (-w)) = fun w ↦ Real.exp (-w) :=
    funext fun z ↦ by simpa using (((hasDerivAt_id z).neg).exp).neg.deriv
  have hd2 : deriv (deriv (fun w ↦ -Real.exp (-w))) = fun w ↦ -Real.exp (-w) := by
    rw [hd1]; exact funext fun z ↦ by simpa using (((hasDerivAt_id z).neg).exp).deriv
  have hdr : deriv (fun w : ℝ ↦ 2 * w) = fun _ ↦ 2 :=
    funext fun z ↦ by simp
  have hE1 : additiveOwnRiskIndex (fun z ↦ -Real.exp (-z)) (![0, 0] 0) = 1 := by
    rw [additiveOwnRiskIndex_apply, hd2, hd1]; simp
  have hE2 : additiveOwnRiskIndex (fun z ↦ -Real.exp (-z)) (![0, 0] 1) = 1 := by
    rw [additiveOwnRiskIndex_apply, hd2, hd1]; simp
  have hE12 : additiveCrossExternalityIndex (fun z ↦ -Real.exp (-z)) (fun z ↦ 2 * z)
      (![0, 0] 0) (![0, 0] 1) = 2 := by rw [additiveCrossExternalityIndex_apply, hdr, hd2]; simp
  have hE21 : additiveCrossExternalityIndex (fun z ↦ -Real.exp (-z)) (fun z ↦ 2 * z)
      (![0, 0] 1) (![0, 0] 0) = 2 := by rw [additiveCrossExternalityIndex_apply, hdr, hd2]; simp
  set E₁ := additiveOwnRiskIndex (fun z ↦ -Real.exp (-z)) (![0, 0] 0)
  set E₁₂ := additiveCrossExternalityIndex (fun z ↦ -Real.exp (-z)) (fun z ↦ 2 * z)
    (![0, 0] 0) (![0, 0] 1)
  set E₂ := additiveOwnRiskIndex (fun z ↦ -Real.exp (-z)) (![0, 0] 1)
  set E₂₁ := additiveCrossExternalityIndex (fun z ↦ -Real.exp (-z)) (fun z ↦ 2 * z)
    (![0, 0] 1) (![0, 0] 0)
  have hneg1 : E₁ - E₁₂ < 0 := by linarith
  have hneg2 : E₂ - E₂₁ < 0 := by linarith
  have hprod : (E₁ - E₁₂) * (E₂ - E₂₁) = 1 := by rw [hE1, hE2, hE12, hE21]; norm_num
  have hprod_pos : 0 < (E₁ - E₁₂) * (E₂ - E₂₁) := by linarith
  refine ⟨fun i ↦ ?_, by linarith, by linarith, hprod, hprod_pos,
    (duopolyAdditiveMatrix_mulVec_negative_factors F hneg1 hneg2).1, ?_⟩
  · rw [isIncreasingConcaveInOwn_additiveExternalityUtility_iff, hd2, hd1]
    exact ⟨Real.exp_pos _, neg_neg_of_pos (Real.exp_pos _)⟩
  · rw [(duopolyAdditiveMatrix_mulVec_negative_factors F hneg1 hneg2).1]
    intro h_eq
    have h0 := congrFun h_eq 0
    simp only [Pi.smul_apply, duopolyEigenvectorPlus_zero, smul_eq_mul, mul_one] at h0
    exact (duopolyEigenvalueMinus_lt_duopolyEigenvaluePlus hprod_pos).2.2 h0.symm

/-- Negative-product determinant positivity: $\det(A - \nu I_2) > 0$. -/
theorem det_duopolyAdditiveMatrix_sub_pos (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (hneg : (E₁ - E₁₂) * (E₂ - E₂₁) < 0) (ν : ℝ) :
    0 < (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ - ν • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  rw [det_duopolyAdditiveMatrix_sub_smul]; linarith [sq_nonneg (F - ν)]

/-- When $(E_1 - E_{12})(E_2 - E_{21}) < 0$, $A$ has no real eigenvalues. -/
theorem no_real_eigenvalue_of_neg_prod (F : ℝ) {E₁ E₁₂ E₂ E₂₁ : ℝ}
    (hneg : (E₁ - E₁₂) * (E₂ - E₂₁) < 0) (ν : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ v ≠ ν • v := by
  intro heig; rw [duopolyAdditiveMatrix_mulVec] at heig
  have h0 : (F - ν) * v 0 + (E₁ - E₁₂) * v 1 = 0 := by
    have := congrFun heig 0
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h1 : (E₂ - E₂₁) * v 0 + (F - ν) * v 1 = 0 := by
    have := congrFun heig 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hdet_pos : 0 < (F - ν) ^ 2 - (E₁ - E₁₂) * (E₂ - E₂₁) := by
    have := det_duopolyAdditiveMatrix_sub_pos F hneg ν
    rwa [det_duopolyAdditiveMatrix_sub_smul] at this
  have hv0 : ((F - ν) ^ 2 - (E₁ - E₁₂) * (E₂ - E₂₁)) * v 0 = 0 := by
    calc ((F - ν) ^ 2 - (E₁ - E₁₂) * (E₂ - E₂₁)) * v 0
        = (F - ν) * ((F - ν) * v 0 + (E₁ - E₁₂) * v 1) -
            (E₁ - E₁₂) * ((E₂ - E₂₁) * v 0 + (F - ν) * v 1) := by ring
      _ = 0 := by rw [h0, h1]; ring
  have hv1 : ((F - ν) ^ 2 - (E₁ - E₁₂) * (E₂ - E₂₁)) * v 1 = 0 := by
    calc ((F - ν) ^ 2 - (E₁ - E₁₂) * (E₂ - E₂₁)) * v 1
        = (F - ν) * ((E₂ - E₂₁) * v 0 + (F - ν) * v 1) -
            (E₂ - E₂₁) * ((F - ν) * v 0 + (E₁ - E₁₂) * v 1) := by ring
      _ = 0 := by rw [h0, h1]; ring
  apply hv; ext i; fin_cases i
  · exact (mul_eq_zero.mp hv0).resolve_left hdet_pos.ne'
  · exact (mul_eq_zero.mp hv1).resolve_left hdet_pos.ne'

/-! ### Section 3: Proposition 1 — Necessary Conditions for Monopolistic Rationalization -/

/-- Fundamental eigenvector identity for a curve tangent $(1, \theta')^\top$. -/
theorem duopolyAdditiveMatrix_eigenvector_prod_eq_sq {F E₁ E₁₂ E₂ E₂₁ θ' ν : ℝ}
    (heig : duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ ![1, θ'] = ν • ![1, θ']) :
    (E₁ - E₁₂) * θ' = ν - F ∧
      E₂ - E₂₁ = (ν - F) * θ' ∧
      (E₁ - E₁₂) * (E₂ - E₂₁) = (ν - F) ^ 2 ∧
      0 ≤ (E₁ - E₁₂) * (E₂ - E₂₁) := by
  rw [duopolyAdditiveMatrix_mulVec] at heig
  have h0 : F * 1 + (E₁ - E₁₂) * θ' = ν * 1 := by simpa using congrFun heig 0
  have h1 : (E₂ - E₂₁) * 1 + F * θ' = ν * θ' := by simpa using congrFun heig 1
  have ha : (E₁ - E₁₂) * θ' = ν - F := by linarith
  have hb : E₂ - E₂₁ = (ν - F) * θ' := by linarith
  have hc : (E₁ - E₁₂) * (E₂ - E₂₁) = (ν - F) ^ 2 := by
    calc (E₁ - E₁₂) * (E₂ - E₂₁) = (ν - F) * ((E₁ - E₁₂) * θ') := by rw [hb]; ring
      _ = (ν - F) ^ 2 := by rw [ha]; ring
  exact ⟨ha, hb, hc, hc.symm ▸ sq_nonneg (ν - F)⟩

/-- Necessary condition `\eqref{Positive}` of Proposition 1. -/
theorem prop_thetaODE_nonneg {F E₁ E₁₂ E₂ E₂₁ θ' u1_t u1_x : ℝ} {u_t u_x : Fin 2 → ℝ}
    (hut : u_t = u1_t • ![1, θ']) (hux : u_x = u1_x • ![1, θ'])
    (hPDE : u_t + duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ u_x = 0) (hu1_x : u1_x ≠ 0) :
    0 ≤ (E₁ - E₁₂) * (E₂ - E₂₁) :=
  (duopolyAdditiveMatrix_eigenvector_prod_eq_sq
    (curve_solution_right_eigenvector (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁)
      ![1, θ'] u_t u_x u1_t u1_x 0 hut hux hPDE rfl hu1_x).1).2.2.2

/-- Strict-inequality ODE characterization `\eqref{ODE+}` or `\eqref{ODE-}` of Proposition 1. -/
theorem prop_thetaODE_deriv_eq {F E₁ E₁₂ E₂ E₂₁ θ' u1_t u1_x : ℝ} {u_t u_x : Fin 2 → ℝ}
    (hut : u_t = u1_t • ![1, θ']) (hux : u_x = u1_x • ![1, θ'])
    (hPDE : u_t + duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ u_x = 0) (hu1_x : u1_x ≠ 0)
    (hpos : 0 < (E₁ - E₁₂) * (E₂ - E₂₁)) :
    θ' = Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂| ∨
      θ' = -(Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|) := by
  have hright := curve_solution_right_eigenvector
    (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁) ![1, θ'] u_t u_x u1_t u1_x 0 hut hux hPDE rfl hu1_x
  obtain ⟨ha, _, hc, _⟩ := duopolyAdditiveMatrix_eigenvector_prod_eq_sq hright.1
  have habs1_pos : 0 < |E₁ - E₁₂| := abs_pos.mpr fun h ↦ by simp [h] at hpos
  have habs_mul : |E₁ - E₁₂| * |E₂ - E₂₁| = (E₁ - E₁₂) * (E₂ - E₂₁) := by
    rw [← abs_mul, abs_of_pos hpos]
  have hθ_sq : θ' ^ 2 = (Real.sqrt |E₂ - E₂₁| / Real.sqrt |E₁ - E₁₂|) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _),
      eq_div_iff habs1_pos.ne']
    calc θ' ^ 2 * |E₁ - E₁₂|
        = ((E₁ - E₁₂) * θ') ^ 2 / |E₁ - E₁₂| := by
          have : ((E₁ - E₁₂) * θ') ^ 2 = θ' ^ 2 * |E₁ - E₁₂| * |E₁ - E₁₂| := by
            rw [(by ring : ((E₁ - E₁₂) * θ') ^ 2 = θ' ^ 2 * (E₁ - E₁₂) ^ 2),
              ← sq_abs (E₁ - E₁₂)]; ring
          rw [this, mul_div_cancel_right₀ _ habs1_pos.ne']
      _ = |E₂ - E₂₁| := by rw [ha, ← hc, ← habs_mul, mul_div_cancel_left₀ _ habs1_pos.ne']
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hθ_sq

/-- Monopoly dynamics characterization `\eqref{f}` of Proposition 1. -/
theorem prop_thetaODE_dynamics_eq {F E₁ E₁₂ E₂ E₂₁ θ' u1_t u1_x f_val : ℝ}
    {u_t u_x γ_i_u : Fin 2 → ℝ}
    (hut : u_t = u1_t • ![1, θ']) (hux : u_x = u1_x • ![1, θ'])
    (hPDE : u_t + duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ u_x = 0) (hu1_x : u1_x ≠ 0)
    (h_left : Matrix.vecMul γ_i_u (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁) = f_val • γ_i_u)
    (h_dot : γ_i_u ⬝ᵥ ![1, θ'] ≠ 0) :
    f_val = duopolyEigenvaluePlus F E₁ E₁₂ E₂ E₂₁ ∨
      f_val = duopolyEigenvalueMinus F E₁ E₁₂ E₂ E₂₁ := by
  have hright := curve_solution_right_eigenvector
    (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁) ![1, θ'] u_t u_x u1_t u1_x 0 hut hux hPDE rfl hu1_x
  have hf_eq : f_val = -u1_t / u1_x :=
    left_right_eigenvector_eigenvalue_eq (duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁)
      γ_i_u ![1, θ'] f_val (-u1_t / u1_x) hright.1 h_left h_dot
  obtain ⟨_, _, hc, hnonneg⟩ := duopolyAdditiveMatrix_eigenvector_prod_eq_sq hright.1
  rw [← hf_eq] at hc
  have hsq : (f_val - F) ^ 2 = Real.sqrt ((E₁ - E₁₂) * (E₂ - E₂₁)) ^ 2 := by
    rw [Real.sq_sqrt hnonneg, ← hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
  · left; rw [duopolyEigenvaluePlus_apply]; linarith
  · right; rw [duopolyEigenvalueMinus_apply]; linarith

/-- Bequest linkage identity `\eqref{S1S2}` of Proposition 1 (`\label{Prop:thetaODE}`, line 910). -/
theorem prop_thetaODE_bequest_link {L1' L2' invL1' invL2' B1_x B2_x θ : ℝ → ℝ} {u1 u2 x : ℝ}
    (hinv1 : invL1' (L1' u1) = u1) (hinv2 : invL2' (L2' u2) = u2)
    (hFC1 : L1' u1 = B1_x x) (hFC2 : L2' u2 = B2_x x) (hθ : u2 = θ u1) :
    (invL2' ∘ B2_x) x = (θ ∘ invL1' ∘ B1_x) x := by
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    ← hFC1, ← hFC2, hinv1, hinv2, hθ]

/-- Impossibility under `\eqref{Negative}` of Proposition 1. -/
theorem prop_thetaODE_impossible_of_neg {F E₁ E₁₂ E₂ E₂₁ : ℝ}
    (hneg : (E₁ - E₁₂) * (E₂ - E₂₁) < 0) (θ' u1_t u1_x : ℝ) (hu1_x : u1_x ≠ 0) :
    u1_t • ![1, θ'] + duopolyAdditiveMatrix F E₁ E₁₂ E₂ E₂₁ *ᵥ (u1_x • ![1, θ']) ≠ 0 := by
  intro hPDE; linarith [prop_thetaODE_nonneg (hut := rfl) (hux := rfl) hPDE hu1_x]

/-- Utility-level Proposition 1 bridge connecting `additiveExternalityUtility`, `ownRiskIndex`,
and `externalityIndex` directly to `prop_thetaODE_nonneg` and `prop_thetaODE_impossible_of_neg`. -/
theorem prop_thetaODE_of_additiveUtility (L₁₀ L₁ᵣ L₂₀ L₂ᵣ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    let E₁ := ownRiskIndex (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u
    let E₁₂ := externalityIndex (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u
    let E₂ := ownRiskIndex (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u
    let E₂₁ := externalityIndex (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u
    let A := additiveInteractionMatrix ![L₁₀, L₂₀] ![L₁ᵣ, L₂ᵣ] u
    A = duopolyAdditiveMatrix (oligopolyDynamics u) E₁ E₁₂ E₂ E₂₁ ∧
      (∀ (θ' u1_t u1_x : ℝ) (u_t u_x : Fin 2 → ℝ),
        u_t = u1_t • ![1, θ'] → u_x = u1_x • ![1, θ'] →
        u_t + A *ᵥ u_x = 0 → u1_x ≠ 0 → 0 ≤ (E₁ - E₁₂) * (E₂ - E₂₁)) ∧
      ((E₁ - E₁₂) * (E₂ - E₂₁) < 0 →
        ∀ (θ' u1_t u1_x : ℝ), u1_x ≠ 0 →
          u1_t • ![1, θ'] + A *ᵥ (u1_x • ![1, θ']) ≠ 0) := by
  dsimp only
  have hE12 : externalityIndex (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u =
      additiveCrossExternalityIndex L₁₀ L₁ᵣ (u 0) (u 1) := by
    rw [externalityIndex_additiveExternalityUtility (by omega : 1 < 2)]
    have h0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [h0, sum_singleton]; norm_num
  have hE21 : externalityIndex (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u =
      additiveCrossExternalityIndex L₂₀ L₂ᵣ (u 1) (u 0) := by
    rw [externalityIndex_additiveExternalityUtility (by omega : 1 < 2)]
    have h1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h1, sum_singleton]; norm_num
  have hA : additiveInteractionMatrix ![L₁₀, L₂₀] ![L₁ᵣ, L₂ᵣ] u =
      duopolyAdditiveMatrix (oligopolyDynamics u)
        (ownRiskIndex (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u)
        (externalityIndex (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u)
        (ownRiskIndex (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u)
        (externalityIndex (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u) := by
    rw [additiveInteractionMatrix_two_eq_duopolyAdditiveMatrix,
      ownRiskIndex_additiveExternalityUtility, ownRiskIndex_additiveExternalityUtility,
      hE12, hE21]; rfl
  refine ⟨hA, fun θ' u1_t u1_x u_t u_x hut hux hPDE hu1_x ↦ ?_,
    fun hneg θ' u1_t u1_x hu1_x ↦ ?_⟩
  · rw [hA] at hPDE; exact prop_thetaODE_nonneg hut hux hPDE hu1_x
  · rw [hA]; exact prop_thetaODE_impossible_of_neg hneg θ' u1_t u1_x hu1_x

end Papers.arxiv_2407_20810
