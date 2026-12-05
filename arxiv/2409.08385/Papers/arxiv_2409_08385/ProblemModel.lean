module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2409_08385.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recourse Convexity, Penalty Concavity, and Component Parameterizations (`arXiv:2409.08385`)

Foundational recourse convexity/concavity theorems and discrete product-probability identities for
Samuel Affar and Hugh Medal, *A Successive Refinement Algorithm for Tri-Level Stochastic
Defender-Attacker Problems with Decision-Dependent Probability Distributions*
(`arXiv:2409.08385v1`):

- **Convexity of parametric LP recourse (`convexOn_lpRecourse`)**: joint convexity of
  `{(ξ, y) | ξ ∈ S ∧ lpPrimalFeasible D ξ y}` and convexity of `lpRecourse D` via infimal
  projection (`Optimization.convexOn_infimalValue`).
- **Lagrangian vs. binary-availability penalty recourse**: concavity and lower-bounding of the
  Lagrangian relaxation `lpPenaltyRecourse`, contrasted with the Cormican–Morton–Wood binary
  penalty recourse `lpBinaryPenaltyRecourse`, which is concave on convex domains
  (`concaveOn_lpBinaryPenaltyRecourse`) and agrees with `lpRecourse` on `{0, 1}^ι₂` whenever dual
  multipliers are bounded by `M` (`lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary`), plus a
  counterexample (`exists_literal_penalty_recourse_discrepancy`) showing that the literal objective
  `q ⬝ᵥ y + ∑ j, M j * ξ j * y j` printed in Section 5.1 fails to match `lpRecourse` at `ξ = 1`.
- **Independent discrete components and binary McCormick linearization**: rectangular product
  probability factorization `sum_pi_prod_eq_prod_sum`, `IsProductDist` finite-distribution
  preservation `isFiniteProbDist_of_isProductDist`, single-level evaluation
  `binaryLevelProb_single`, and exact McCormick envelope equivalence on `{0, 1}`
  (`mccormick_exact_on_binary`).

## Main declarations

- `Papers.arxiv_2409_08385.convex_lpJointFeasible`,
  `Papers.arxiv_2409_08385.convexOn_lpRecourse`,
  `Papers.arxiv_2409_08385.concaveOn_const_dotProduct`.
- `Papers.arxiv_2409_08385.lpPenaltyRecourse_le_lpRecourse`,
  `Papers.arxiv_2409_08385.concaveOn_lpPenaltyRecourse`,
  `Papers.arxiv_2409_08385.concaveOn_lpBinaryPenaltyRecourse`,
  `Papers.arxiv_2409_08385.lpBinaryPenaltyRecourse_le_lpRecourse_of_binary`,
  `Papers.arxiv_2409_08385.lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary`,
  `Papers.arxiv_2409_08385.exists_literal_penalty_recourse_discrepancy`.
- `Papers.arxiv_2409_08385.sum_pi_prod_eq_prod_sum`,
  `Papers.arxiv_2409_08385.isFiniteProbDist_of_isProductDist`,
  `Papers.arxiv_2409_08385.binaryLevelProb_single`,
  `Papers.arxiv_2409_08385.mccormick_exact_on_binary`.

## Source correspondence

- `main.tex` (`arXiv:2409.08385v1`):
  - Section 3 (`\label{sec:problem}`, `(2)` `\eqref{mod:recourse}`) & Section 4 (`main.tex:259`):
    `convex_lpJointFeasible`, `convexOn_lpRecourse`, `concaveOn_const_dotProduct`.
  - Section 5.1 (`\label{sec:compute-ub}`, `(17)` `\eqref{mod:recourse-penalty}`, `(18)`):
    `lpPenaltyRecourse_le_lpRecourse`, `concaveOn_lpPenaltyRecourse`,
    `concaveOn_lpBinaryPenaltyRecourse`, `lpBinaryPenaltyRecourse_le_lpRecourse_of_binary`,
    `lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary`,
    `exists_literal_penalty_recourse_discrepancy`.
  - Section 6 & 6.1.1:
    `sum_pi_prod_eq_prod_sum`, `isFiniteProbDist_of_isProductDist`, `binaryLevelProb_single`,
    `mccormick_exact_on_binary`.

## Formalization Notes

See `README.md#formalization-notes` for Section 5.1 equation `(17)` (`q^T y + y M ξ` vs.
Cormican–Morton–Wood's `q^T y + ∑_j M_j (1 - ξ_j) y_j`), verified by
`exists_literal_penalty_recourse_discrepancy` and repaired by `lpBinaryPenaltyRecourse`.
-/

@[expose] public section

namespace Papers.arxiv_2409_08385

open scoped BigOperators Matrix
open Optimization

/-! ### 1. Convexity of parametric LP recourse and penalty concavity -/

section LPRecourseTheorems

/-- When `D.rhsUB` is coordinatewise concave in `ξ` on a convex set `S`, the joint feasible set
`{(ξ, y) | ξ ∈ S ∧ lpPrimalFeasible D ξ y}` is convex. -/
theorem convex_lpJointFeasible {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) {S : Set (ι₃ → ℝ)} (hS : Convex ℝ S)
    (hrhs : ∀ j, ConcaveOn ℝ S fun ξ ↦ D.rhsUB ξ j) :
    Convex ℝ {p : (ι₃ → ℝ) × (ι₂ → ℝ) | p.1 ∈ S ∧ lpPrimalFeasible D p.1 p.2} := by
  rintro ⟨ξ₁, y₁⟩ ⟨hξ₁, hy₁_dom, hy₁_eq, hy₁_ub⟩ ⟨ξ₂, y₂⟩ ⟨hξ₂, hy₂_dom, hy₂_eq, hy₂_ub⟩
    a b ha hb hab
  refine ⟨hS hξ₁ hξ₂ ha hb hab, D.convex_domain hy₁_dom hy₂_dom ha hb hab, ?_, ?_⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Matrix.mulVec_add, Matrix.mulVec_smul, hy₁_eq, hy₂_eq]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * D.rhs i + b * D.rhs i = (a + b) * D.rhs i := by ring
      _ = D.rhs i := by rw [hab, one_mul]
  · intro j
    have hconc := (hrhs j).2 hξ₁ hξ₂ ha hb hab
    have hmul : a * y₁ j + b * y₂ j ≤ a * D.rhsUB ξ₁ j + b * D.rhsUB ξ₂ j :=
      add_le_add (mul_le_mul_of_nonneg_left (hy₁_ub j) ha)
        (mul_le_mul_of_nonneg_left (hy₂_ub j) hb)
    simpa [smul_eq_mul] using hmul.trans hconc

/-- **Convexity of parametric LP recourse**: whenever `D.rhsUB` is coordinatewise concave on a
convex set `S` and every `ξ ∈ S` yields a primal-feasible bounded-below LP, `lpRecourse D` is
convex on `S`. -/
theorem convexOn_lpRecourse {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) {S : Set (ι₃ → ℝ)} (hS : Convex ℝ S)
    (hrhs : ∀ j, ConcaveOn ℝ S fun ξ ↦ D.rhsUB ξ j)
    (hFeas : ∀ ξ ∈ S, ∃ y, lpPrimalFeasible D ξ y)
    (hBdd : ∀ ξ ∈ S, BddBelow ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y})) :
    ConvexOn ℝ S (lpRecourse D) := by
  let C : Set ((ι₃ → ℝ) × (ι₂ → ℝ)) :=
    {p | p.1 ∈ S ∧ lpPrimalFeasible D p.1 p.2}
  let f : (ι₃ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦ D.cost ⬝ᵥ p.2
  have hC : Convex ℝ C := convex_lpJointFeasible D hS hrhs
  have hf : ConvexOn ℝ C f := by
    refine ⟨hC, ?_⟩
    rintro ⟨ξ₁, y₁⟩ _ ⟨ξ₂, y₂⟩ _ a b _ _ _
    simp only [f, Prod.smul_mk, Prod.mk_add_mk, dotProduct_add, dotProduct_smul, smul_eq_mul,
      le_refl]
  have hProj : Prod.fst '' C = S := by
    ext ξ
    constructor
    · rintro ⟨⟨ξ', y⟩, ⟨hξ', _⟩, rfl⟩
      exact hξ'
    · intro hξ
      obtain ⟨y, hy⟩ := hFeas ξ hξ
      exact ⟨(ξ, y), ⟨hξ, hy⟩, rfl⟩
  have hInfBdd : ∀ ξ ∈ Prod.fst '' C, BddBelow ((fun y ↦ f (ξ, y)) '' {y | (ξ, y) ∈ C}) := by
    intro ξ hξ
    rw [hProj] at hξ
    have heq : ((fun y ↦ f (ξ, y)) '' {y | (ξ, y) ∈ C}) =
        ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y}) := by
      ext r
      simp [C, f, hξ]
    rw [heq]
    exact hBdd ξ hξ
  have hconv := PaperLib.Optimization.convexOn_infimalValue hC hf hInfBdd
  rw [hProj] at hconv
  refine ⟨hS, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  have hstep := hconv.2 hξ₁ hξ₂ ha hb hab
  have hEqVal : ∀ ξ ∈ S, PaperLib.Optimization.infimalValue C f ξ = lpRecourse D ξ :=
    fun ξ hξ ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨y₀, hy₀⟩ := hFeas ξ hξ
      refine le_csInf ⟨D.cost ⬝ᵥ y₀, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact PaperLib.Optimization.infimalValue_le (hInfBdd ξ (hProj.symm ▸ hξ)) ⟨hξ, hy⟩
    · obtain ⟨y₀, hy₀⟩ := hFeas ξ hξ
      refine PaperLib.Optimization.le_infimalValue ⟨y₀, hξ, hy₀⟩ fun y ⟨_, hy⟩ ↦ ?_
      exact csInf_le (hBdd ξ hξ) ⟨y, hy, rfl⟩
  rw [hEqVal ξ₁ hξ₁, hEqVal ξ₂ hξ₂, hEqVal (a • ξ₁ + b • ξ₂) (hS hξ₁ hξ₂ ha hb hab)] at hstep
  exact hstep

/-- Every linear right-hand-side map `ξ ↦ d ⬝ᵥ ξ` is concave on any convex set `S`. -/
theorem concaveOn_const_dotProduct {ι₂ ι₃ : Type*} [Fintype ι₃]
    {S : Set (ι₃ → ℝ)} (hS : Convex ℝ S) (d : ι₃ → ℝ) :
    ∀ _ : ι₂, ConcaveOn ℝ S fun ξ ↦ d ⬝ᵥ ξ := fun _ ↦
  ⟨hS, fun ξ₁ _ ξ₂ _ a b _ _ _ ↦ by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, le_refl]⟩

/-- Weak Lagrangian lower bound: whenever `M ≥ 0` coordinatewise and the Lagrangian LP is bounded
below, `lpPenaltyRecourse D M ξ ≤ lpRecourse D ξ`. -/
theorem lpPenaltyRecourse_le_lpRecourse {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) {M : ι₂ → ℝ} (hM : ∀ j, 0 ≤ M j) {ξ : ι₃ → ℝ}
    (hFeas : ∃ y, lpPrimalFeasible D ξ y)
    (hBddPen : BddBelow ((fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ)) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs})) :
    lpPenaltyRecourse D M ξ ≤ lpRecourse D ξ := by
  have hNe : ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y}).Nonempty := by
    obtain ⟨y, hy⟩ := hFeas
    exact ⟨D.cost ⬝ᵥ y, y, hy, rfl⟩
  refine le_csInf hNe ?_
  rintro _ ⟨y, ⟨hy_dom, hy_eq, hy_ub⟩, rfl⟩
  have hpen_le : lpPenaltyRecourse D M ξ ≤ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ) :=
    csInf_le hBddPen ⟨y, ⟨hy_dom, hy_eq⟩, rfl⟩
  have hnonpos : M ⬝ᵥ (y - D.rhsUB ξ) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hM j) (sub_nonpos.mpr (hy_ub j))
  linarith

/-- When `D.rhsUB` is coordinatewise convex on convex `S` and `M ≥ 0`, `lpPenaltyRecourse D M` is
concave on `S`. -/
theorem concaveOn_lpPenaltyRecourse {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) {M : ι₂ → ℝ} (hM : ∀ j, 0 ≤ M j) {S : Set (ι₃ → ℝ)} (hS : Convex ℝ S)
    (hrhs : ∀ j, ConvexOn ℝ S fun ξ ↦ D.rhsUB ξ j)
    (hFixNe : {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}.Nonempty)
    (hBddPen : ∀ ξ ∈ S, BddBelow ((fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ)) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs})) :
    ConcaveOn ℝ S (lpPenaltyRecourse D M) := by
  refine ⟨hS, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  let F0 : Set (ι₂ → ℝ) := {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}
  have hNe : ((fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB (a • ξ₁ + b • ξ₂))) '' F0).Nonempty :=
    hFixNe.image _
  refine le_csInf hNe ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : lpPenaltyRecourse D M ξ₁ ≤ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ₁) :=
    csInf_le (hBddPen ξ₁ hξ₁) ⟨y, hy, rfl⟩
  have h2 : lpPenaltyRecourse D M ξ₂ ≤ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ₂) :=
    csInf_le (hBddPen ξ₂ hξ₂) ⟨y, hy, rfl⟩
  have hcomb : a * lpPenaltyRecourse D M ξ₁ + b * lpPenaltyRecourse D M ξ₂ ≤
      a * (D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ₁)) +
        b * (D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ₂)) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hdot : M ⬝ᵥ D.rhsUB (a • ξ₁ + b • ξ₂) ≤
      a * (M ⬝ᵥ D.rhsUB ξ₁) + b * (M ⬝ᵥ D.rhsUB ξ₂) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := (hrhs j).2 hξ₁ hξ₂ ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hj (hM j)
    simpa [smul_eq_mul, mul_add, mul_left_comm, mul_comm] using hmul
  have hlin : a * (D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ₁)) +
      b * (D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ₂)) =
      D.cost ⬝ᵥ y + M ⬝ᵥ y - (a * (M ⬝ᵥ D.rhsUB ξ₁) + b * (M ⬝ᵥ D.rhsUB ξ₂)) := by
    simp only [dotProduct_sub]
    have hcost : a * (D.cost ⬝ᵥ y) + b * (D.cost ⬝ᵥ y) = D.cost ⬝ᵥ y := by
      calc
        a * (D.cost ⬝ᵥ y) + b * (D.cost ⬝ᵥ y) = (a + b) * (D.cost ⬝ᵥ y) := by ring
        _ = D.cost ⬝ᵥ y := by rw [hab, one_mul]
    have hMy : a * (M ⬝ᵥ y) + b * (M ⬝ᵥ y) = M ⬝ᵥ y := by
      calc
        a * (M ⬝ᵥ y) + b * (M ⬝ᵥ y) = (a + b) * (M ⬝ᵥ y) := by ring
        _ = M ⬝ᵥ y := by rw [hab, one_mul]
    linarith
  have hrhs_eq : (fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB (a • ξ₁ + b • ξ₂))) y =
      D.cost ⬝ᵥ y + M ⬝ᵥ y - M ⬝ᵥ D.rhsUB (a • ξ₁ + b • ξ₂) := by
    simp only [dotProduct_sub]
    ring
  rw [hrhs_eq]
  simpa [smul_eq_mul] using hcomb.trans (by linarith)

/-- **Concavity of `lpBinaryPenaltyRecourse`**: as a pointwise infimum of functions affine in `ξ`,
`lpBinaryPenaltyRecourse D M` is concave on any convex set `S` where the fixed-constraint set is
nonempty and the penalized objective is bounded below. -/
theorem concaveOn_lpBinaryPenaltyRecourse {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₂) (M : ι₂ → ℝ) {S : Set (ι₂ → ℝ)} (hS : Convex ℝ S)
    (hFixNe : {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}.Nonempty)
    (hBdd : ∀ ξ ∈ S, BddBelow ((fun y ↦ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs})) :
    ConcaveOn ℝ S (lpBinaryPenaltyRecourse D M) := by
  refine ⟨hS, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  let F0 : Set (ι₂ → ℝ) := {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}
  refine le_csInf (hFixNe.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : lpBinaryPenaltyRecourse D M ξ₁ ≤ D.cost ⬝ᵥ y + ∑ j, M j * (1 - ξ₁ j) * y j :=
    csInf_le (hBdd ξ₁ hξ₁) ⟨y, hy, rfl⟩
  have h2 : lpBinaryPenaltyRecourse D M ξ₂ ≤ D.cost ⬝ᵥ y + ∑ j, M j * (1 - ξ₂ j) * y j :=
    csInf_le (hBdd ξ₂ hξ₂) ⟨y, hy, rfl⟩
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have haff : D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - (a • ξ₁ + b • ξ₂) j) * y j =
      a * (D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ₁ j) * y j) +
        b * (D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ₂ j) * y j) := by
    have hsum : (∑ j : ι₂, M j * (1 - (a • ξ₁ + b • ξ₂) j) * y j) =
        a * (∑ j : ι₂, M j * (1 - ξ₁ j) * y j) +
          b * (∑ j : ι₂, M j * (1 - ξ₂ j) * y j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        M j * (1 - (a * ξ₁ j + b * ξ₂ j)) * y j
          = M j * ((a + b) - (a * ξ₁ j + b * ξ₂ j)) * y j := by rw [hab]
        _ = a * (M j * (1 - ξ₁ j) * y j) + b * (M j * (1 - ξ₂ j) * y j) := by ring
    have hcost : D.cost ⬝ᵥ y = a * (D.cost ⬝ᵥ y) + b * (D.cost ⬝ᵥ y) := by
      calc
        D.cost ⬝ᵥ y = (a + b) * (D.cost ⬝ᵥ y) := by rw [hab, one_mul]
        _ = a * (D.cost ⬝ᵥ y) + b * (D.cost ⬝ᵥ y) := by ring
    rw [hsum]
    nth_rw 1 [hcost]
    ring
  change a • lpBinaryPenaltyRecourse D M ξ₁ + b • lpBinaryPenaltyRecourse D M ξ₂ ≤
    D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - (a • ξ₁ + b • ξ₂) j) * y j
  rw [haff]
  simpa [smul_eq_mul] using hcomb

/-- On any binary realization `ξ ∈ {0, 1}^ι₂`, when `D.domain ⊆ Set.Ici 0` and `D.rhsUB ξ j = 0`
whenever `ξ j = 0`, every primal-feasible `y` has zero penalty, so
`lpBinaryPenaltyRecourse D M ξ ≤ lpRecourse D ξ`. -/
theorem lpBinaryPenaltyRecourse_le_lpRecourse_of_binary {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₂) (M : ι₂ → ℝ) (hNonneg : D.domain ⊆ Set.Ici 0)
    {ξ : ι₂ → ℝ} (hbin : ∀ j, ξ j = 0 ∨ ξ j = 1)
    (hrhs0 : ∀ j, ξ j = 0 → D.rhsUB ξ j = 0)
    (hFeas : ∃ y, lpPrimalFeasible D ξ y)
    (hBddPen : BddBelow ((fun y ↦ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs})) :
    lpBinaryPenaltyRecourse D M ξ ≤ lpRecourse D ξ := by
  obtain ⟨y₀, hy₀⟩ := hFeas
  refine le_csInf ⟨D.cost ⬝ᵥ y₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, ⟨hy_dom, hy_eq, hy_ub⟩, rfl⟩
  have hpen0 : ∑ j : ι₂, M j * (1 - ξ j) * y j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hbin j with h0 | h1
    · have hy0 : y j = 0 := le_antisymm ((hy_ub j).trans_eq (hrhs0 j h0)) (hNonneg hy_dom j)
      rw [hy0, mul_zero]
    · rw [h1, sub_self, mul_zero, zero_mul]
  have hle : lpBinaryPenaltyRecourse D M ξ ≤
      D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j :=
    csInf_le hBddPen ⟨y, ⟨hy_dom, hy_eq⟩, rfl⟩
  change lpBinaryPenaltyRecourse D M ξ ≤ D.cost ⬝ᵥ y
  linarith

/-- **Exact Cormican–Morton–Wood concave equivalence for binary-availability LP recourse**:
if `D.domain ⊆ {y | ∀ j, 0 ≤ y j ∧ y j ≤ cap j}`, `D.rhsUB ξ j = cap j * ξ j`, `ξ ∈ {0, 1}^ι₂`,
and `lpRecourse D ξ` admits an optimal dual solution `(α, β)` with `0 ≤ β ≤ M`, then
`lpBinaryPenaltyRecourse D M ξ = lpRecourse D ξ`. -/
theorem lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₂) {cap M : ι₂ → ℝ}
    (hDom : ∀ y ∈ D.domain, ∀ j, 0 ≤ y j ∧ y j ≤ cap j)
    (hrhs : ∀ ξ j, D.rhsUB ξ j = cap j * ξ j)
    {ξ : ι₂ → ℝ} (hbin : ∀ j, ξ j = 0 ∨ ξ j = 1)
    (hFeas : ∃ y, lpPrimalFeasible D ξ y)
    (hDualOpt : ∃ (α : ι₁ → ℝ) (β : ι₂ → ℝ),
      (∀ j, 0 ≤ β j ∧ β j ≤ M j) ∧
      (∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j) ∧
      α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ = lpRecourse D ξ) :
    lpBinaryPenaltyRecourse D M ξ = lpRecourse D ξ := by
  obtain ⟨α, β, hβM, hDual, hOpt⟩ := hDualOpt
  have hLow : ∀ y ∈ {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs},
      lpRecourse D ξ ≤ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j := by
    rintro y ⟨hy_dom, hy_eq⟩
    have h1 : α ⬝ᵥ D.rhs = (D.matᵀ *ᵥ α) ⬝ᵥ y := by
      rw [← hy_eq, dotProduct_comm α (D.mat *ᵥ y), dotProduct_comm (D.matᵀ *ᵥ α) y,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : (D.matᵀ *ᵥ α - β) ⬝ᵥ y ≤ D.cost ⬝ᵥ y :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hDual j) (hDom y hy_dom j).1
    rw [sub_dotProduct] at h2
    have h3 : β ⬝ᵥ y - β ⬝ᵥ D.rhsUB ξ ≤ ∑ j : ι₂, M j * (1 - ξ j) * y j := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hrhs]
      rcases hbin j with h0 | h1
      · rw [h0, mul_zero, mul_zero, sub_zero, sub_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (hβM j).2 (hDom y hy_dom j).1
      · rw [h1, mul_one, sub_self, mul_zero, zero_mul]
        have hnp : β j * (y j - cap j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hβM j).1 (sub_nonpos.mpr (hDom y hy_dom j).2)
        linarith
    linarith
  have hBddPen : BddBelow ((fun y ↦ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) :=
    ⟨lpRecourse D ξ, by rintro _ ⟨y, hy, rfl⟩; exact hLow y hy⟩
  have hNonneg : D.domain ⊆ Set.Ici 0 := fun y hy j ↦ (hDom y hy j).1
  have hrhs0 : ∀ j, ξ j = 0 → D.rhsUB ξ j = 0 := fun j hj ↦ by rw [hrhs, hj, mul_zero]
  refine le_antisymm
    (lpBinaryPenaltyRecourse_le_lpRecourse_of_binary D M hNonneg hbin hrhs0 hFeas hBddPen) ?_
  obtain ⟨y₀, hy₀⟩ := hFeas
  exact le_csInf ⟨_, y₀, ⟨hy₀.1, hy₀.2.1⟩, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hLow y hy)

/-- Counterexample to the literal penalty expression `q ⬝ᵥ y + ∑ j, M j * ξ j * y j`:
on the 1-variable minimization LP `min { -y₀ : y₀ ∈ [0, 1], y₀ ≤ ξ₀ }`, at `ξ₀ = 1` the true
recourse is `-1`, whereas for `M₀ = 1` the literal expression `min_{y₀ ∈ [0, 1]} (-y₀ + ξ₀ y₀)`
evaluates to `0 ≠ -1` (whereas `lpBinaryPenaltyRecourse` with `(1 - ξ₀)` evaluates to `-1`). -/
theorem exists_literal_penalty_recourse_discrepancy :
    ∃ (D : RecourseLP Empty Unit Unit) (M ξ : Unit → ℝ),
      (∀ j, 0 < M j) ∧
      (∀ j, ξ j = 0 ∨ ξ j = 1) ∧
      lpRecourse D ξ = -1 ∧
      lpBinaryPenaltyRecourse D M ξ = -1 ∧
      sInf ((fun y : Unit → ℝ ↦ D.cost ⬝ᵥ y + ∑ j : Unit, M j * ξ j * y j) ''
        {y : Unit → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) = 0 := by
  let D : RecourseLP Empty Unit Unit :=
    { cost := fun _ ↦ -1
      mat := Matrix.of fun i _ ↦ Empty.elim i
      rhs := fun i ↦ Empty.elim i
      rhsUB := fun ξ j ↦ ξ j
      domain := {y | 0 ≤ y () ∧ y () ≤ 1}
      convex_domain := by
        rintro y₁ ⟨h₁0, h₁1⟩ y₂ ⟨h₂0, h₂1⟩ a b ha hb hab
        change 0 ≤ (a • y₁ + b • y₂) () ∧ (a • y₁ + b • y₂) () ≤ 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by positivity, by nlinarith⟩ }
  let M : Unit → ℝ := fun _ ↦ 1
  let ξ : Unit → ℝ := fun _ ↦ 1
  have hEqMat : ∀ y : Unit → ℝ, D.mat *ᵥ y = D.rhs := fun _ ↦ funext fun i ↦ Empty.elim i
  have hRec : lpRecourse D ξ = -1 := by
    rw [lpRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨fun _ ↦ 1, ⟨⟨zero_le_one, le_rfl⟩, hEqMat _, fun _ ↦ le_rfl⟩, ?_⟩
      · rintro _ ⟨y, ⟨⟨_, hy1⟩, _, _⟩, rfl⟩
        simp only [D, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
        linarith
      · simp [D, dotProduct]
    · refine le_csInf ⟨-1, fun _ ↦ 1, ⟨⟨zero_le_one, le_rfl⟩, hEqMat _, fun _ ↦ le_rfl⟩,
        by simp [D, dotProduct]⟩ ?_
      rintro _ ⟨y, ⟨⟨_, hy1⟩, _, _⟩, rfl⟩
      simp only [D, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
      linarith
  have hBinPen : lpBinaryPenaltyRecourse D M ξ = -1 := by
    rw [lpBinaryPenaltyRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨fun _ ↦ 1, ⟨⟨zero_le_one, le_rfl⟩, hEqMat _⟩, ?_⟩
      · rintro _ ⟨y, ⟨⟨_, hy1⟩, _⟩, rfl⟩
        simp only [D, M, ξ, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
        linarith
      · simp [D, M, ξ, dotProduct]
    · refine le_csInf ⟨-1, fun _ ↦ 1, ⟨⟨zero_le_one, le_rfl⟩, hEqMat _⟩,
        by simp [D, M, ξ, dotProduct]⟩ ?_
      rintro _ ⟨y, ⟨⟨_, hy1⟩, _⟩, rfl⟩
      simp only [D, M, ξ, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
      linarith
  have hLit : sInf ((fun y : Unit → ℝ ↦ D.cost ⬝ᵥ y + ∑ j : Unit, M j * ξ j * y j) ''
      {y : Unit → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) = 0 := by
    have hzero : (fun y : Unit → ℝ ↦ D.cost ⬝ᵥ y + ∑ j : Unit, M j * ξ j * y j) = fun _ ↦ 0 := by
      ext y
      simp [D, M, ξ, dotProduct]
    rw [hzero]
    have hNe : ({y : Unit → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}).Nonempty :=
      ⟨fun _ ↦ 0, ⟨le_rfl, zero_le_one⟩, hEqMat _⟩
    have himg : ((fun _ : Unit → ℝ ↦ (0 : ℝ)) ''
        {y : Unit → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hr ↦ ⟨hNe.some, hNe.some_mem, hr.symm⟩⟩
    rw [himg, csInf_singleton]
  exact ⟨D, M, ξ, fun _ ↦ zero_lt_one, fun _ ↦ .inr rfl, hRec, hBinPen, hLit⟩

end LPRecourseTheorems

/-! ### 2. Independent discrete components and binary McCormick linearization -/

section ComponentParameterizationTheorems

/-- Distributivity of a product of component weights over a rectangular product cell
`Fintype.piFinset S`. -/
theorem sum_pi_prod_eq_prod_sum {K : Type*} [Fintype K] [DecidableEq K] {σ : K → Type*}
    (g : (k : K) → σ k → ℝ) (S : (k : K) → Finset (σ k)) :
    ∑ ξ ∈ Fintype.piFinset S, (∏ k : K, g k (ξ k)) = ∏ k : K, ∑ a ∈ S k, g k a :=
  (Finset.prod_univ_sum S g).symm

/-- If each component distribution `f k x v` is a finite probability distribution on `S k`, then a
product distribution `p` satisfying `IsProductDist f p` is a finite probability distribution on
`Fintype.piFinset S`. -/
theorem isFiniteProbDist_of_isProductDist {K Def Att : Type*} [Fintype K] [DecidableEq K]
    {σ : K → Type*}
    {f : (k : K) → Def → Att → σ k → ℝ} {p : Def → Att → ((k : K) → σ k) → ℝ}
    (hprod : IsProductDist f p) (S : (k : K) → Finset (σ k)) (x : Def) (v : Att)
    (hf : ∀ k : K, IsFiniteProbDist (S k) (f k x v)) :
    IsFiniteProbDist (Fintype.piFinset S) (p x v) := by
  refine ⟨fun ξ hξ ↦ ?_, ?_⟩
  · rw [hprod x v ξ]
    exact Finset.prod_nonneg fun k _ ↦ (hf k).nonneg (Fintype.mem_piFinset.mp hξ k)
  · have hcongr : ∑ ξ ∈ Fintype.piFinset S, p x v ξ =
        ∑ ξ ∈ Fintype.piFinset S, ∏ k : K, f k x v (ξ k) :=
      Finset.sum_congr rfl fun ξ _ ↦ hprod x v ξ
    rw [hcongr, sum_pi_prod_eq_prod_sum]
    exact Finset.prod_eq_one fun k _ ↦ (hf k).sum_eq_one

/-- When `x k` selects level `ℓ₀` and `v k` selects level `ℓ₀'` (`1` at that index, `0`
elsewhere), `binaryLevelProb` evaluates to `f k ω ℓ₀ ℓ₀'`. -/
theorem binaryLevelProb_single {K σ : Type*} (L L' : ℕ)
    (f : K → σ → Fin (L + 1) → Fin (L' + 1) → ℝ)
    (x : K → Fin (L + 1) → ℝ) (v : K → Fin (L' + 1) → ℝ)
    (k : K) (ω : σ) (ℓ₀ : Fin (L + 1)) (ℓ₀' : Fin (L' + 1))
    (hx : ∀ ℓ, x k ℓ = if ℓ = ℓ₀ then 1 else 0)
    (hv : ∀ ℓ', v k ℓ' = if ℓ' = ℓ₀' then 1 else 0) :
    binaryLevelProb L L' f x v k ω = f k ω ℓ₀ ℓ₀' := by
  simp [binaryLevelProb_apply, hx, hv]

/-- Exactness of McCormick linearization on `{0, 1}`: for `x, v ∈ {0, 1}`, a variable `w`
satisfies the four McCormick envelope inequalities (`0 ≤ w`, `w ≤ x`, `w ≤ v`, `x + v - 1 ≤ w`)
if and only if `w = x * v`. -/
theorem mccormick_exact_on_binary {x v w : ℝ} (hx : x = 0 ∨ x = 1) (hv : v = 0 ∨ v = 1) :
    (0 ≤ w ∧ w ≤ x ∧ w ≤ v ∧ x + v - 1 ≤ w) ↔ w = x * v := by
  rcases hx with rfl | rfl <;> rcases hv with rfl | rfl <;> constructor <;> intro h
  · linarith
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end ComponentParameterizationTheorems

end Papers.arxiv_2409_08385
