module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.StochasticProgramming.SupportRefinement


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# SP-DDRC Formulation, Second-Stage Recourse LP Duality, and One-Hot Reformulation

This module formalizes the foundational mathematical formulations of stochastic programs with
decision-dependent random capacities (SP-DDRC) from Hugh Medal and Samuel Affar,
*A Successive Refinement for Solving Stochastic Programs with Decision-Dependent Random
Capacities* (`arXiv:2409.08403`), proved under standard Lean axioms:

1. **Second-stage recourse linear program (`RecourseLP`)**: primal feasibility
   (`RecourseLP.IsFeasible`), optimal recourse value (`RecourseLP.recourseVal`), standard-form
   slack reduction (`RecourseLP.stdMatrix`, `RecourseLP.stdRhs`, `RecourseLP.stdCost`,
   `RecourseLP.IsDualFeasible`, `RecourseLP.dualObj`), unconditional strong LP duality
   (`RecourseLP.recourseVal_eq_sSup_dualObj`,
   `RecourseLP.exists_primalOptimal_and_dualOptimal_recourse`), and convexity of `P.recourseVal`
   over any convex set of primal-feasible realizations when a dual-feasible point exists
   (`RecourseLP.convexOn_recourseVal_of_dualFeasible`).
2. **Product probability law and first-stage SP-DDRC (`prodLaw`, `firstStageObj`,
   `firstStageOptVal`)**: factorized endogenous scenario probabilities and the first-stage
   stochastic optimization problem.
3. **One-hot binary reformulation and deterministic equivalent (`IsOneHotBinary`, `oneHotEquiv`,
   `discreteMarginalProb`, `discreteProdLaw`, `multiProgramFeasible`, `multiProgramObj`,
   `multiProgramOptVal`)**: exact bijection between one-hot binary matrices and discrete
   allocation vectors, equivalence of the multilinear probability expression with the product
   law, and equivalence of optimal values between the deterministic equivalent and the two-stage
   problem under primal and dual recourse feasibility.
4. **Conditional independence extension (`condIndepLaw`, `condIndepFirstStageObj`)**: mixture
   representation over an exogenous background random parameter `\gamma \in \Gamma`.
5. **Non-degenerate intended-domain witness (`exists_nontrivial_recourseLP_and_oneHot`)**:
   explicit `n = 2, n₂ = 3, m = 1, K = 1, L = 1` instantiation verifying joint primal/dual
   feasibility on `supportBox 2 1`, convexity and distinct extremal recourse values, and faithful
   one-hot decoding of a non-constant allocation.

## Main declarations

- `RecourseLP`, `RecourseLP.IsFeasible`, `RecourseLP.recourseVal`, `RecourseLP.stdMatrix`,
  `RecourseLP.stdRhs`, `RecourseLP.stdCost`, `RecourseLP.IsDualFeasible`, `RecourseLP.dualObj`,
  `RecourseLP.IsPrimalOptimal`, `RecourseLP.IsDualOptimal`,
  `RecourseLP.isDualFeasible_iff_stdDualFeasible`,
  `RecourseLP.isFeasible_iff_exists_stdPrimalFeasible`, `RecourseLP.recourseVal_eq_stdPrimal_sInf`,
  `RecourseLP.weak_duality_recourse`, `RecourseLP.recourseVal_eq_sSup_dualObj`,
  `RecourseLP.exists_primalOptimal_and_dualOptimal_recourse`, `RecourseLP.convex_jointFeasibleSet`,
  `RecourseLP.recourseVal_eq_infimalValue`, `RecourseLP.convexOn_recourseVal_of_dualFeasible`.
- `prodLaw`, `firstStageObj`, `firstStageOptVal`.
- `IsOneHotBinary`, `oneHotEquiv`, `finite_isOneHotBinary`, `sum_mul_oneHot_eq`,
  `sum_mul_oneHot_eq_coe`, `discreteMarginalProb`, `isProbWeights_discreteMarginalProb`,
  `discreteProdLaw`, `discreteProdLaw_eq_prodLaw_of_isOneHot`,
  `discreteProdLaw_eq_prodLaw_real_of_isOneHot`, `multiProgramFeasible`, `multiProgramObj`,
  `multiProgramOptVal`, `multiProgramObj_eq_firstStageObj`,
  `multiProgramObj_eq_firstStageObj_of_isOneHot`, `multiProgramOptVal_eq_firstStageOptVal`,
  `multiProgramOptVal_eq_firstStageOptVal_alloc`.
- `condIndepLaw`, `condIndepFirstStageObj`, `condIndepFirstStageObj_eq_expectation`,
  `condIndepFirstStageObj_eq_firstStageObj_mixture`.
- `exists_nontrivial_recourseLP_and_oneHot`.

## Source correspondence

Corresponds to `ArXiV.tex`:
- Section 1: `Eq. (1)`, `Eq. (2)`, `Eqs. (3)–(3d)`.
- Section 3: `Eq. (4)`, `Eqs. (5)–(5d)`.
- Section 4: convexity of `\Theta` via LP duality.
- Section 7: conditional independence extension `Eq. (28)`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2409_08403

/-! ### 1. Second-stage recourse LP, standard-form bridge, duality, and convexity -/

section SecondStageRecourse

open PaperLib

/-- Second-stage recourse linear program
`\min_{y \ge 0} \{ q^\top y : W y = b,\; y_i \le u_i \xi_i \text{ for } i < n \}`
with `n \le n₂`. -/
@[ext] structure RecourseLP (m n n₂ : ℕ) where
  /-- Inclusion bound ensuring the first `n` second-stage variables carry random capacities. -/
  hn : n ≤ n₂
  /-- Second-stage linear objective cost vector. -/
  q : Fin n₂ → ℝ
  /-- Recourse technology matrix. -/
  W : Matrix (Fin m) (Fin n₂) ℝ
  /-- Second-stage right-hand side vector. -/
  b : Fin m → ℝ
  /-- Base component capacity vector multiplying the random capacity level `\xi_i`. -/
  u : Fin n → ℝ

/-- Primal feasibility of a second-stage vector `y : Fin n₂ → ℝ` for capacity realization
`\xi : Fin n → ℝ`. -/
@[expose] def RecourseLP.IsFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (y : Fin n₂ → ℝ) : Prop :=
  P.W *ᵥ y = P.b ∧ (∀ i : Fin n, y (Fin.castLE P.hn i) ≤ P.u i * ξ i) ∧ ∀ j : Fin n₂, 0 ≤ y j

lemma RecourseLP.isFeasible_def {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (y : Fin n₂ → ℝ) :
    P.IsFeasible ξ y =
      (P.W *ᵥ y = P.b ∧ (∀ i : Fin n, y (Fin.castLE P.hn i) ≤ P.u i * ξ i) ∧
        ∀ j : Fin n₂, 0 ≤ y j) := rfl

@[simp, grind =] lemma RecourseLP.isFeasible_iff {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} :
    P.IsFeasible ξ y ↔
      P.W *ᵥ y = P.b ∧ (∀ i : Fin n, y (Fin.castLE P.hn i) ≤ P.u i * ξ i) ∧
        ∀ j : Fin n₂, 0 ≤ y j := .rfl

/-- Equality constraints `W y = b` of a recourse-feasible vector `y`. -/
theorem RecourseLP.IsFeasible.mulVec_eq {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} (hy : P.IsFeasible ξ y) : P.W *ᵥ y = P.b := hy.1

/-- Capacity upper bound `y_i \le u_i \xi_i` of a recourse-feasible vector `y`. -/
theorem RecourseLP.IsFeasible.cap_le {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} (hy : P.IsFeasible ξ y) (i : Fin n) :
    y (Fin.castLE P.hn i) ≤ P.u i * ξ i := hy.2.1 i

/-- Nonnegativity `0 \le y_j` of a recourse-feasible vector `y`. -/
theorem RecourseLP.IsFeasible.nonneg {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} (hy : P.IsFeasible ξ y) (j : Fin n₂) : 0 ≤ y j := hy.2.2 j

/-- Optimal second-stage recourse value
`\inf \{ q^\top y : P.\mathrm{IsFeasible}\;\xi\;y \}`. -/
@[expose] noncomputable def RecourseLP.recourseVal {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) : ℝ :=
  sInf ((P.q ⬝ᵥ ·) '' {y | P.IsFeasible ξ y})

lemma RecourseLP.recourseVal_def {m n n₂ : ℕ} (P : RecourseLP m n n₂) (ξ : Fin n → ℝ) :
    P.recourseVal ξ = sInf ((P.q ⬝ᵥ ·) '' {y | P.IsFeasible ξ y}) := rfl

@[simp, grind =] lemma RecourseLP.recourseVal_apply {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) :
    P.recourseVal ξ = sInf ((P.q ⬝ᵥ ·) '' {y | P.IsFeasible ξ y}) := rfl

/-- Any feasible recourse vector upper-bounds `P.recourseVal ξ` when the recourse image is
bounded below. -/
theorem RecourseLP.recourseVal_le {m n n₂ : ℕ} {P : RecourseLP m n n₂} {ξ : Fin n → ℝ}
    {y : Fin n₂ → ℝ} (hBdd : BddBelow ((P.q ⬝ᵥ ·) '' {y' | P.IsFeasible ξ y'}))
    (hy : P.IsFeasible ξ y) :
    P.recourseVal ξ ≤ P.q ⬝ᵥ y :=
  csInf_le hBdd ⟨y, hy, rfl⟩

/-- Any uniform lower bound on all feasible recourse objectives lower-bounds `P.recourseVal ξ`
when at least one feasible vector exists. -/
theorem RecourseLP.le_recourseVal {m n n₂ : ℕ} {P : RecourseLP m n n₂} {ξ : Fin n → ℝ}
    {δ : ℝ} (hNe : ∃ y, P.IsFeasible ξ y)
    (hLe : ∀ y, P.IsFeasible ξ y → δ ≤ P.q ⬝ᵥ y) :
    δ ≤ P.recourseVal ξ :=
  let ⟨y, hy⟩ := hNe
  le_csInf ⟨P.q ⬝ᵥ y, y, hy, rfl⟩ (by rintro _ ⟨y', hy', rfl⟩; exact hLe y' hy')

/-- Standard-form constraint matrix encoding `W y = b` and `y_i + s_i = u_i \xi_i`. -/
@[expose] def RecourseLP.stdMatrix {m n n₂ : ℕ} (P : RecourseLP m n n₂) :
    Matrix (Fin m ⊕ Fin n) (Fin n₂ ⊕ Fin n) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl r', .inl j => P.W r' j
    | .inl _, .inr _ => 0
    | .inr i, .inl j => if Fin.castLE P.hn i = j then 1 else 0
    | .inr i, .inr i' => if i = i' then 1 else 0

lemma RecourseLP.stdMatrix_def {m n n₂ : ℕ} (P : RecourseLP m n n₂) :
    P.stdMatrix = Matrix.of fun r c ↦ match r, c with
      | .inl r', .inl j => P.W r' j
      | .inl _, .inr _ => 0
      | .inr i, .inl j => if Fin.castLE P.hn i = j then 1 else 0
      | .inr i, .inr i' => if i = i' then 1 else 0 := rfl

@[simp, grind =] lemma RecourseLP.stdMatrix_apply {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (r : Fin m ⊕ Fin n) (c : Fin n₂ ⊕ Fin n) :
    P.stdMatrix r c = match r, c with
      | .inl r', .inl j => P.W r' j
      | .inl _, .inr _ => 0
      | .inr i, .inl j => if Fin.castLE P.hn i = j then 1 else 0
      | .inr i, .inr i' => if i = i' then 1 else 0 := rfl

/-- Standard-form right-hand side vector `(b, u \odot \xi)`. -/
@[expose] def RecourseLP.stdRhs {m n n₂ : ℕ} (P : RecourseLP m n n₂) (ξ : Fin n → ℝ) :
    Fin m ⊕ Fin n → ℝ :=
  Sum.elim P.b (fun i ↦ P.u i * ξ i)

lemma RecourseLP.stdRhs_def {m n n₂ : ℕ} (P : RecourseLP m n n₂) (ξ : Fin n → ℝ) :
    P.stdRhs ξ = Sum.elim P.b (fun i ↦ P.u i * ξ i) := rfl

@[simp, grind =] lemma RecourseLP.stdRhs_apply {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (r : Fin m ⊕ Fin n) :
    P.stdRhs ξ r = Sum.elim P.b (fun i ↦ P.u i * ξ i) r := rfl

/-- Standard-form objective cost vector `(q, 0)`. -/
@[expose] def RecourseLP.stdCost {m n n₂ : ℕ} (P : RecourseLP m n n₂) : Fin n₂ ⊕ Fin n → ℝ :=
  Sum.elim P.q 0

lemma RecourseLP.stdCost_def {m n n₂ : ℕ} (P : RecourseLP m n n₂) :
    P.stdCost = Sum.elim P.q 0 := rfl

@[simp, grind =] lemma RecourseLP.stdCost_apply {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (c : Fin n₂ ⊕ Fin n) :
    P.stdCost c = Sum.elim P.q 0 c := rfl

/-- Dual feasibility for the second-stage recourse LP with multipliers `\alpha` on `W y = b`
and nonnegative capacity multipliers `\beta \ge 0` on `y_i \le u_i \xi_i`. -/
@[expose] def RecourseLP.IsDualFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (α : Fin m → ℝ) (β : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ β i) ∧
    ∀ j : Fin n₂, (P.Wᵀ *ᵥ α) j - (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) ≤ P.q j

lemma RecourseLP.isDualFeasible_def {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (α : Fin m → ℝ) (β : Fin n → ℝ) :
    P.IsDualFeasible α β =
      ((∀ i : Fin n, 0 ≤ β i) ∧
        ∀ j : Fin n₂,
          (P.Wᵀ *ᵥ α) j - (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) ≤ P.q j) := rfl

@[simp, grind =] lemma RecourseLP.isDualFeasible_iff {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {α : Fin m → ℝ} {β : Fin n → ℝ} :
    P.IsDualFeasible α β ↔
      (∀ i : Fin n, 0 ≤ β i) ∧
        ∀ j : Fin n₂, (P.Wᵀ *ᵥ α) j - (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) ≤ P.q j := .rfl

/-- Nonnegativity of the capacity dual multipliers `\beta_i`. -/
theorem RecourseLP.IsDualFeasible.nonneg {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {α : Fin m → ℝ} {β : Fin n → ℝ} (hdual : P.IsDualFeasible α β) (i : Fin n) : 0 ≤ β i :=
  hdual.1 i

/-- Dual reduced-cost inequality `(W^\top \alpha)_j - \beta_j \le q_j`. -/
theorem RecourseLP.IsDualFeasible.le {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {α : Fin m → ℝ} {β : Fin n → ℝ} (hdual : P.IsDualFeasible α β) (j : Fin n₂) :
    (P.Wᵀ *ᵥ α) j - (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) ≤ P.q j :=
  hdual.2 j

/-- Dual objective value `b^\top \alpha - \sum_i u_i \xi_i \beta_i` of the recourse LP. -/
@[expose] def RecourseLP.dualObj {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) : ℝ :=
  P.b ⬝ᵥ α - ∑ i : Fin n, P.u i * ξ i * β i

lemma RecourseLP.dualObj_def {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) :
    P.dualObj ξ α β = P.b ⬝ᵥ α - ∑ i : Fin n, P.u i * ξ i * β i := rfl

@[simp, grind =] lemma RecourseLP.dualObj_apply {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) :
    P.dualObj ξ α β = P.b ⬝ᵥ α - ∑ i : Fin n, P.u i * ξ i * β i := rfl

/-- Primal optimality for the second-stage recourse LP at realization `\xi`. -/
@[expose] def RecourseLP.IsPrimalOptimal {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (y : Fin n₂ → ℝ) : Prop :=
  P.IsFeasible ξ y ∧ ∀ y', P.IsFeasible ξ y' → P.q ⬝ᵥ y ≤ P.q ⬝ᵥ y'

lemma RecourseLP.isPrimalOptimal_def {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (y : Fin n₂ → ℝ) :
    P.IsPrimalOptimal ξ y =
      (P.IsFeasible ξ y ∧ ∀ y', P.IsFeasible ξ y' → P.q ⬝ᵥ y ≤ P.q ⬝ᵥ y') := rfl

@[simp, grind =] lemma RecourseLP.isPrimalOptimal_iff {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} :
    P.IsPrimalOptimal ξ y ↔
      P.IsFeasible ξ y ∧ ∀ y', P.IsFeasible ξ y' → P.q ⬝ᵥ y ≤ P.q ⬝ᵥ y' := .rfl

/-- Feasibility of a primal optimal recourse vector. -/
theorem RecourseLP.IsPrimalOptimal.isFeasible {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} (hy : P.IsPrimalOptimal ξ y) :
    P.IsFeasible ξ y := hy.1

/-- Optimality inequality of a primal optimal recourse vector. -/
theorem RecourseLP.IsPrimalOptimal.le_dotProduct {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {y y' : Fin n₂ → ℝ} (hy : P.IsPrimalOptimal ξ y)
    (hy' : P.IsFeasible ξ y') : P.q ⬝ᵥ y ≤ P.q ⬝ᵥ y' := hy.2 y' hy'

/-- Any primal optimal recourse vector attains `P.recourseVal ξ`. -/
theorem RecourseLP.IsPrimalOptimal.dotProduct_eq_recourseVal {m n n₂ : ℕ}
    {P : RecourseLP m n n₂} {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ}
    (hy : P.IsPrimalOptimal ξ y) : P.q ⬝ᵥ y = P.recourseVal ξ :=
  (show IsLeast ((P.q ⬝ᵥ ·) '' {y' | P.IsFeasible ξ y'}) (P.q ⬝ᵥ y) from
    ⟨⟨y, hy.isFeasible, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.le_dotProduct hy'⟩).csInf_eq.symm

/-- Dual optimality for the second-stage recourse LP at realization `\xi`. -/
@[expose] def RecourseLP.IsDualOptimal {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) : Prop :=
  P.IsDualFeasible α β ∧ ∀ α' β', P.IsDualFeasible α' β' → P.dualObj ξ α' β' ≤ P.dualObj ξ α β

lemma RecourseLP.isDualOptimal_def {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) :
    P.IsDualOptimal ξ α β =
      (P.IsDualFeasible α β ∧
        ∀ α' β', P.IsDualFeasible α' β' → P.dualObj ξ α' β' ≤ P.dualObj ξ α β) := rfl

@[simp, grind =] lemma RecourseLP.isDualOptimal_iff {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {α : Fin m → ℝ} {β : Fin n → ℝ} :
    P.IsDualOptimal ξ α β ↔
      P.IsDualFeasible α β ∧
        ∀ α' β', P.IsDualFeasible α' β' → P.dualObj ξ α' β' ≤ P.dualObj ξ α β := .rfl

/-- Dual feasibility of a dual optimal multiplier pair. -/
theorem RecourseLP.IsDualOptimal.isDualFeasible {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {α : Fin m → ℝ} {β : Fin n → ℝ} (h : P.IsDualOptimal ξ α β) :
    P.IsDualFeasible α β := h.1

/-- Dual optimality inequality maximizing `P.dualObj ξ`. -/
theorem RecourseLP.IsDualOptimal.dualObj_le {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {ξ : Fin n → ℝ} {α α' : Fin m → ℝ} {β β' : Fin n → ℝ}
    (h : P.IsDualOptimal ξ α β) (h' : P.IsDualFeasible α' β') :
    P.dualObj ξ α' β' ≤ P.dualObj ξ α β := h.2 α' β' h'

private lemma sum_ite_castLE_mul {n n₂ : ℕ} (hn : n ≤ n₂) (γ : Fin n → ℝ) (j : Fin n₂) :
    (∑ i : Fin n, (if Fin.castLE hn i = j then (1 : ℝ) else 0) * γ i) =
      if h : (j : ℕ) < n then γ ⟨j, h⟩ else 0 := by
  split_ifs with h
  · have hEq : ∀ i : Fin n, Fin.castLE hn i = j ↔ i = ⟨j.val, h⟩ := by
      intro i; simp [Fin.ext_iff]
    have hSum : (∑ i : Fin n, (if Fin.castLE hn i = j then (1 : ℝ) else 0) * γ i) =
        ∑ i : Fin n, if i = ⟨j.val, h⟩ then γ i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = ⟨j.val, h⟩
      · have hi' : Fin.castLE hn i = j := (hEq i).mpr hi
        rw [hi']; simp [hi]
      · have hi' : Fin.castLE hn i ≠ j := mt (hEq i).mp hi
        simp [hi, hi']
    rw [hSum, Finset.sum_ite_eq']
    simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : Fin.castLE hn i ≠ j := by
      intro heq
      have hlt : (j : ℕ) < n := by
        have := congrArg Fin.val heq
        simp only [Fin.val_castLE] at this
        rw [← this]; exact i.isLt
      exact h hlt
    simp [hne]

private lemma stdMatrix_mulVec_inl {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (z : Fin n₂ ⊕ Fin n → ℝ) (r' : Fin m) :
    (P.stdMatrix *ᵥ z) (.inl r') = (P.W *ᵥ fun j ↦ z (.inl j)) r' := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma stdMatrix_mulVec_inr {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (z : Fin n₂ ⊕ Fin n → ℝ) (i : Fin n) :
    (P.stdMatrix *ᵥ z) (.inr i) = z (.inl (Fin.castLE P.hn i)) + z (.inr i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq]

private lemma stdMatrix_transpose_mulVec_inl {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (w : Fin m ⊕ Fin n → ℝ) (j : Fin n₂) :
    (P.stdMatrixᵀ *ᵥ w) (.inl j) =
      (P.Wᵀ *ᵥ fun r ↦ w (.inl r)) j +
        if h : (j : ℕ) < n then w (.inr ⟨j, h⟩) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (∑ r : Fin m, P.stdMatrixᵀ (.inl j) (.inl r) * w (.inl r)) =
      (P.Wᵀ *ᵥ fun r ↦ w (.inl r)) j := by
    simp [Matrix.mulVec, dotProduct]
  have h2 : (∑ i : Fin n, P.stdMatrixᵀ (.inl j) (.inr i) * w (.inr i)) =
      if h : (j : ℕ) < n then w (.inr ⟨j, h⟩) else 0 := by
    simpa [Matrix.transpose_apply] using sum_ite_castLE_mul P.hn (fun i ↦ w (.inr i)) j
  rw [h1, h2]

private lemma stdMatrix_transpose_mulVec_inr {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (w : Fin m ⊕ Fin n → ℝ) (i : Fin n) :
    (P.stdMatrixᵀ *ᵥ w) (.inr i) = w (.inr i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq']

private lemma stdCost_dotProduct_eq {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (z : Fin n₂ ⊕ Fin n → ℝ) :
    P.stdCost ⬝ᵥ z = P.q ⬝ᵥ (fun j ↦ z (.inl j)) := by
  simp [RecourseLP.stdCost, dotProduct, Fintype.sum_sum_type]

private lemma stdRhs_dotProduct_elim {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) :
    P.stdRhs ξ ⬝ᵥ Sum.elim α (-β) = P.dualObj ξ α β := by
  simp only [RecourseLP.stdRhs, RecourseLP.dualObj, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma isDualFeasible_std_iff {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (w : Fin m ⊕ Fin n → ℝ) :
    LinearProgramming.IsDualFeasible P.stdMatrix P.stdCost w ↔
      P.IsDualFeasible (fun r ↦ w (.inl r)) (fun i ↦ -w (.inr i)) := by
  rw [LinearProgramming.isDualFeasible_iff, Sum.forall, RecourseLP.isDualFeasible_iff, and_comm]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [stdMatrix_transpose_mulVec_inr, RecourseLP.stdCost_apply, Sum.elim_inr, Pi.zero_apply]
    exact ⟨fun h ↦ neg_nonneg.mpr h, fun h ↦ nonpos_of_neg_nonneg h⟩
  · rw [stdMatrix_transpose_mulVec_inl, RecourseLP.stdCost_apply, Sum.elim_inl]
    split_ifs with h
    · simp only [sub_neg_eq_add]
    · simp only [add_zero, sub_zero]

/-- Equivalence between recourse dual feasibility of `(\alpha, \beta)` and standard-form dual
feasibility of `Sum.elim \alpha (-\beta)`. -/
theorem RecourseLP.isDualFeasible_iff_stdDualFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (α : Fin m → ℝ) (β : Fin n → ℝ) :
    P.IsDualFeasible α β ↔
      LinearProgramming.IsDualFeasible P.stdMatrix P.stdCost (Sum.elim α (-β)) := by
  rw [isDualFeasible_std_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_neg]

private lemma isPrimalFeasible_std_iff {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (y : Fin n₂ → ℝ) (s : Fin n → ℝ) :
    LinearProgramming.IsPrimalFeasible P.stdMatrix (P.stdRhs ξ) (Sum.elim y s) ↔
      P.W *ᵥ y = P.b ∧ (∀ i, y (Fin.castLE P.hn i) + s i = P.u i * ξ i) ∧
        (∀ j, 0 ≤ y j) ∧ ∀ i, 0 ≤ s i := by
  rw [LinearProgramming.isPrimalFeasible_iff, funext_iff, Sum.forall, Sum.forall]
  constructor
  · rintro ⟨⟨hW, hCap⟩, hy0, hs0⟩
    refine ⟨funext fun r ↦ ?_, fun i ↦ ?_, hy0, hs0⟩
    · simpa [stdMatrix_mulVec_inl] using hW r
    · simpa [stdMatrix_mulVec_inr] using hCap i
  · rintro ⟨hW, hCap, hy0, hs0⟩
    refine ⟨⟨fun r ↦ ?_, fun i ↦ ?_⟩, hy0, hs0⟩
    · simpa [stdMatrix_mulVec_inl] using congrFun hW r
    · simpa [stdMatrix_mulVec_inr] using hCap i

/-- Equivalence between recourse primal feasibility of `y` and existence of slack `s` making
`Sum.elim y s` standard-form primal feasible. -/
theorem RecourseLP.isFeasible_iff_exists_stdPrimalFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) (y : Fin n₂ → ℝ) :
    P.IsFeasible ξ y ↔
      ∃ s : Fin n → ℝ,
        LinearProgramming.IsPrimalFeasible P.stdMatrix (P.stdRhs ξ) (Sum.elim y s) := by
  constructor
  · rintro ⟨hW, hCap, hy0⟩
    refine ⟨fun i ↦ P.u i * ξ i - y (Fin.castLE P.hn i), ?_⟩
    exact (isPrimalFeasible_std_iff P ξ y _).mpr
      ⟨hW, fun i ↦ by ring, hy0, fun i ↦ sub_nonneg.mpr (hCap i)⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hW, hCap, hy0, hs0⟩ := (isPrimalFeasible_std_iff P ξ y s).mp hs
    refine ⟨hW, fun i ↦ ?_, hy0⟩
    have hi := hCap i
    have hsi := hs0 i
    linarith

private lemma primalObj_image_eq_std {m n n₂ : ℕ} (P : RecourseLP m n n₂) (ξ : Fin n → ℝ) :
    (P.q ⬝ᵥ ·) '' {y | P.IsFeasible ξ y} =
      (P.stdCost ⬝ᵥ ·) ''
        {z : Fin n₂ ⊕ Fin n → ℝ |
          LinearProgramming.IsPrimalFeasible P.stdMatrix (P.stdRhs ξ) z} := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := (P.isFeasible_iff_exists_stdPrimalFeasible ξ y).mp hy
    refine ⟨Sum.elim y s, hs, ?_⟩
    dsimp only
    exact stdCost_dotProduct_eq P (Sum.elim y s)
  · rintro ⟨z, hz, rfl⟩
    have hz' : z = Sum.elim (fun j ↦ z (.inl j)) (fun i ↦ z (.inr i)) := by
      ext (j | i) <;> rfl
    have hy : P.IsFeasible ξ (fun j ↦ z (.inl j)) :=
      (P.isFeasible_iff_exists_stdPrimalFeasible ξ _).mpr
        ⟨fun i ↦ z (.inr i), hz' ▸ hz⟩
    refine ⟨fun j ↦ z (.inl j), hy, ?_⟩
    exact (stdCost_dotProduct_eq P z).symm

/-- `P.recourseVal ξ` equals the infimal objective of the slack-augmented standard-form LP. -/
theorem RecourseLP.recourseVal_eq_stdPrimal_sInf {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) :
    P.recourseVal ξ =
      sInf ((P.stdCost ⬝ᵥ ·) ''
        {z : Fin n₂ ⊕ Fin n → ℝ |
          LinearProgramming.IsPrimalFeasible P.stdMatrix (P.stdRhs ξ) z}) := by
  rw [RecourseLP.recourseVal_apply, primalObj_image_eq_std]

private lemma dualObj_image_eq_std {m n n₂ : ℕ} (P : RecourseLP m n n₂) (ξ : Fin n → ℝ) :
    {v : ℝ | ∃ α β, P.IsDualFeasible α β ∧ v = P.dualObj ξ α β} =
      (P.stdRhs ξ ⬝ᵥ ·) ''
        {w : Fin m ⊕ Fin n → ℝ | LinearProgramming.IsDualFeasible P.stdMatrix P.stdCost w} := by
  ext v
  constructor
  · rintro ⟨α, β, hD, rfl⟩
    refine ⟨Sum.elim α (-β), (P.isDualFeasible_iff_stdDualFeasible α β).mp hD, ?_⟩
    exact stdRhs_dotProduct_elim P ξ α β
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun r ↦ w (.inl r), fun i ↦ -w (.inr i),
      (isDualFeasible_std_iff P w).mp hw, ?_⟩
    have hwEq : w = Sum.elim (fun r ↦ w (.inl r)) (-(fun i ↦ -w (.inr i))) := by
      ext (r | i) <;> simp
    dsimp only
    conv_lhs => rw [hwEq, stdRhs_dotProduct_elim]

/-- Weak LP duality for the second-stage recourse LP: any dual feasible `(\alpha, \beta)`
lower-bounds any primal feasible objective `P.q ⬝ᵥ y`. -/
theorem RecourseLP.weak_duality_recourse {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    {ξ : Fin n → ℝ} {y : Fin n₂ → ℝ} {α : Fin m → ℝ} {β : Fin n → ℝ}
    (hy : P.IsFeasible ξ y) (hdual : P.IsDualFeasible α β) :
    P.dualObj ξ α β ≤ P.q ⬝ᵥ y := by
  obtain ⟨s, hs⟩ := (P.isFeasible_iff_exists_stdPrimalFeasible ξ y).mp hy
  have hwd := LinearProgramming.weak_duality hs
    ((P.isDualFeasible_iff_stdDualFeasible α β).mp hdual)
  rwa [stdRhs_dotProduct_elim, stdCost_dotProduct_eq] at hwd

/-- Boundedness below of the recourse primal objective image from dual feasibility. -/
theorem RecourseLP.bddBelow_of_dualFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (hD : ∃ α β, P.IsDualFeasible α β) (ξ : Fin n → ℝ) :
    BddBelow ((P.q ⬝ᵥ ·) '' {y | P.IsFeasible ξ y}) := by
  obtain ⟨α, β, hdual⟩ := hD
  exact ⟨P.dualObj ξ α β, by
    rintro _ ⟨y, hy, rfl⟩; exact P.weak_duality_recourse hy hdual⟩

/-- Strong LP duality (value equality) for the second-stage recourse LP: when primal and dual
feasible points exist, `P.recourseVal ξ` equals the supremum of `P.dualObj ξ`. -/
theorem RecourseLP.recourseVal_eq_sSup_dualObj {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    {ξ : Fin n → ℝ} (hP : ∃ y, P.IsFeasible ξ y) (hD : ∃ α β, P.IsDualFeasible α β) :
    P.recourseVal ξ =
      sSup {v : ℝ | ∃ α β, P.IsDualFeasible α β ∧ v = P.dualObj ξ α β} := by
  obtain ⟨y, hy⟩ := hP
  obtain ⟨s, hs⟩ := (P.isFeasible_iff_exists_stdPrimalFeasible ξ y).mp hy
  obtain ⟨α, β, hdual⟩ := hD
  have hD' : ∃ w, LinearProgramming.IsDualFeasible P.stdMatrix P.stdCost w :=
    ⟨Sum.elim α (-β), (P.isDualFeasible_iff_stdDualFeasible α β).mp hdual⟩
  rw [P.recourseVal_eq_stdPrimal_sInf ξ, dualObj_image_eq_std]
  exact LinearProgramming.sInf_primalObj_eq_sSup_dualObj_of_feasible ⟨Sum.elim y s, hs⟩ hD'

/-- Strong LP duality (primal and dual attainment) for the second-stage recourse LP from primal
and dual feasibility. -/
theorem RecourseLP.exists_primalOptimal_and_dualOptimal_recourse {m n n₂ : ℕ}
    (P : RecourseLP m n n₂) {ξ : Fin n → ℝ}
    (hP : ∃ y, P.IsFeasible ξ y) (hD : ∃ α β, P.IsDualFeasible α β) :
    ∃ y α β, P.IsPrimalOptimal ξ y ∧ P.IsDualOptimal ξ α β ∧
      P.q ⬝ᵥ y = P.dualObj ξ α β := by
  obtain ⟨y₀, hy₀⟩ := hP
  obtain ⟨s₀, hs₀⟩ := (P.isFeasible_iff_exists_stdPrimalFeasible ξ y₀).mp hy₀
  obtain ⟨α₀, β₀, hdual₀⟩ := hD
  obtain ⟨z, w, hz, hw, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨Sum.elim y₀ s₀, hs₀⟩
      ⟨Sum.elim α₀ (-β₀), (P.isDualFeasible_iff_stdDualFeasible α₀ β₀).mp hdual₀⟩
  let y : Fin n₂ → ℝ := fun j ↦ z (.inl j)
  let α : Fin m → ℝ := fun r ↦ w (.inl r)
  let β : Fin n → ℝ := fun i ↦ -w (.inr i)
  have hzEq : z = Sum.elim y (fun i ↦ z (.inr i)) := by ext (j | i) <;> rfl
  have hwEq : w = Sum.elim α (-β) := by ext (r | i) <;> simp [α, β]
  have hyFeas : P.IsFeasible ξ y :=
    (P.isFeasible_iff_exists_stdPrimalFeasible ξ y).mpr ⟨fun i ↦ z (.inr i), hzEq ▸ hz.1⟩
  have hdualFeas : P.IsDualFeasible α β := (isDualFeasible_std_iff P w).mp hw.1
  refine ⟨y, α, β, ⟨hyFeas, fun y' hy' ↦ ?_⟩, ⟨hdualFeas, fun α' β' h' ↦ ?_⟩, ?_⟩
  · obtain ⟨s', hs'⟩ := (P.isFeasible_iff_exists_stdPrimalFeasible ξ y').mp hy'
    have hle := hz.le_dotProduct hs'
    rwa [stdCost_dotProduct_eq, stdCost_dotProduct_eq] at hle
  · have hle := hw.dotProduct_le ((P.isDualFeasible_iff_stdDualFeasible α' β').mp h')
    rw [stdRhs_dotProduct_elim] at hle
    conv_rhs at hle => rw [hwEq, stdRhs_dotProduct_elim]
    exact hle
  · rw [stdCost_dotProduct_eq] at hEq
    conv_rhs at hEq => rw [hwEq, stdRhs_dotProduct_elim]
    exact hEq

/-- Joint convexity of the second-stage feasible set `\{(ξ, y) | P.IsFeasible ξ y\}` in
`(Fin n → ℝ) × (Fin n₂ → ℝ)`. -/
theorem RecourseLP.convex_jointFeasibleSet {m n n₂ : ℕ} (P : RecourseLP m n n₂) :
    Convex ℝ {p : (Fin n → ℝ) × (Fin n₂ → ℝ) | P.IsFeasible p.1 p.2} := by
  rintro ⟨ξ₁, y₁⟩ ⟨hW₁, hCap₁, hy₁⟩ ⟨ξ₂, y₂⟩ ⟨hW₂, hCap₂, hy₂⟩ a b ha hb hab
  refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Matrix.mulVec_add, Matrix.mulVec_smul,
      hW₁, hW₂, ← add_smul, hab, one_smul]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * y₁ (Fin.castLE P.hn i) + b * y₂ (Fin.castLE P.hn i)
        ≤ a * (P.u i * ξ₁ i) + b * (P.u i * ξ₂ i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hCap₁ i) ha)
            (mul_le_mul_of_nonneg_left (hCap₂ i) hb)
      _ = P.u i * (a * ξ₁ i + b * ξ₂ i) := by ring
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j))

/-- Identification of `P.recourseVal` with `Optimization.infimalValue` on the joint feasible
set `\{(ξ, y) | P.IsFeasible ξ y\}`. -/
theorem RecourseLP.recourseVal_eq_infimalValue {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (ξ : Fin n → ℝ) :
    P.recourseVal ξ =
      Optimization.infimalValue
        {p : (Fin n → ℝ) × (Fin n₂ → ℝ) | P.IsFeasible p.1 p.2}
        (fun p ↦ P.q ⬝ᵥ p.2) ξ := rfl

/-- Convexity of the second-stage recourse value function `P.recourseVal` over any convex set
`S \subseteq \mathrm{Fin}\, n \to \mathbb{R}$ on which `P` is primal feasible and globally dual
feasible. -/
theorem RecourseLP.convexOn_recourseVal_of_dualFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    (hP : ∀ ξ ∈ S, ∃ y, P.IsFeasible ξ y)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    ConvexOn ℝ S P.recourseVal := by
  let C : Set ((Fin n → ℝ) × (Fin n₂ → ℝ)) := {p | P.IsFeasible p.1 p.2}
  let f : (Fin n → ℝ) × (Fin n₂ → ℝ) → ℝ := fun p ↦ P.q ⬝ᵥ p.2
  have hC : Convex ℝ C := P.convex_jointFeasibleSet
  have hf : ConvexOn ℝ C f := ⟨hC, fun p₁ _ p₂ _ a b _ _ _ ↦ by
    simp [f, dotProduct_add, dotProduct_smul, smul_eq_mul]⟩
  have hBdd : ∀ ξ ∈ Prod.fst '' C, BddBelow ((fun y ↦ f (ξ, y)) '' {y | (ξ, y) ∈ C}) :=
    fun ξ _ ↦ P.bddBelow_of_dualFeasible hD ξ
  have hInf : ConvexOn ℝ (Prod.fst '' C) (Optimization.infimalValue C f) :=
    Optimization.convexOn_infimalValue hC hf hBdd
  have hSub : S ⊆ Prod.fst '' C := fun ξ hξ ↦
    let ⟨y, hy⟩ := hP ξ hξ; ⟨(ξ, y), hy, rfl⟩
  refine ⟨hS, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  rw [P.recourseVal_eq_infimalValue, P.recourseVal_eq_infimalValue,
    P.recourseVal_eq_infimalValue]
  exact hInf.2 (hSub hξ₁) (hSub hξ₂) ha hb hab

end SecondStageRecourse

/-! ### 2. Product probability law and first-stage SP-DDRC -/

section FirstStageSPDDRC

/-- Product probability law `\prod_{i < n} f_i(\xi_i; x)` for mutually independent random
component capacities conditioned on first-stage decision `x`. -/
@[expose] def prodLaw {n K : ℕ} {X : Type*} (f : Fin n → Fin (K + 1) → X → ℝ)
    (x : X) (ξ : Fin n → Fin (K + 1)) : ℝ :=
  Optimization.prodProbWeights (fun i κ ↦ f i κ x) ξ

lemma prodLaw_def {n K : ℕ} {X : Type*} (f : Fin n → Fin (K + 1) → X → ℝ)
    (x : X) (ξ : Fin n → Fin (K + 1)) :
    prodLaw f x ξ = Optimization.prodProbWeights (fun i κ ↦ f i κ x) ξ := rfl

@[simp, grind =] lemma prodLaw_apply {n K : ℕ} {X : Type*} (f : Fin n → Fin (K + 1) → X → ℝ)
    (x : X) (ξ : Fin n → Fin (K + 1)) :
    prodLaw f x ξ = ∏ i : Fin n, f i (ξ i) x :=
  Optimization.prodProbWeights_apply (fun i κ ↦ f i κ x) ξ

/-- Nonnegativity of `prodLaw` when all marginal weights at `x` are nonnegative. -/
theorem prodLaw_nonneg {n K : ℕ} {X : Type*} {f : Fin n → Fin (K + 1) → X → ℝ} {x : X}
    (hf : ∀ i κ, 0 ≤ f i κ x) (ξ : Fin n → Fin (K + 1)) : 0 ≤ prodLaw f x ξ :=
  Optimization.prodProbWeights_nonneg hf ξ

/-- Normalization of `prodLaw` when each component marginal distribution at `x` sums to `1`. -/
theorem sum_prodLaw_eq_one {n K : ℕ} {X : Type*} {f : Fin n → Fin (K + 1) → X → ℝ} {x : X}
    (hf : ∀ i, ∑ κ : Fin (K + 1), f i κ x = 1) :
    ∑ ξ : Fin n → Fin (K + 1), prodLaw f x ξ = 1 :=
  Optimization.sum_prodProbWeights_eq_one hf

/-- `prodLaw f x` forms valid probability weights on the scenario grid when every component
marginal `κ ↦ f i κ x` forms probability weights. -/
theorem isProbWeights_prodLaw {n K : ℕ} {X : Type*} {f : Fin n → Fin (K + 1) → X → ℝ} {x : X}
    (hf : ∀ i, Optimization.IsProbWeights (fun κ ↦ f i κ x)) :
    Optimization.IsProbWeights (prodLaw f x) :=
  Optimization.isProbWeights_prodProbWeights hf

/-- First-stage SP-DDRC objective combining first-stage cost `c x` and expected recourse under
`prodLaw f x`. -/
@[expose] def firstStageObj {n K : ℕ} {X : Type*} (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) (x : X) : ℝ :=
  c x + ∑ ξ : Fin n → Fin (K + 1), prodLaw f x ξ * Θ (fun i ↦ (ξ i : ℝ))

lemma firstStageObj_def {n K : ℕ} {X : Type*} (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    firstStageObj c f Θ x =
      c x + ∑ ξ : Fin n → Fin (K + 1), prodLaw f x ξ * Θ (fun i ↦ (ξ i : ℝ)) := rfl

@[simp, grind =] lemma firstStageObj_apply {n K : ℕ} {X : Type*} (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    firstStageObj c f Θ x =
      c x + ∑ ξ : Fin n → Fin (K + 1), prodLaw f x ξ * Θ (fun i ↦ (ξ i : ℝ)) := rfl

/-- Bridge expressing `firstStageObj` as `Optimization.twoStageObjective`. -/
theorem firstStageObj_eq_twoStageObjective {n K : ℕ} {X : Type*} (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    firstStageObj c f Θ x =
      Optimization.twoStageObjective c (prodLaw f x) (fun ξ _ ↦ Θ (fun i ↦ (ξ i : ℝ))) x := by
  simp [firstStageObj_apply, Optimization.twoStageObjective_apply]

/-- Optimal value `\inf_{x \in S} \mathrm{firstStageObj}\;c\;f\;\Theta\;x` of the first-stage
SP-DDRC problem. -/
@[expose] noncomputable def firstStageOptVal {n K : ℕ} {X : Type*} (S : Set X) (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) : ℝ :=
  sInf (firstStageObj c f Θ '' S)

lemma firstStageOptVal_def {n K : ℕ} {X : Type*} (S : Set X) (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) :
    firstStageOptVal S c f Θ = sInf (firstStageObj c f Θ '' S) := rfl

@[simp, grind =] lemma firstStageOptVal_apply {n K : ℕ} {X : Type*} (S : Set X) (c : X → ℝ)
    (f : Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) :
    firstStageOptVal S c f Θ = sInf (firstStageObj c f Θ '' S) := rfl

/-- Any feasible first-stage decision `x ∈ S` upper-bounds `firstStageOptVal S c f Θ` when the
image is bounded below. -/
theorem firstStageOptVal_le {n K : ℕ} {X : Type*} {S : Set X} {c : X → ℝ}
    {f : Fin n → Fin (K + 1) → X → ℝ} {Θ : (Fin n → ℝ) → ℝ} {x : X}
    (hBdd : BddBelow (firstStageObj c f Θ '' S)) (hx : x ∈ S) :
    firstStageOptVal S c f Θ ≤ firstStageObj c f Θ x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

/-- Any uniform lower bound on `firstStageObj c f Θ` over nonempty `S` lower-bounds
`firstStageOptVal S c f Θ`. -/
theorem le_firstStageOptVal {n K : ℕ} {X : Type*} {S : Set X} {c : X → ℝ}
    {f : Fin n → Fin (K + 1) → X → ℝ} {Θ : (Fin n → ℝ) → ℝ} {δ : ℝ}
    (hNe : S.Nonempty) (hLe : ∀ x ∈ S, δ ≤ firstStageObj c f Θ x) :
    δ ≤ firstStageOptVal S c f Θ :=
  le_csInf (hNe.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hLe x hx)

end FirstStageSPDDRC

/-! ### 3. One-hot binary reformulation and deterministic equivalent -/

section OneHotAndMultiProgram

/-- One-hot binary constraint: each entry `x i l` belongs to `\{0, 1\}` and each component `i`
selects exactly one allocation level `l` (`\sum_l x_{i l} = 1`). -/
@[expose] def IsOneHotBinary {n L : ℕ} (x : Fin n → Fin (L + 1) → ℝ) : Prop :=
  (∀ i l, x i l = 0 ∨ x i l = 1) ∧ ∀ i, ∑ l : Fin (L + 1), x i l = 1

lemma isOneHotBinary_def {n L : ℕ} (x : Fin n → Fin (L + 1) → ℝ) :
    IsOneHotBinary x = ((∀ i l, x i l = 0 ∨ x i l = 1) ∧ ∀ i, ∑ l : Fin (L + 1), x i l = 1) :=
  rfl

@[simp, grind =] lemma isOneHotBinary_iff {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ} :
    IsOneHotBinary x ↔ (∀ i l, x i l = 0 ∨ x i l = 1) ∧ ∀ i, ∑ l : Fin (L + 1), x i l = 1 :=
  .rfl

/-- Every coordinate of a one-hot binary matrix is `0` or `1`. -/
theorem IsOneHotBinary.zero_or_one {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ}
    (hx : IsOneHotBinary x) (i : Fin n) (l : Fin (L + 1)) : x i l = 0 ∨ x i l = 1 := hx.1 i l

/-- Row sum of a one-hot binary matrix equals `1`. -/
theorem IsOneHotBinary.sum_eq_one {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ}
    (hx : IsOneHotBinary x) (i : Fin n) : ∑ l : Fin (L + 1), x i l = 1 := hx.2 i

/-- Every coordinate of a one-hot binary matrix is nonnegative. -/
theorem IsOneHotBinary.nonneg {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ}
    (hx : IsOneHotBinary x) (i : Fin n) (l : Fin (L + 1)) : 0 ≤ x i l := by
  rcases hx.zero_or_one i l with h | h <;> simp [h]

/-- Every coordinate of a one-hot binary matrix is at most `1`. -/
theorem IsOneHotBinary.le_one {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ}
    (hx : IsOneHotBinary x) (i : Fin n) (l : Fin (L + 1)) : x i l ≤ 1 := by
  rcases hx.zero_or_one i l with h | h <;> norm_num [h]

/-- Each component row of a one-hot binary matrix has a unique active allocation level `l` with
`x i l = 1`. -/
theorem IsOneHotBinary.existsUnique_eq_one {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ}
    (hx : IsOneHotBinary x) (i : Fin n) : ∃! l : Fin (L + 1), x i l = 1 := by
  have hex : ∃ l : Fin (L + 1), x i l = 1 := by
    by_contra hno
    have hzero : ∀ l : Fin (L + 1), x i l = 0 := fun l ↦
      (hx.zero_or_one i l).resolve_right fun h1 ↦ hno ⟨l, h1⟩
    have hsum := hx.sum_eq_one i
    simp [hzero] at hsum
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  by_contra hne
  have hle : x i l + x i l' ≤ ∑ k : Fin (L + 1), x i k := by
    have hsub : {l, l'} ⊆ (Finset.univ : Finset (Fin (L + 1))) := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hx.nonneg i k
    simpa [Finset.sum_pair (Ne.symm hne)] using hsum
  rw [hl, hl', hx.sum_eq_one i] at hle
  norm_num at hle

/-- Every discrete allocation vector `\ell : \mathrm{Fin}\, n \to \mathrm{Fin}\, (L + 1)` induces
a valid one-hot binary indicator matrix. -/
theorem isOneHotBinary_indicator {n L : ℕ} (ℓ : Fin n → Fin (L + 1)) :
    IsOneHotBinary (fun i l ↦ if l = ℓ i then 1 else 0) := by
  refine ⟨fun i l ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; split_ifs <;> simp
  · simp

/-- Canonical bijection between one-hot binary matrices and discrete component allocation vectors
`\mathrm{Fin}\, n \to \mathrm{Fin}\, (L + 1)`. -/
@[expose] noncomputable def oneHotEquiv (n L : ℕ) :
    {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x} ≃ (Fin n → Fin (L + 1)) where
  toFun x i := (x.2.existsUnique_eq_one i).choose
  invFun ℓ := ⟨fun i l ↦ if l = ℓ i then 1 else 0, isOneHotBinary_indicator ℓ⟩
  left_inv x := by
    ext i l
    dsimp only
    have hcho : x.1 i (x.2.existsUnique_eq_one i).choose = 1 :=
      (x.2.existsUnique_eq_one i).choose_spec.1
    split_ifs with h
    · rw [h, hcho]
    · exact Eq.symm ((x.2.zero_or_one i l).resolve_right fun h1 ↦ h
        ((x.2.existsUnique_eq_one i).choose_spec.2 l h1))
  right_inv ℓ := by
    funext i
    dsimp only
    have hcho : (if ((isOneHotBinary_indicator ℓ).existsUnique_eq_one i).choose = ℓ i
        then (1 : ℝ) else 0) = 1 :=
      ((isOneHotBinary_indicator ℓ).existsUnique_eq_one i).choose_spec.1
    split_ifs at hcho with h
    · exact h
    · norm_num at hcho

lemma oneHotEquiv_def (n L : ℕ) (x : {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x})
    (i : Fin n) :
    oneHotEquiv n L x i = (x.2.existsUnique_eq_one i).choose := rfl

@[simp, grind =] lemma oneHotEquiv_apply (n L : ℕ)
    (x : {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x}) (i : Fin n) :
    oneHotEquiv n L x i = (x.2.existsUnique_eq_one i).choose := rfl

@[simp, grind =] lemma oneHotEquiv_symm_apply (n L : ℕ) (ℓ : Fin n → Fin (L + 1))
    (i : Fin n) (l : Fin (L + 1)) :
    ((oneHotEquiv n L).symm ℓ).1 i l = if l = ℓ i then 1 else 0 := rfl

/-- The decoded allocation level `oneHotEquiv n L x i` satisfies `x.1 i (oneHotEquiv n L x i) = 1`.
-/
theorem oneHotEquiv_apply_eq_one {n L : ℕ}
    (x : {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x}) (i : Fin n) :
    x.1 i (oneHotEquiv n L x i) = 1 :=
  (x.2.existsUnique_eq_one i).choose_spec.1

/-- Characterization `oneHotEquiv n L x i = l ↔ x.1 i l = 1`. -/
theorem oneHotEquiv_eq_iff {n L : ℕ}
    (x : {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x}) (i : Fin n) (l : Fin (L + 1)) :
    oneHotEquiv n L x i = l ↔ x.1 i l = 1 := by
  constructor
  · rintro rfl; exact oneHotEquiv_apply_eq_one x i
  · intro hl; exact ((x.2.existsUnique_eq_one i).choose_spec.2 l hl).symm

/-- Finiteness of the set of one-hot binary matrices. -/
theorem finite_isOneHotBinary (n L : ℕ) :
    Finite {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x} :=
  Finite.of_equiv (Fin n → Fin (L + 1)) (oneHotEquiv n L).symm

/-- Evaluating a linear combination against a one-hot row selects the value at the decoded
allocation level. -/
theorem sum_mul_oneHot_eq {n L : ℕ} (g : Fin (L + 1) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) (i : Fin n) :
    ∑ l : Fin (L + 1), g l * x i l = g (oneHotEquiv n L ⟨x, hx⟩ i) := by
  let l₀ := oneHotEquiv n L ⟨x, hx⟩ i
  have hl₀ : x i l₀ = 1 := oneHotEquiv_apply_eq_one ⟨x, hx⟩ i
  rw [Finset.sum_eq_single l₀]
  · rw [hl₀, mul_one]
  · intro l _ hne
    have h0 : x i l = 0 := (hx.zero_or_one i l).resolve_right fun h1 ↦
      hne ((oneHotEquiv_eq_iff ⟨x, hx⟩ i l).mpr h1).symm
    rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ l₀) hmem

/-- Recovering the integer allocation level `\tilde{x}_i = \sum_\ell \ell x_{i \ell}` from a
one-hot binary matrix. -/
theorem sum_mul_oneHot_eq_coe {n L : ℕ} {x : Fin n → Fin (L + 1) → ℝ}
    (hx : IsOneHotBinary x) (i : Fin n) :
    ∑ l : Fin (L + 1), (l : ℝ) * x i l = (oneHotEquiv n L ⟨x, hx⟩ i : ℝ) :=
  sum_mul_oneHot_eq (fun l ↦ (l : ℝ)) hx i

/-- Marginal probability `\sum_{\ell = 0}^L f_i(\kappa; \ell) x_{i \ell}` of component `i`
attaining capacity state `\kappa` under allocation matrix `x`. -/
@[expose] def discreteMarginalProb {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (i : Fin n) (κ : Fin (K + 1)) : ℝ :=
  ∑ l : Fin (L + 1), f i κ l * x i l

lemma discreteMarginalProb_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (i : Fin n) (κ : Fin (K + 1)) :
    discreteMarginalProb f x i κ = ∑ l : Fin (L + 1), f i κ l * x i l := rfl

@[simp, grind =] lemma discreteMarginalProb_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (i : Fin n) (κ : Fin (K + 1)) :
    discreteMarginalProb f x i κ = ∑ l : Fin (L + 1), f i κ l * x i l := rfl

/-- At a one-hot binary matrix `x`, `discreteMarginalProb f x i \kappa` evaluates `f i \kappa` at
the selected allocation level `oneHotEquiv n L \langle x, hx\rangle i`. -/
theorem discreteMarginalProb_eq_of_isOneHot {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) (i : Fin n) (κ : Fin (K + 1)) :
    discreteMarginalProb f x i κ = f i κ (oneHotEquiv n L ⟨x, hx⟩ i) :=
  sum_mul_oneHot_eq (f i κ) hx i

/-- For any simplex-normalized row weights `x i`, `discreteMarginalProb f x i` forms valid
probability weights whenever each `f i \cdot l` does. -/
theorem isProbWeights_discreteMarginalProb_of_simplex {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    {x : Fin n → Fin (L + 1) → ℝ} (hx0 : ∀ i l, 0 ≤ x i l)
    (hx1 : ∀ i, ∑ l : Fin (L + 1), x i l = 1) (i : Fin n) :
    Optimization.IsProbWeights (discreteMarginalProb f x i) := by
  refine ⟨fun κ ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg ((hf i l).nonneg κ) (hx0 i l), ?_⟩
  simp only [discreteMarginalProb_apply]
  rw [Finset.sum_comm]
  calc ∑ l : Fin (L + 1), ∑ κ : Fin (K + 1), f i κ l * x i l
      = ∑ l : Fin (L + 1), (∑ κ : Fin (K + 1), f i κ l) * x i l :=
        Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]
    _ = ∑ l : Fin (L + 1), x i l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [(hf i l).sum_eq_one, one_mul]
    _ = 1 := hx1 i

/-- For any one-hot binary matrix `x`, `discreteMarginalProb f x i` forms valid probability weights
whenever each `f i \cdot l` does. -/
theorem isProbWeights_discreteMarginalProb {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) (i : Fin n) :
    Optimization.IsProbWeights (discreteMarginalProb f x i) :=
  isProbWeights_discreteMarginalProb_of_simplex hf hx.nonneg hx.sum_eq_one i

/-- Multilinear scenario probability `\prod_i \sum_\ell f_i(\xi_i; \ell) x_{i \ell}` in the
one-hot binary formulation. -/
@[expose] def discreteProdLaw {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (ξ : Fin n → Fin (K + 1)) : ℝ :=
  ∏ i : Fin n, discreteMarginalProb f x i (ξ i)

lemma discreteProdLaw_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (ξ : Fin n → Fin (K + 1)) :
    discreteProdLaw f x ξ = ∏ i : Fin n, discreteMarginalProb f x i (ξ i) := rfl

@[simp, grind =] lemma discreteProdLaw_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (ξ : Fin n → Fin (K + 1)) :
    discreteProdLaw f x ξ = ∏ i : Fin n, discreteMarginalProb f x i (ξ i) := rfl

/-- Nonnegativity of `discreteProdLaw` when all marginal weights are nonnegative. -/
theorem discreteProdLaw_nonneg {n K L : ℕ} {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ i κ, 0 ≤ discreteMarginalProb f x i κ) (ξ : Fin n → Fin (K + 1)) :
    0 ≤ discreteProdLaw f x ξ :=
  Finset.prod_nonneg fun i _ ↦ hm i (ξ i)

/-- `discreteProdLaw f x` forms valid probability weights on scenarios whenever each marginal
`discreteMarginalProb f x i` does. -/
theorem isProbWeights_discreteProdLaw {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x) :
    Optimization.IsProbWeights (discreteProdLaw f x) :=
  Optimization.isProbWeights_prodProbWeights (isProbWeights_discreteMarginalProb hf hx)

/-- Exact equality between the multilinear probability `discreteProdLaw f x \xi` and `prodLaw` at
the decoded allocation vector `oneHotEquiv n L \langle x, hx\rangle`. -/
theorem discreteProdLaw_eq_prodLaw_of_isOneHot {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) (ξ : Fin n → Fin (K + 1)) :
    discreteProdLaw f x ξ =
      prodLaw (fun i κ (ℓ : Fin n → Fin (L + 1)) ↦ f i κ (ℓ i))
        (oneHotEquiv n L ⟨x, hx⟩) ξ := by
  simp only [discreteProdLaw_apply, prodLaw_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact discreteMarginalProb_eq_of_isOneHot f hx i (ξ i)

/-- Exact equality between `discreteProdLaw` and `prodLaw` evaluated at the recovered real
allocation vector `\tilde{x}_i = \sum_\ell \ell x_{i\ell}` when each component law `g_i` depends
only on component `i`. -/
theorem discreteProdLaw_eq_prodLaw_real_of_isOneHot {n K L : ℕ}
    (g : Fin n → Fin (K + 1) → (Fin n → ℝ) → ℝ)
    (hlocal : ∀ i κ x₁ x₂, x₁ i = x₂ i → g i κ x₁ = g i κ x₂)
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) (ξ : Fin n → Fin (K + 1)) :
    discreteProdLaw (fun i κ l ↦ g i κ (fun _ ↦ (l : ℝ))) x ξ =
      prodLaw g (fun i ↦ ∑ l : Fin (L + 1), (l : ℝ) * x i l) ξ := by
  simp only [discreteProdLaw_apply, prodLaw_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [discreteMarginalProb_eq_of_isOneHot (fun i κ l ↦ g i κ (fun _ ↦ (l : ℝ))) hx i (ξ i)]
  refine hlocal i (ξ i) _ _ ?_
  exact (sum_mul_oneHot_eq_coe hx i).symm

/-- Joint feasibility in the deterministic-equivalent multilinear program: `x \in X` and `y \xi`
is recourse-feasible for every scenario `\xi`. -/
@[expose] def multiProgramFeasible {m n n₂ K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (P : RecourseLP m n n₂) (x : Fin n → Fin (L + 1) → ℝ)
    (y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ) : Prop :=
  x ∈ X ∧ ∀ ξ : Fin n → Fin (K + 1), P.IsFeasible (fun i ↦ (ξ i : ℝ)) (y ξ)

lemma multiProgramFeasible_def {m n n₂ K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (P : RecourseLP m n n₂) (x : Fin n → Fin (L + 1) → ℝ)
    (y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ) :
    multiProgramFeasible X P x y =
      (x ∈ X ∧ ∀ ξ : Fin n → Fin (K + 1), P.IsFeasible (fun i ↦ (ξ i : ℝ)) (y ξ)) := rfl

@[simp, grind =] lemma multiProgramFeasible_iff {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} {P : RecourseLP m n n₂}
    {x : Fin n → Fin (L + 1) → ℝ} {y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ} :
    multiProgramFeasible X P x y ↔
      x ∈ X ∧ ∀ ξ : Fin n → Fin (K + 1), P.IsFeasible (fun i ↦ (ξ i : ℝ)) (y ξ) := .rfl

/-- First-stage feasibility of a deterministic-equivalent solution `(x, y)`. -/
theorem multiProgramFeasible_mem {m n n₂ K L : ℕ} {X : Set (Fin n → Fin (L + 1) → ℝ)}
    {P : RecourseLP m n n₂} {x : Fin n → Fin (L + 1) → ℝ}
    {y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ} (h : multiProgramFeasible X P x y) :
    x ∈ X := h.1

/-- Per-scenario second-stage feasibility of a deterministic-equivalent solution `(x, y)`. -/
theorem multiProgramFeasible_recourse {m n n₂ K L : ℕ} {X : Set (Fin n → Fin (L + 1) → ℝ)}
    {P : RecourseLP m n n₂} {x : Fin n → Fin (L + 1) → ℝ}
    {y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ} (h : multiProgramFeasible X P x y)
    (ξ : Fin n → Fin (K + 1)) : P.IsFeasible (fun i ↦ (ξ i : ℝ)) (y ξ) := h.2 ξ

/-- Objective function `c x + \sum_\xi \mathrm{discreteProdLaw}\;f\;x\;\xi \cdot (q^\top y^\xi)`
of the deterministic-equivalent multilinear program. -/
@[expose] def multiProgramObj {n n₂ K L : ℕ}
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (q : Fin n₂ → ℝ) (x : Fin n → Fin (L + 1) → ℝ)
    (y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ) : ℝ :=
  c x + ∑ ξ : Fin n → Fin (K + 1), discreteProdLaw f x ξ * (q ⬝ᵥ y ξ)

lemma multiProgramObj_def {n n₂ K L : ℕ}
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (q : Fin n₂ → ℝ) (x : Fin n → Fin (L + 1) → ℝ)
    (y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ) :
    multiProgramObj c f q x y =
      c x + ∑ ξ : Fin n → Fin (K + 1), discreteProdLaw f x ξ * (q ⬝ᵥ y ξ) := rfl

@[simp, grind =] lemma multiProgramObj_apply {n n₂ K L : ℕ}
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (q : Fin n₂ → ℝ) (x : Fin n → Fin (L + 1) → ℝ)
    (y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ) :
    multiProgramObj c f q x y =
      c x + ∑ ξ : Fin n → Fin (K + 1), discreteProdLaw f x ξ * (q ⬝ᵥ y ξ) := rfl

/-- Optimal value of the deterministic-equivalent multilinear program. -/
@[expose] noncomputable def multiProgramOptVal {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ))
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (P : RecourseLP m n n₂) : ℝ :=
  sInf {v : ℝ | ∃ x y, multiProgramFeasible X P x y ∧ v = multiProgramObj c f P.q x y}

lemma multiProgramOptVal_def {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ))
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (P : RecourseLP m n n₂) :
    multiProgramOptVal X c f P =
      sInf {v : ℝ | ∃ x y, multiProgramFeasible X P x y ∧ v = multiProgramObj c f P.q x y} := rfl

@[simp, grind =] lemma multiProgramOptVal_apply {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ))
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (P : RecourseLP m n n₂) :
    multiProgramOptVal X c f P =
      sInf {v : ℝ | ∃ x y, multiProgramFeasible X P x y ∧ v = multiProgramObj c f P.q x y} := rfl

/-- Lower bound comparing the two-stage first-stage objective to `multiProgramObj` for any
scenario-feasible recourse family `y` under nonnegative marginal probabilities and dual
feasibility. -/
theorem firstStageObj_le_multiProgramObj {m n n₂ K L : ℕ}
    {c : (Fin n → Fin (L + 1) → ℝ) → ℝ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {P : RecourseLP m n n₂}
    {x : Fin n → Fin (L + 1) → ℝ} {y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ}
    (hm : ∀ i κ, 0 ≤ discreteMarginalProb f x i κ)
    (hy : ∀ ξ : Fin n → Fin (K + 1), P.IsFeasible (fun i ↦ (ξ i : ℝ)) (y ξ))
    (hD : ∃ α β, P.IsDualFeasible α β) :
    firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal x ≤
      multiProgramObj c f P.q x y := by
  simp only [firstStageObj_apply, prodLaw_apply, multiProgramObj_apply, discreteProdLaw_apply]
  refine add_le_add_right (Finset.sum_le_sum fun ξ _ ↦ ?_) (c x)
  have hp : 0 ≤ ∏ i : Fin n, discreteMarginalProb f x i (ξ i) :=
    discreteProdLaw_nonneg hm ξ
  have hrec : P.recourseVal (fun i ↦ (ξ i : ℝ)) ≤ P.q ⬝ᵥ y ξ :=
    P.recourseVal_le (P.bddBelow_of_dualFeasible hD _) (hy ξ)
  exact mul_le_mul_of_nonneg_left hrec hp

/-- Pointwise objective equivalence: when `y \xi` is primal optimal for every scenario `\xi`,
`multiProgramObj` equals `firstStageObj` with `discreteMarginalProb`. -/
theorem multiProgramObj_eq_firstStageObj {m n n₂ K L : ℕ}
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (x : Fin n → Fin (L + 1) → ℝ) {y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ}
    (hopt : ∀ ξ : Fin n → Fin (K + 1), P.IsPrimalOptimal (fun i ↦ (ξ i : ℝ)) (y ξ)) :
    multiProgramObj c f P.q x y =
      firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal x := by
  simp only [multiProgramObj_apply, discreteProdLaw_apply, firstStageObj_apply, prodLaw_apply]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [(hopt ξ).dotProduct_eq_recourseVal]

/-- Pointwise objective equivalence for a one-hot binary matrix `x`, identifying
`multiProgramObj` with `firstStageObj` at the decoded allocation `oneHotEquiv n L ⟨x, hx⟩`. -/
theorem multiProgramObj_eq_firstStageObj_of_isOneHot {m n n₂ K L : ℕ}
    {c : (Fin n → Fin (L + 1) → ℝ) → ℝ} {c' : (Fin n → Fin (L + 1)) → ℝ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x)
    (hc : c x = c' (oneHotEquiv n L ⟨x, hx⟩))
    {y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ}
    (hopt : ∀ ξ : Fin n → Fin (K + 1), P.IsPrimalOptimal (fun i ↦ (ξ i : ℝ)) (y ξ)) :
    multiProgramObj c f P.q x y =
      firstStageObj c' (fun i κ (ℓ : Fin n → Fin (L + 1)) ↦ f i κ (ℓ i))
        P.recourseVal (oneHotEquiv n L ⟨x, hx⟩) := by
  rw [multiProgramObj_eq_firstStageObj c f P x hopt]
  simp only [firstStageObj_apply, prodLaw_apply, hc]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1
  exact discreteProdLaw_eq_prodLaw_of_isOneHot f hx ξ

/-- Optimal value equivalence between the deterministic-equivalent multilinear program and the
two-stage SP-DDRC problem when every scenario is primal feasible and a dual-feasible point
exists. -/
theorem multiProgramOptVal_eq_firstStageOptVal {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)}
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (hm : ∀ x ∈ X, ∀ i κ, 0 ≤ discreteMarginalProb f x i κ)
    (hBdd : BddBelow (firstStageObj c
      (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal '' X))
    (hP : ∀ ξ : Fin n → Fin (K + 1), ∃ y₀, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    multiProgramOptVal X c f P =
      firstStageOptVal X c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal := by
  classical
  have hopt_exists : ∃ y : (Fin n → Fin (K + 1)) → Fin n₂ → ℝ,
      ∀ ξ, P.IsPrimalOptimal (fun i ↦ (ξ i : ℝ)) (y ξ) := by
    refine ⟨fun ξ ↦ (P.exists_primalOptimal_and_dualOptimal_recourse (hP ξ) hD).choose, fun ξ ↦ ?_⟩
    exact (P.exists_primalOptimal_and_dualOptimal_recourse
      (hP ξ) hD).choose_spec.choose_spec.choose_spec.1
  obtain ⟨yOpt, hyOpt⟩ := hopt_exists
  let A : Set ℝ :=
    {v : ℝ | ∃ x y, multiProgramFeasible X P x y ∧ v = multiProgramObj c f P.q x y}
  let B : Set ℝ :=
    firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal '' X
  change sInf A = sInf B
  have hBA : B ⊆ A := by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨x, yOpt, ⟨hx, fun ξ ↦ (hyOpt ξ).isFeasible⟩,
      (multiProgramObj_eq_firstStageObj c f P x hyOpt).symm⟩
  have hAB : ∀ v ∈ A, ∃ b ∈ B, b ≤ v := by
    rintro v ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal x,
      ⟨x, hx, rfl⟩, firstStageObj_le_multiProgramObj (hm x hx) hy hD⟩
  rcases Set.eq_empty_or_nonempty X with rfl | hXne
  · have hAempty : A = ∅ := by
      ext v; simp [A, multiProgramFeasible_iff]
    have hBempty : B = ∅ := by simp [B]
    rw [hAempty, hBempty]
  · have hBne : B.Nonempty := hXne.image _
    have hAbdd : BddBelow A := by
      obtain ⟨δ, hδ⟩ := hBdd
      refine ⟨δ, fun v hv ↦ ?_⟩
      obtain ⟨b, hb, hbv⟩ := hAB v hv
      exact (hδ hb).trans hbv
    refine le_antisymm (csInf_le_csInf hAbdd hBne hBA) (le_csInf (hBne.mono hBA) fun v hv ↦ ?_)
    obtain ⟨b, hb, hbv⟩ := hAB v hv
    exact (csInf_le hBdd hb).trans hbv

/-- Optimal value equivalence over one-hot binary matrices, matching the discrete first-stage
problem over allocation vectors `\ell : \mathrm{Fin}\, n \to \mathrm{Fin}\, (L + 1)`. -/
theorem multiProgramOptVal_eq_firstStageOptVal_alloc {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} {S : Set (Fin n → Fin (L + 1))}
    {c : (Fin n → Fin (L + 1) → ℝ) → ℝ} {c' : (Fin n → Fin (L + 1)) → ℝ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (hX : ∀ x ∈ X, IsOneHotBinary x)
    (hS : ∀ ℓ, ℓ ∈ S ↔ ((oneHotEquiv n L).symm ℓ).1 ∈ X)
    (hc : ∀ x, (hx : IsOneHotBinary x) → x ∈ X → c x = c' (oneHotEquiv n L ⟨x, hx⟩))
    (hf : ∀ i κ l, 0 ≤ f i κ l)
    (hP : ∀ ξ : Fin n → Fin (K + 1), ∃ y₀, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    multiProgramOptVal X c f P =
      firstStageOptVal S c' (fun i κ (ℓ : Fin n → Fin (L + 1)) ↦ f i κ (ℓ i)) P.recourseVal := by
  have hm : ∀ x ∈ X, ∀ i κ, 0 ≤ discreteMarginalProb f x i κ := fun x hx i κ ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf i κ l) ((hX x hx).nonneg i l)
  have hBdd : BddBelow (firstStageObj c
      (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal '' X) := by
    have : Finite {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x} := finite_isOneHotBinary n L
    have hSub : X ⊆ Subtype.val '' (Set.univ :
        Set {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x}) :=
      fun x hx ↦ ⟨⟨x, hX x hx⟩, Set.mem_univ _, rfl⟩
    exact ((Set.finite_univ.image Subtype.val |>.subset hSub).image _).bddBelow
  rw [multiProgramOptVal_eq_firstStageOptVal c f P hm hBdd hP hD]
  have hImg :
      firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal '' X =
        firstStageObj c' (fun i κ (ℓ : Fin n → Fin (L + 1)) ↦ f i κ (ℓ i)) P.recourseVal '' S := by
    ext v
    constructor
    · rintro ⟨x, hxX, rfl⟩
      have hx1 : IsOneHotBinary x := hX x hxX
      let ℓ := oneHotEquiv n L ⟨x, hx1⟩
      have hℓS : ℓ ∈ S := (hS ℓ).mpr (by
        change ((oneHotEquiv n L).symm (oneHotEquiv n L ⟨x, hx1⟩)).1 ∈ X
        rwa [Equiv.symm_apply_apply])
      refine ⟨ℓ, hℓS, ?_⟩
      simp only [firstStageObj_apply, prodLaw_apply, hc x hx1 hxX]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      congr 1
      exact (discreteProdLaw_eq_prodLaw_of_isOneHot f hx1 ξ).symm
    · rintro ⟨ℓ, hℓS, rfl⟩
      let x := ((oneHotEquiv n L).symm ℓ).1
      have hx1 : IsOneHotBinary x := ((oneHotEquiv n L).symm ℓ).2
      have hxX : x ∈ X := (hS ℓ).mp hℓS
      refine ⟨x, hxX, ?_⟩
      have hEqℓ : oneHotEquiv n L ⟨x, hx1⟩ = ℓ := (oneHotEquiv n L).apply_symm_apply ℓ
      simp only [firstStageObj_apply, prodLaw_apply, hc x hx1 hxX, hEqℓ]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      congr 1
      have h := discreteProdLaw_eq_prodLaw_of_isOneHot f hx1 ξ
      rw [hEqℓ] at h
      exact h
  rw [firstStageOptVal_apply, firstStageOptVal_apply, hImg]

end OneHotAndMultiProgram

/-! ### 4. Conditional independence extension -/

section ConditionalIndependence

/-- Mixture probability law `\sum_{\gamma \in \Gamma} p(\gamma) \prod_i f_i(\xi_i; x, \gamma)`
when component capacities are mutually independent conditional on an exogenous random variable
`\gamma \in \Gamma`. -/
@[expose] def condIndepLaw {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (x : X) (ξ : Fin n → Fin (K + 1)) : ℝ :=
  ∑ γ : Γ, pGamma γ * prodLaw (fCond γ) x ξ

lemma condIndepLaw_def {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (x : X) (ξ : Fin n → Fin (K + 1)) :
    condIndepLaw pGamma fCond x ξ = ∑ γ : Γ, pGamma γ * prodLaw (fCond γ) x ξ := rfl

@[simp, grind =] lemma condIndepLaw_apply {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (x : X) (ξ : Fin n → Fin (K + 1)) :
    condIndepLaw pGamma fCond x ξ = ∑ γ : Γ, pGamma γ * prodLaw (fCond γ) x ξ := rfl

/-- The conditional-independence mixture law `condIndepLaw pGamma fCond x` forms valid probability
weights when `pGamma` and all conditional marginals `fCond \gamma i \cdot x` are probability
weights. -/
theorem isProbWeights_condIndepLaw {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    {pGamma : Γ → ℝ} {fCond : Γ → Fin n → Fin (K + 1) → X → ℝ} {x : X}
    (hp : Optimization.IsProbWeights pGamma)
    (hf : ∀ γ i, Optimization.IsProbWeights (fun κ ↦ fCond γ i κ x)) :
    Optimization.IsProbWeights (condIndepLaw pGamma fCond x) := by
  refine ⟨fun ξ ↦ Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (hp.nonneg γ) ((isProbWeights_prodLaw (hf γ)).nonneg ξ), ?_⟩
  simp only [condIndepLaw_apply]
  rw [Finset.sum_comm]
  calc ∑ γ : Γ, ∑ ξ : Fin n → Fin (K + 1), pGamma γ * prodLaw (fCond γ) x ξ
      = ∑ γ : Γ, pGamma γ * ∑ ξ : Fin n → Fin (K + 1), prodLaw (fCond γ) x ξ :=
        Finset.sum_congr rfl fun γ _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ γ : Γ, pGamma γ := Finset.sum_congr rfl fun γ _ ↦ by
        rw [(isProbWeights_prodLaw (hf γ)).sum_eq_one, mul_one]
    _ = 1 := hp.sum_eq_one

/-- Conditional-independence first-stage SP-DDRC objective
`c x + \sum_{\gamma \in \Gamma} p(\gamma) \sum_\xi \mathbb{P}[\xi \mid x, \gamma]\,\Theta(\xi)`.
-/
@[expose] def condIndepFirstStageObj {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (c : X → ℝ) (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : X) : ℝ :=
  c x + ∑ γ : Γ, pGamma γ *
    ∑ ξ : Fin n → Fin (K + 1), prodLaw (fCond γ) x ξ * Θ (fun i ↦ (ξ i : ℝ))

lemma condIndepFirstStageObj_def {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (c : X → ℝ) (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    condIndepFirstStageObj c pGamma fCond Θ x =
      c x + ∑ γ : Γ, pGamma γ *
        ∑ ξ : Fin n → Fin (K + 1), prodLaw (fCond γ) x ξ * Θ (fun i ↦ (ξ i : ℝ)) := rfl

@[simp, grind =] lemma condIndepFirstStageObj_apply {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (c : X → ℝ) (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    condIndepFirstStageObj c pGamma fCond Θ x =
      c x + ∑ γ : Γ, pGamma γ *
        ∑ ξ : Fin n → Fin (K + 1), prodLaw (fCond γ) x ξ * Θ (fun i ↦ (ξ i : ℝ)) := rfl

/-- When `pGamma` forms probability weights, `condIndepFirstStageObj` equals the `pGamma`-weighted
mixture of the conditional first-stage objectives `firstStageObj c (fCond \gamma) \Theta x`. -/
theorem condIndepFirstStageObj_eq_expectation {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (c : X → ℝ) {pGamma : Γ → ℝ} (hp : Optimization.IsProbWeights pGamma)
    (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ) (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    condIndepFirstStageObj c pGamma fCond Θ x =
      ∑ γ : Γ, pGamma γ * firstStageObj c (fCond γ) Θ x := by
  simp only [condIndepFirstStageObj_apply, firstStageObj_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Unconditional mixture representation of `condIndepFirstStageObj` via `condIndepLaw` and
`Optimization.twoStageObjective`. -/
theorem condIndepFirstStageObj_eq_firstStageObj_mixture {n K : ℕ} {X Γ : Type*} [Fintype Γ]
    (c : X → ℝ) (pGamma : Γ → ℝ) (fCond : Γ → Fin n → Fin (K + 1) → X → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : X) :
    condIndepFirstStageObj c pGamma fCond Θ x =
      Optimization.twoStageObjective c (condIndepLaw pGamma fCond x)
        (fun ξ _ ↦ Θ (fun i ↦ (ξ i : ℝ))) x := by
  simp only [condIndepFirstStageObj_apply, Optimization.twoStageObjective_apply,
    condIndepLaw_apply, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  ring

end ConditionalIndependence

/-! ### 5. Non-degenerate intended-domain witness -/

section Witness

/-- Non-degenerate intended-domain instantiation (`n = 2, n₂ = 3, m = 1, K = 1, L = 1`):
a recourse LP with equality constraint `y₀ + y₁ + y₂ = 1`, cost `q = (0, 1, 3)`, and unit
capacities `u = (1, 1)` is primal feasible across all `\xi \in \mathrm{supportBox}\;2\;1` and
dual feasible, yielding a convex recourse function with `P.recourseVal 0 = 3` and
`P.recourseVal 1 = 0`, paired with faithful one-hot decoding of the non-constant allocation
`\ell = ![0, 1]`. -/
theorem exists_nontrivial_recourseLP_and_oneHot :
    ∃ (P : RecourseLP 1 2 3) (α : Fin 1 → ℝ) (β : Fin 2 → ℝ)
      (x : Fin 2 → Fin 2 → ℝ) (hx : IsOneHotBinary x),
      (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y) ∧
      P.IsDualFeasible α β ∧
      ConvexOn ℝ (Optimization.supportBox 2 1) P.recourseVal ∧
      P.recourseVal (fun _ ↦ 0) = 3 ∧
      P.recourseVal (fun _ ↦ 1) = 0 ∧
      oneHotEquiv 2 1 ⟨x, hx⟩ = ![0, 1] ∧
      x 0 ≠ x 1 := by
  let P : RecourseLP 1 2 3 :=
    { hn := by decide
      q := ![0, 1, 3]
      W := Matrix.of fun _ _ ↦ 1
      b := fun _ ↦ 1
      u := fun _ ↦ 1 }
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let β : Fin 2 → ℝ := fun _ ↦ 0
  let ℓ : Fin 2 → Fin 2 := ![0, 1]
  let x : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ℓ).1
  have hx : IsOneHotBinary x := ((oneHotEquiv 2 1).symm ℓ).2
  have hP : ∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y := by
    intro ξ hξ
    refine ⟨![0, 0, 1], funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases r
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have h0 : 0 ≤ ξ i := (hξ i).1
      fin_cases i <;> simpa [P] using h0
    · fin_cases j <;> norm_num
  have hD : P.IsDualFeasible α β := by
    refine ⟨fun _ ↦ le_rfl, fun j ↦ ?_⟩
    fin_cases j <;> simp [P, α, β, Matrix.mulVec, dotProduct]
  have hConv : ConvexOn ℝ (Optimization.supportBox 2 1) P.recourseVal :=
    P.convexOn_recourseVal_of_dualFeasible (Optimization.convex_supportBox 2 1) hP ⟨α, β, hD⟩
  have hVal0 : P.recourseVal (fun _ ↦ 0) = 3 := by
    have hFeas0 : P.IsFeasible (fun _ ↦ 0) ![0, 0, 1] := by
      refine ⟨funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases r; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · fin_cases i <;> norm_num [P]
      · fin_cases j <;> norm_num
    have hOpt0 : P.IsPrimalOptimal (fun _ ↦ 0) ![0, 0, 1] := by
      refine ⟨hFeas0, fun y' hy' ↦ ?_⟩
      have hsum : y' 0 + y' 1 + y' 2 = 1 := by
        simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using
          congrFun hy'.mulVec_eq 0
      have hy0 : y' 0 = 0 := le_antisymm (by simpa [P] using hy'.cap_le 0) (hy'.nonneg 0)
      have hy1 : y' 1 = 0 := le_antisymm (by simpa [P] using hy'.cap_le 1) (hy'.nonneg 1)
      have hy2 : y' 2 = 1 := by linarith
      simp [P, dotProduct, Fin.sum_univ_three, hy0, hy1, hy2]
    exact hOpt0.dotProduct_eq_recourseVal.symm.trans (by
      simp [P, dotProduct, Fin.sum_univ_three])
  have hVal1 : P.recourseVal (fun _ ↦ 1) = 0 := by
    have hFeas1 : P.IsFeasible (fun _ ↦ 1) ![1, 0, 0] := by
      refine ⟨funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases r; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · fin_cases i <;> norm_num [P]
      · fin_cases j <;> norm_num
    have hOpt1 : P.IsPrimalOptimal (fun _ ↦ 1) ![1, 0, 0] := by
      refine ⟨hFeas1, fun y' hy' ↦ ?_⟩
      have h0 := hy'.nonneg 0
      have h1 := hy'.nonneg 1
      have h2 := hy'.nonneg 2
      simp only [P, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    exact hOpt1.dotProduct_eq_recourseVal.symm.trans (by
      simp [P, dotProduct, Fin.sum_univ_three])
  have hDec : oneHotEquiv 2 1 ⟨x, hx⟩ = ![0, 1] :=
    (oneHotEquiv 2 1).apply_symm_apply ℓ
  have hNe : x 0 ≠ x 1 := by
    intro heq
    have h00 := congrFun heq 0
    dsimp only [x] at h00
    rw [oneHotEquiv_symm_apply, oneHotEquiv_symm_apply] at h00
    simp [ℓ] at h00
  exact ⟨P, α, β, x, hx, hP, hD, hConv, hVal0, hVal1, hDec, hNe⟩

end Witness

end Papers.arxiv_2409_08403
