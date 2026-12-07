module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Timm Oertel, Dieter
   Weninger, "Exact Decomposition Branching exploiting Lattice Structures", arXiv:2410.22147,
   https://arxiv.org/abs/2410.22147. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22147.Defs

import PaperLib.Optimization.LinearProgramming.PolyhedralVertex
import PaperLib.Optimization.IntegerProgramming.MilpRepresentable

/-!
# Enhancement of Decomposition Branching (`arXiv:2410.22147v1`, §§4.1–4.2)

This module formalizes the row-linking block-decomposed mixed-integer linear optimization model
and the initial and $\Delta$-regularity-enhanced Decomposition Branching rules of Halbig, Oertel,
and Weninger (`arXiv:2410.22147v1`, Sections 4.1 and 4.2):

- **Row-linking `k`-block decomposition (`eq:DB:orig`, `eq:DB:reform`)**:
  `DecomposedMIP k n ℓ m mRow`, canonical embedding `DecomposedMIP.toMixedIntegerProblem` into
  `MixedIntegerProblem`, equivalence of feasible sets and optimal solutions, and equivalence with
  the auxiliary linking-allocation reformulation `DecomposedMIP.reformFeasibleSet` (`p_q`).
- **Branching subproblems (`eq:DB:subproblem`) & optimality pruning**:
  `DecomposedMIP.subproblemFeasibleSet`, integrality pruning when `y^{LP}` is integral, self-
  feasibility of integral blocks in their branching subproblems, and global optimality pruning
  when every block's subproblem achieves its LP objective value.
- **Initial strict branching disjunction (`eq:branchingrule:orig`) & `ε`-reformulation
  (`eq:epsreform`)**: `DecomposedMIP.OrigBranchDisj`,
  `DecomposedMIP.InfeasibleSubproblemBranchDisj`, `DecomposedMIP.EpsBranchDisj`,
  validity on MIP-feasible points, and LP-cutoff property.
- **Lattice-aligned optimal solutions & rounded DB cuts (`lemma:optsol`, `lemma:rounding:ineq`,
  `eq:branchingrule:DB`, `eq:branchingrule:DB:obj`)**: fiber-vertex rounding into `1/Δ ℤ^{n+ℓ}`,
  existence of optimal solutions in `1/Δ ℤ^{n+ℓ}` under `Δ`-regularity, split-cut rounding of
  non-strict and strict inequalities on `1/Δ ℤ^{n+ℓ}`, and validity of rounded `Δ`DB branching.

## Main declarations

- `Papers.arxiv_2410_22147.DecomposedMIP`,
  `Papers.arxiv_2410_22147.DecomposedMIP.toMixedIntegerProblem`,
  `Papers.arxiv_2410_22147.DecomposedMIP.reformFeasibleSet`: `k`-block row-linking MIP and
  reformulations.
- `Papers.arxiv_2410_22147.DecomposedMIP.subproblemFeasibleSet`,
  `Papers.arxiv_2410_22147.DecomposedMIP.isOptimal_of_subproblem_objectives_le`: branching
  subproblems and optimality pruning.
- `Papers.arxiv_2410_22147.DecomposedMIP.OrigBranchDisj`,
  `Papers.arxiv_2410_22147.DecomposedMIP.origBranchDisj_of_block_feasible`,
  `Papers.arxiv_2410_22147.DecomposedMIP.not_origBranchDisj_self`: initial DB branching
  validity and LP cutoff.
- `Papers.arxiv_2410_22147.MixedIntegerProblem.exists_fiber_mem_scaledIntPoints_le`,
  `Papers.arxiv_2410_22147.MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints`: Lemma 4.2
  (`lemma:optsol`).
- `Papers.arxiv_2410_22147.scaledIntPoints_pair_dotProduct_ge_iff`,
  `Papers.arxiv_2410_22147.scaledIntPoints_pair_dotProduct_gt_iff`: Lemma 4.3
  (`lemma:rounding:ineq`).
- `Papers.arxiv_2410_22147.DecomposedMIP.RoundedDBBranchDisj`,
  `Papers.arxiv_2410_22147.DecomposedMIP.roundedDBBranchDisj_of_mem_scaledIntPoints`:
  rounded `Δ`DB inequalities `(eq:branchingrule:DB)` and `(eq:branchingrule:DB:obj)`.

## Source correspondence

Formalizes `section_decbranching.tex` (lines 1–112 and 285–371,
`arXiv:2410.22147v1`):

- Eq. (12) (`section_decbranching.tex:14-47`): `DecomposedMIP`,
  `DecomposedMIP.toMixedIntegerProblem`, `DecomposedMIP.lpRelaxation`,
  `DecomposedMIP.feasibleSet`, `DecomposedMIP.IsOptimal`.
- Eq. (13) (`section_decbranching.tex:54-62`): `DecomposedMIP.reformFeasibleSet`,
  `DecomposedMIP.mem_feasibleSet_iff_exists_reformFeasibleSet`,
  `DecomposedMIP.isOptimal_iff_exists_isReformOptimal`.
- Eq. (14) (`section_decbranching.tex:66-88`):
  `DecomposedMIP.subproblemFeasibleSet`, `DecomposedMIP.isOptimal_of_lpRelaxation_intPoints`,
  `DecomposedMIP.self_mem_subproblemFeasibleSet_of_intPoints`,
  `DecomposedMIP.isOptimal_of_subproblem_objectives_le`.
- Eqs. (15)–(16) (`section_decbranching.tex:94-111`):
  `DecomposedMIP.OrigBranchDisj`, `DecomposedMIP.InfeasibleSubproblemBranchDisj`,
  `DecomposedMIP.EpsBranchDisj`, `DecomposedMIP.int_blockRowVal_lt_iff_floor_sub_eps`,
  `DecomposedMIP.origBranchDisj_of_block_feasible`, `DecomposedMIP.not_origBranchDisj_self`.
- Lemma 4.2 (`section_decbranching.tex:293-313`):
  `MixedIntegerProblem.exists_fiber_mem_scaledIntPoints_le`,
  `MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints_of_isOptimal`,
  `MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints`.
- Lemma 4.3 (`section_decbranching.tex:321-350`):
  `scaledIntPoints_pair_dotProduct_ge_iff`, `scaledIntPoints_pair_dotProduct_gt_iff`.
- Eqs. (51)–(53) (`section_decbranching.tex:355-370`):
  `DecomposedMIP.blockRowVal_lt_iff_rounded_turned`, `DecomposedMIP.blockRowVal_lt_iff_rounded`,
  `DecomposedMIP.blockObjective_ge_iff_rounded`, `DecomposedMIP.RoundedDBBranchDisj`,
  `DecomposedMIP.roundedDBBranchDisj_of_mem_scaledIntPoints`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Section 4.1: Row-linking `k`-block decomposition `(eq:DB:orig)` and `(eq:DB:reform)` -/

/-- Row-linking `k`-block decomposed mixed-integer linear optimization problem `(eq:DB:orig)`:
`min ∑_{q ∈ [k]} (c_qᵀ x_q + d_qᵀ y_q)` subject to block constraints
`A_q x_q + B_q y_q ≥ g_q`, linking rows
`∑_{q ∈ [k]} A_q^{row} x_q + ∑_{q ∈ [k]} B_q^{row} y_q ≥ g^{row}`, and `x ≥ 0, y ≥ 0, y ∈ ℤ^ℓ`
(`section_decbranching.tex:11-47`). -/
structure DecomposedMIP (k : ℕ) (n ℓ m : Fin k → Type*) (mRow : Type*) where
  /-- Continuous variable objective vector `c_q ∈ ℤ^{n_q}` for block `q`. -/
  c : ∀ q, n q → ℤ
  /-- Integer variable objective vector `d_q ∈ ℤ^{ℓ_q}` for block `q`. -/
  d : ∀ q, ℓ q → ℤ
  /-- Block constraint matrix `A_q ∈ ℤ^{m_q × n_q}` on continuous variables. -/
  A : ∀ q, Matrix (m q) (n q) ℤ
  /-- Block constraint matrix `B_q ∈ ℤ^{m_q × ℓ_q}` on integer variables. -/
  B : ∀ q, Matrix (m q) (ℓ q) ℤ
  /-- Block right-hand side vector `g_q ∈ ℤ^{m_q}`. -/
  g : ∀ q, m q → ℤ
  /-- Linking-row matrix `A_q^{row} ∈ ℤ^{m^{row} × n_q}` on continuous variables. -/
  ARow : ∀ q, Matrix mRow (n q) ℤ
  /-- Linking-row matrix `B_q^{row} ∈ ℤ^{m^{row} × ℓ_q}` on integer variables. -/
  BRow : ∀ q, Matrix mRow (ℓ q) ℤ
  /-- Linking-row right-hand side vector `g^{row} ∈ ℤ^{m^{row}}`. -/
  gRow : mRow → ℤ

/-- Pack a block-indexed family of vectors `x : ∀ q, α q → ℝ` into a single vector on the
dependent sum `(Σ q, α q) → ℝ`. -/
def sigmaPack {k : ℕ} {α : Fin k → Type*} (x : ∀ q, α q → ℝ) : (Σ q, α q) → ℝ :=
  fun p ↦ x p.1 p.2

lemma sigmaPack_def {k : ℕ} {α : Fin k → Type*} (x : ∀ q, α q → ℝ) :
    sigmaPack x = fun p ↦ x p.1 p.2 := by
  rfl

@[simp]
lemma sigmaPack_apply {k : ℕ} {α : Fin k → Type*} (x : ∀ q, α q → ℝ) (q : Fin k) (j : α q) :
    sigmaPack x ⟨q, j⟩ = x q j := by
  rfl

/-- Unpack a vector `x : (Σ q, α q) → ℝ` into its block components `∀ q, α q → ℝ`. -/
def sigmaUnpack {k : ℕ} {α : Fin k → Type*} (x : (Σ q, α q) → ℝ) (q : Fin k) (j : α q) : ℝ :=
  x ⟨q, j⟩

lemma sigmaUnpack_def {k : ℕ} {α : Fin k → Type*} (x : (Σ q, α q) → ℝ) :
    sigmaUnpack x = fun q j ↦ x ⟨q, j⟩ := by
  rfl

@[simp]
lemma sigmaUnpack_apply {k : ℕ} {α : Fin k → Type*} (x : (Σ q, α q) → ℝ) (q : Fin k) (j : α q) :
    sigmaUnpack x q j = x ⟨q, j⟩ := by
  rfl

@[simp]
lemma sigmaUnpack_sigmaPack {k : ℕ} {α : Fin k → Type*} (x : ∀ q, α q → ℝ) :
    sigmaUnpack (sigmaPack x) = x := by
  rfl

@[simp]
lemma sigmaPack_sigmaUnpack {k : ℕ} {α : Fin k → Type*} (x : (Σ q, α q) → ℝ) :
    sigmaPack (sigmaUnpack x) = x := by
  rfl

/-- Canonical conversion of a row-linking `k`-block `DecomposedMIP` into a global
`MixedIntegerProblem` with block-diagonal plus linking-row constraint matrices
(`section_decbranching.tex:14-27`). -/
def DecomposedMIP.toMixedIntegerProblem {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) :
    MixedIntegerProblem (Σ q, n q) (Σ q, ℓ q) ((Σ q, m q) ⊕ mRow) where
  c p := D.c p.1 p.2
  d p := D.d p.1 p.2
  A := Matrix.of fun row col ↦ match row with
    | Sum.inl ⟨q₁, i⟩ => if h : q₁ = col.1 then D.A q₁ i (h ▸ col.2) else 0
    | Sum.inr jRow => D.ARow col.1 jRow col.2
  B := Matrix.of fun row col ↦ match row with
    | Sum.inl ⟨q₁, i⟩ => if h : q₁ = col.1 then D.B q₁ i (h ▸ col.2) else 0
    | Sum.inr jRow => D.BRow col.1 jRow col.2
  g := Sum.elim (fun p ↦ D.g p.1 p.2) D.gRow

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_c {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (j : n q) :
    D.toMixedIntegerProblem.c ⟨q, j⟩ = D.c q j := by rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_d {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (j : ℓ q) :
    D.toMixedIntegerProblem.d ⟨q, j⟩ = D.d q j := by rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_A_inl_eq {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (i : m q) (j : n q) :
    D.toMixedIntegerProblem.A (Sum.inl ⟨q, i⟩) ⟨q, j⟩ = D.A q i j := by
  simp [DecomposedMIP.toMixedIntegerProblem]

lemma DecomposedMIP.toMixedIntegerProblem_A_inl_ne {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) {q₁ q₂ : Fin k} (hne : q₁ ≠ q₂) (i : m q₁) (j : n q₂) :
    D.toMixedIntegerProblem.A (Sum.inl ⟨q₁, i⟩) ⟨q₂, j⟩ = 0 := by
  simp [DecomposedMIP.toMixedIntegerProblem, hne]

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_A_inr {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (jRow : mRow) (q : Fin k) (j : n q) :
    D.toMixedIntegerProblem.A (Sum.inr jRow) ⟨q, j⟩ = D.ARow q jRow j := by rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_B_inl_eq {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (i : m q) (j : ℓ q) :
    D.toMixedIntegerProblem.B (Sum.inl ⟨q, i⟩) ⟨q, j⟩ = D.B q i j := by
  simp [DecomposedMIP.toMixedIntegerProblem]

lemma DecomposedMIP.toMixedIntegerProblem_B_inl_ne {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) {q₁ q₂ : Fin k} (hne : q₁ ≠ q₂) (i : m q₁) (j : ℓ q₂) :
    D.toMixedIntegerProblem.B (Sum.inl ⟨q₁, i⟩) ⟨q₂, j⟩ = 0 := by
  simp [DecomposedMIP.toMixedIntegerProblem, hne]

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_B_inr {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (jRow : mRow) (q : Fin k) (j : ℓ q) :
    D.toMixedIntegerProblem.B (Sum.inr jRow) ⟨q, j⟩ = D.BRow q jRow j := by rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_g_inl {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (i : m q) :
    D.toMixedIntegerProblem.g (Sum.inl ⟨q, i⟩) = D.g q i := by rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_g_inr {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (jRow : mRow) :
    D.toMixedIntegerProblem.g (Sum.inr jRow) = D.gRow jRow := by rfl

/-- Block objective contribution `c_qᵀ x_q + d_qᵀ y_q` of block `q`. -/
def DecomposedMIP.blockObjective {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xyq : (n q → ℝ) × (ℓ q → ℝ)) : ℝ :=
  (fun j ↦ (D.c q j : ℝ)) ⬝ᵥ xyq.1 + (fun j ↦ (D.d q j : ℝ)) ⬝ᵥ xyq.2

lemma DecomposedMIP.blockObjective_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xyq : (n q → ℝ) × (ℓ q → ℝ)) :
    D.blockObjective q xyq =
      (fun j ↦ (D.c q j : ℝ)) ⬝ᵥ xyq.1 + (fun j ↦ (D.d q j : ℝ)) ⬝ᵥ xyq.2 := by rfl

@[simp]
lemma DecomposedMIP.blockObjective_mk {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.blockObjective q (xq, yq) =
      (fun j ↦ (D.c q j : ℝ)) ⬝ᵥ xq + (fun j ↦ (D.d q j : ℝ)) ⬝ᵥ yq := by rfl

/-- Total objective `∑_{q ∈ [k]} (c_qᵀ x_q + d_qᵀ y_q)` of `(eq:DB:orig)`. -/
def DecomposedMIP.objective {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) : ℝ :=
  ∑ q : Fin k, D.blockObjective q (x q, y q)

lemma DecomposedMIP.objective_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    D.objective x y = ∑ q : Fin k, D.blockObjective q (x q, y q) := by rfl

/-- LP relaxation feasible set of `(eq:DB:orig)` (`section_decbranching.tex:43-45, 65`). -/
def DecomposedMIP.lpRelaxation {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) : Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  {xy |
    (∀ q i, (D.g q i : ℝ) ≤
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
      ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i) ∧
    (∀ j, (D.gRow j : ℝ) ≤ ∑ q : Fin k,
      (((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
       ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)) ∧
    (∀ q j, 0 ≤ xy.1 q j) ∧ (∀ q j, 0 ≤ xy.2 q j)}

lemma DecomposedMIP.lpRelaxation_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    D.lpRelaxation =
      {xy |
        (∀ q i, (D.g q i : ℝ) ≤
          ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
          ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i) ∧
        (∀ j, (D.gRow j : ℝ) ≤ ∑ q : Fin k,
          (((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
           ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)) ∧
        (∀ q j, 0 ≤ xy.1 q j) ∧ (∀ q j, 0 ≤ xy.2 q j)} := by rfl

lemma DecomposedMIP.mem_lpRelaxation_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    xy ∈ D.lpRelaxation ↔
      (∀ q i, (D.g q i : ℝ) ≤
        ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
        ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i) ∧
      (∀ j, (D.gRow j : ℝ) ≤ ∑ q : Fin k,
        (((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
         ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)) ∧
      (∀ q j, 0 ≤ xy.1 q j) ∧ (∀ q j, 0 ≤ xy.2 q j) := Iff.rfl

/-- Mixed-integer feasible set of `(eq:DB:orig)` (`section_decbranching.tex:43-45`). -/
def DecomposedMIP.feasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) : Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  {xy ∈ D.lpRelaxation | ∀ q, xy.2 q ∈ intPoints (ℓ q)}

lemma DecomposedMIP.feasibleSet_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    D.feasibleSet = {xy ∈ D.lpRelaxation | ∀ q, xy.2 q ∈ intPoints (ℓ q)} := by rfl

lemma DecomposedMIP.mem_feasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    xy ∈ D.feasibleSet ↔ xy ∈ D.lpRelaxation ∧ ∀ q, xy.2 q ∈ intPoints (ℓ q) := Iff.rfl

/-- Optimality of a mixed-integer feasible solution `(x*, y*)` for `(eq:DB:orig)`. -/
def DecomposedMIP.IsOptimal {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) : Prop :=
  xy ∈ D.feasibleSet ∧ ∀ uv ∈ D.feasibleSet, D.objective xy.1 xy.2 ≤ D.objective uv.1 uv.2

lemma DecomposedMIP.isOptimal_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    D.IsOptimal xy ↔
      xy ∈ D.feasibleSet ∧ ∀ uv ∈ D.feasibleSet, D.objective xy.1 xy.2 ≤ D.objective uv.1 uv.2 := by
  rfl

private lemma toMixedIntegerProblem_mulVec_inl_A {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ)
    (q : Fin k) (i : m q) :
    ((D.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℝ)) *ᵥ sigmaPack x) (Sum.inl ⟨q, i⟩) =
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ x q) i := by
  simp only [DecomposedMIP.toMixedIntegerProblem, mulVec, dotProduct, map_apply, of_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single q]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : q ≠ q' := hq'.symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ q))

private lemma toMixedIntegerProblem_mulVec_inl_B {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (ℓ q)] (D : DecomposedMIP k n ℓ m mRow) (y : ∀ q, ℓ q → ℝ)
    (q : Fin k) (i : m q) :
    ((D.toMixedIntegerProblem.B.map (Int.cast : ℤ → ℝ)) *ᵥ sigmaPack y) (Sum.inl ⟨q, i⟩) =
      ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ y q) i := by
  simp only [DecomposedMIP.toMixedIntegerProblem, mulVec, dotProduct, map_apply, of_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single q]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : q ≠ q' := hq'.symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ q))

private lemma toMixedIntegerProblem_mulVec_inr_A {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (jRow : mRow) :
    ((D.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℝ)) *ᵥ sigmaPack x) (Sum.inr jRow) =
      ∑ q : Fin k, ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ x q) jRow := by
  simp only [DecomposedMIP.toMixedIntegerProblem, mulVec, dotProduct, map_apply, of_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma toMixedIntegerProblem_mulVec_inr_B {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (ℓ q)] (D : DecomposedMIP k n ℓ m mRow) (y : ∀ q, ℓ q → ℝ) (jRow : mRow) :
    ((D.toMixedIntegerProblem.B.map (Int.cast : ℤ → ℝ)) *ᵥ sigmaPack y) (Sum.inr jRow) =
      ∑ q : Fin k, ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ y q) jRow := by
  simp only [DecomposedMIP.toMixedIntegerProblem, mulVec, dotProduct, map_apply, of_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Objective equivalence between `(eq:DB:orig)` and `D.toMixedIntegerProblem`. -/
theorem DecomposedMIP.toMixedIntegerProblem_objective_eq {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    D.toMixedIntegerProblem.objective (sigmaPack x, sigmaPack y) = D.objective x y := by
  simp only [MixedIntegerProblem.objective_mk, DecomposedMIP.toMixedIntegerProblem, dotProduct,
    DecomposedMIP.objective_def, DecomposedMIP.blockObjective_mk]
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp

/-- LP relaxation equivalence between `(eq:DB:orig)` and `D.toMixedIntegerProblem`. -/
theorem DecomposedMIP.mem_toMixedIntegerProblem_lpRelaxation_iff {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    (sigmaPack x, sigmaPack y) ∈ D.toMixedIntegerProblem.lpRelaxation ↔
      (x, y) ∈ D.lpRelaxation := by
  rw [MixedIntegerProblem.mem_lpRelaxation_iff, DecomposedMIP.mem_lpRelaxation_iff]
  simp only [Sum.forall, Sigma.forall, sigmaPack_apply]
  rw [and_assoc]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · refine forall_congr' fun q ↦ forall_congr' fun i ↦ ?_
    rw [toMixedIntegerProblem_mulVec_inl_A, toMixedIntegerProblem_mulVec_inl_B]
    rfl
  · refine forall_congr' fun jRow ↦ ?_
    rw [toMixedIntegerProblem_mulVec_inr_A, toMixedIntegerProblem_mulVec_inr_B,
      ← Finset.sum_add_distrib]
    rfl

/-- Mixed-integer feasibility equivalence between `(eq:DB:orig)` and
`D.toMixedIntegerProblem` (`section_decbranching.tex:38-47`). -/
theorem DecomposedMIP.mem_toMixedIntegerProblem_feasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    (sigmaPack x, sigmaPack y) ∈ D.toMixedIntegerProblem.feasibleSet ↔ (x, y) ∈ D.feasibleSet := by
  rw [MixedIntegerProblem.mem_feasibleSet_iff, DecomposedMIP.mem_feasibleSet_iff,
    D.mem_toMixedIntegerProblem_lpRelaxation_iff]
  refine and_congr Iff.rfl ?_
  simp only [mem_intPoints_iff, Sigma.forall, sigmaPack_apply]

/-- Optimality equivalence between `(eq:DB:orig)` and `D.toMixedIntegerProblem`. -/
theorem DecomposedMIP.toMixedIntegerProblem_isOptimal_iff {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    D.toMixedIntegerProblem.IsOptimal (sigmaPack x, sigmaPack y) ↔ D.IsOptimal (x, y) := by
  rw [MixedIntegerProblem.isOptimal_iff, DecomposedMIP.isOptimal_iff,
    D.mem_toMixedIntegerProblem_feasibleSet_iff, D.toMixedIntegerProblem_objective_eq]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h uv huv
    have h1 := h (sigmaPack uv.1, sigmaPack uv.2)
      ((D.mem_toMixedIntegerProblem_feasibleSet_iff uv.1 uv.2).mpr huv)
    rwa [D.toMixedIntegerProblem_objective_eq] at h1
  · intro h uv huv
    have huv' : (sigmaUnpack uv.1, sigmaUnpack uv.2) ∈ D.feasibleSet := by
      rw [← D.mem_toMixedIntegerProblem_feasibleSet_iff]
      simpa using huv
    have h1 := h (sigmaUnpack uv.1, sigmaUnpack uv.2) huv'
    have hobj : D.toMixedIntegerProblem.objective uv =
        D.objective (sigmaUnpack uv.1) (sigmaUnpack uv.2) := by
      simpa using D.toMixedIntegerProblem_objective_eq (sigmaUnpack uv.1) (sigmaUnpack uv.2)
    rwa [hobj]

/-- Auxiliary linking-allocation reformulation `(eq:DB:reform)` (`section_decbranching.tex:54-62`):
`(x, y, p)` is feasible when `A_q x_q + B_q y_q ≥ g_q`, `A_q^{row} x_q + B_q^{row} y_q ≥ p_q`,
`∑_q p_q ≥ g^{row}`, and `x ≥ 0, y ≥ 0, y ∈ ℤ^ℓ`. -/
def DecomposedMIP.reformFeasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) × (Fin k → mRow → ℝ)) :=
  {xyp |
    (∀ q i, (D.g q i : ℝ) ≤
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) i +
      ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) i) ∧
    (∀ q j, xyp.2.2 q j ≤
      ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) j +
      ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) j) ∧
    (∀ j, (D.gRow j : ℝ) ≤ ∑ q : Fin k, xyp.2.2 q j) ∧
    (∀ q j, 0 ≤ xyp.1 q j) ∧ (∀ q j, 0 ≤ xyp.2.1 q j) ∧
    (∀ q, xyp.2.1 q ∈ intPoints (ℓ q))}

lemma DecomposedMIP.reformFeasibleSet_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    D.reformFeasibleSet =
      {xyp |
        (∀ q i, (D.g q i : ℝ) ≤
          ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) i +
          ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) i) ∧
        (∀ q j, xyp.2.2 q j ≤
          ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) j +
          ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) j) ∧
        (∀ j, (D.gRow j : ℝ) ≤ ∑ q : Fin k, xyp.2.2 q j) ∧
        (∀ q j, 0 ≤ xyp.1 q j) ∧ (∀ q j, 0 ≤ xyp.2.1 q j) ∧
        (∀ q, xyp.2.1 q ∈ intPoints (ℓ q))} := by rfl

lemma DecomposedMIP.mem_reformFeasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow}
    {xyp : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) × (Fin k → mRow → ℝ)} :
    xyp ∈ D.reformFeasibleSet ↔
      (∀ q i, (D.g q i : ℝ) ≤
        ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) i +
        ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) i) ∧
      (∀ q j, xyp.2.2 q j ≤
        ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) j +
        ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) j) ∧
      (∀ j, (D.gRow j : ℝ) ≤ ∑ q : Fin k, xyp.2.2 q j) ∧
      (∀ q j, 0 ≤ xyp.1 q j) ∧ (∀ q j, 0 ≤ xyp.2.1 q j) ∧
      (∀ q, xyp.2.1 q ∈ intPoints (ℓ q)) := Iff.rfl

/-- Optimality of `(x, y, p)` for the reformulated problem `(eq:DB:reform)`. -/
def DecomposedMIP.IsReformOptimal {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    (xyp : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) × (Fin k → mRow → ℝ)) : Prop :=
  xyp ∈ D.reformFeasibleSet ∧
    ∀ uvw ∈ D.reformFeasibleSet, D.objective xyp.1 xyp.2.1 ≤ D.objective uvw.1 uvw.2.1

lemma DecomposedMIP.isReformOptimal_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow}
    {xyp : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) × (Fin k → mRow → ℝ)} :
    D.IsReformOptimal xyp ↔
      xyp ∈ D.reformFeasibleSet ∧
      ∀ uvw ∈ D.reformFeasibleSet, D.objective xyp.1 xyp.2.1 ≤ D.objective uvw.1 uvw.2.1 := by
  rfl

/-- Exact feasibility equivalence between `(eq:DB:orig)` and `(eq:DB:reform)`
(`section_decbranching.tex:49-62`): `(x, y)` is feasible in `(eq:DB:orig)` if and only if
there exists `p : Fin k → mRow → ℝ` such that `(x, y, p)` is feasible in `(eq:DB:reform)`. -/
theorem DecomposedMIP.mem_feasibleSet_iff_exists_reformFeasibleSet {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    (x, y) ∈ D.feasibleSet ↔ ∃ p : Fin k → mRow → ℝ, (x, y, p) ∈ D.reformFeasibleSet := by
  constructor
  · rintro ⟨⟨hblk, hrow, hx0, hy0⟩, hyint⟩
    refine ⟨fun q j ↦
      ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ x q) j +
      ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ y q) j, ?_⟩
    exact ⟨hblk, fun _ _ ↦ le_rfl, hrow, hx0, hy0, hyint⟩
  · rintro ⟨p, hblk, hp_le, hsum_p, hx0, hy0, hyint⟩
    refine ⟨⟨hblk, fun j ↦ ?_, hx0, hy0⟩, hyint⟩
    exact (hsum_p j).trans (Finset.sum_le_sum fun q _ ↦ hp_le q j)

/-- Exact optimality equivalence between `(eq:DB:orig)` and `(eq:DB:reform)`
(`section_decbranching.tex:54-62`). -/
theorem DecomposedMIP.isOptimal_iff_exists_isReformOptimal {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    D.IsOptimal (x, y) ↔ ∃ p : Fin k → mRow → ℝ, D.IsReformOptimal (x, y, p) := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨p, hp⟩ := (D.mem_feasibleSet_iff_exists_reformFeasibleSet x y).mp hfeas
    refine ⟨p, hp, fun uvw huvw ↦ ?_⟩
    exact hopt (uvw.1, uvw.2.1)
      ((D.mem_feasibleSet_iff_exists_reformFeasibleSet uvw.1 uvw.2.1).mpr ⟨uvw.2.2, huvw⟩)
  · rintro ⟨p, hp, hopt⟩
    refine ⟨(D.mem_feasibleSet_iff_exists_reformFeasibleSet x y).mpr ⟨p, hp⟩, fun uv huv ↦ ?_⟩
    obtain ⟨p', hp'⟩ := (D.mem_feasibleSet_iff_exists_reformFeasibleSet uv.1 uv.2).mp huv
    exact hopt (uv.1, uv.2, p') hp'

/-! ### Branching subproblems `(eq:DB:subproblem)` & optimality pruning -/

/-- Linking-row contribution `A_q^{row} x_q + B_q^{row} y_q ∈ ℝ^{m^{row}}` of block `q`. -/
def DecomposedMIP.blockRowVal {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) : mRow → ℝ :=
  ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xq) + ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ yq)

lemma DecomposedMIP.blockRowVal_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.blockRowVal q xq yq =
      ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xq) +
      ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ yq) := by rfl

@[simp]
lemma DecomposedMIP.blockRowVal_apply {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) (j : mRow) :
    D.blockRowVal q xq yq j =
      ((D.ARow q).map (Int.cast : ℤ → ℝ) *ᵥ xq) j +
      ((D.BRow q).map (Int.cast : ℤ → ℝ) *ᵥ yq) j := by rfl

/-- Feasible set of the branching subproblem `(eq:DB:subproblem)` for block `q` at LP solution
`(xLP_q, yLP_q)` (`section_decbranching.tex:70-77`):
`{ (x_q, y_q) | A_q x_q + B_q y_q ≥ g_q, A_q^{row} x_q + B_q^{row} y_q ≥ A_q^{row} xLP_q +
B_q^{row} yLP_q, x_q ≥ 0, y_q ≥ 0, y_q ∈ ℤ^{ℓ_q} }`. -/
def DecomposedMIP.subproblemFeasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) :
    Set ((n q → ℝ) × (ℓ q → ℝ)) :=
  {xyq |
    (∀ i, (D.g q i : ℝ) ≤
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.1) i +
      ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.2) i) ∧
    (∀ j, D.blockRowVal q xLPq yLPq j ≤ D.blockRowVal q xyq.1 xyq.2 j) ∧
    (∀ j, 0 ≤ xyq.1 j) ∧ (∀ j, 0 ≤ xyq.2 j) ∧ xyq.2 ∈ intPoints (ℓ q)}

lemma DecomposedMIP.subproblemFeasibleSet_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) :
    D.subproblemFeasibleSet q xLPq yLPq =
      {xyq |
        (∀ i, (D.g q i : ℝ) ≤
          ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.1) i +
          ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.2) i) ∧
        (∀ j, D.blockRowVal q xLPq yLPq j ≤ D.blockRowVal q xyq.1 xyq.2 j) ∧
        (∀ j, 0 ≤ xyq.1 j) ∧ (∀ j, 0 ≤ xyq.2 j) ∧ xyq.2 ∈ intPoints (ℓ q)} := by rfl

lemma DecomposedMIP.mem_subproblemFeasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k} {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ}
    {xyq : (n q → ℝ) × (ℓ q → ℝ)} :
    xyq ∈ D.subproblemFeasibleSet q xLPq yLPq ↔
      (∀ i, (D.g q i : ℝ) ≤
        ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.1) i +
        ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.2) i) ∧
      (∀ j, D.blockRowVal q xLPq yLPq j ≤ D.blockRowVal q xyq.1 xyq.2 j) ∧
      (∀ j, 0 ≤ xyq.1 j) ∧ (∀ j, 0 ≤ xyq.2 j) ∧ xyq.2 ∈ intPoints (ℓ q) := Iff.rfl

/-- **Integrality pruning at a branch-and-bound node (`section_decbranching.tex:66`)**:
if `(xLP, yLP)` is optimal for the node's LP relaxation (with block-separable node cuts `nodeCuts`)
and `yLP q ∈ intPoints (ℓ q)` for every block `q`, then `(xLP, yLP)` is MIP-feasible and optimal
for that node. -/
theorem DecomposedMIP.node_optimal_of_lpRelaxation_intPoints {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (nodeCuts : ∀ q, Set ((n q → ℝ) × (ℓ q → ℝ)))
    (xLP : ∀ q, n q → ℝ) (yLP : ∀ q, ℓ q → ℝ)
    (hlp_feas : (xLP, yLP) ∈ D.lpRelaxation)
    (hlp_cuts : ∀ q, (xLP q, yLP q) ∈ nodeCuts q)
    (hlp_opt : ∀ uv ∈ D.lpRelaxation, (∀ q, (uv.1 q, uv.2 q) ∈ nodeCuts q) →
      D.objective xLP yLP ≤ D.objective uv.1 uv.2)
    (hint : ∀ q, yLP q ∈ intPoints (ℓ q)) :
    (xLP, yLP) ∈ D.feasibleSet ∧
      (∀ q, (xLP q, yLP q) ∈ nodeCuts q) ∧
      ∀ uv ∈ D.feasibleSet, (∀ q, (uv.1 q, uv.2 q) ∈ nodeCuts q) →
        D.objective xLP yLP ≤ D.objective uv.1 uv.2 :=
  ⟨⟨hlp_feas, hint⟩, hlp_cuts, fun uv huv hcuts ↦ hlp_opt uv huv.1 hcuts⟩

/-- Root specialization of `node_optimal_of_lpRelaxation_intPoints`. -/
theorem DecomposedMIP.isOptimal_of_lpRelaxation_intPoints {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (xLP : ∀ q, n q → ℝ) (yLP : ∀ q, ℓ q → ℝ)
    (hlp_feas : (xLP, yLP) ∈ D.lpRelaxation)
    (hlp_opt : ∀ uv ∈ D.lpRelaxation, D.objective xLP yLP ≤ D.objective uv.1 uv.2)
    (hint : ∀ q, yLP q ∈ intPoints (ℓ q)) :
    D.IsOptimal (xLP, yLP) := by
  have h := D.node_optimal_of_lpRelaxation_intPoints (fun _ ↦ Set.univ) xLP yLP hlp_feas
    (fun _ ↦ Set.mem_univ _) (fun uv huv _ ↦ hlp_opt uv huv) hint
  exact ⟨h.1, fun uv huv ↦ h.2.2 uv huv (fun _ ↦ Set.mem_univ _)⟩

/-- **Integer-block subproblem self-feasibility (`section_decbranching.tex:80-83`)**:
if `(xLP, yLP)` satisfies the LP relaxation and `yLP q` is integral, then `(xLP q, yLP q)` is
feasible for block `q`'s branching subproblem `(eq:DB:subproblem)`. -/
theorem DecomposedMIP.self_mem_subproblemFeasibleSet_of_intPoints {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (xLP : ∀ q, n q → ℝ) (yLP : ∀ q, ℓ q → ℝ)
    (hlp_feas : (xLP, yLP) ∈ D.lpRelaxation) (q : Fin k) (hint : yLP q ∈ intPoints (ℓ q)) :
    (xLP q, yLP q) ∈ D.subproblemFeasibleSet q (xLP q) (yLP q) :=
  ⟨hlp_feas.1 q, fun _ ↦ le_rfl, hlp_feas.2.2.1 q, hlp_feas.2.2.2 q, hint⟩

/-- **Subproblem optimality pruning (`section_decbranching.tex:84-88`)**:
if `(xLP, yLP)` solves a node's LP relaxation (with block cuts `nodeCuts`) and for every block
`q ∈ [k]`, `(x*_q, y*_q)` is feasible for block `q`'s subproblem `(eq:DB:subproblem)` and node cuts
with `c_qᵀ x*_q + d_qᵀ y*_q ≤ c_qᵀ xLP_q + d_qᵀ yLP_q`, then `(x*, y*)` is MIP-feasible and optimal
for that node. -/
theorem DecomposedMIP.node_optimal_of_subproblem_objectives_le {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (nodeCuts : ∀ q, Set ((n q → ℝ) × (ℓ q → ℝ)))
    (xLP : ∀ q, n q → ℝ) (yLP : ∀ q, ℓ q → ℝ)
    (hlp_feas : (xLP, yLP) ∈ D.lpRelaxation)
    (hlp_opt : ∀ uv ∈ D.lpRelaxation, (∀ q, (uv.1 q, uv.2 q) ∈ nodeCuts q) →
      D.objective xLP yLP ≤ D.objective uv.1 uv.2)
    (xStar : ∀ q, n q → ℝ) (yStar : ∀ q, ℓ q → ℝ)
    (hsub_feas : ∀ q, (xStar q, yStar q) ∈ D.subproblemFeasibleSet q (xLP q) (yLP q))
    (hsub_cuts : ∀ q, (xStar q, yStar q) ∈ nodeCuts q)
    (hsub_obj : ∀ q, D.blockObjective q (xStar q, yStar q) ≤ D.blockObjective q (xLP q, yLP q)) :
    (xStar, yStar) ∈ D.feasibleSet ∧
      (∀ q, (xStar q, yStar q) ∈ nodeCuts q) ∧
      ∀ uv ∈ D.feasibleSet, (∀ q, (uv.1 q, uv.2 q) ∈ nodeCuts q) →
        D.objective xStar yStar ≤ D.objective uv.1 uv.2 := by
  have hstar_feas : (xStar, yStar) ∈ D.feasibleSet := by
    refine ⟨⟨fun q ↦ (hsub_feas q).1, fun j ↦ ?_,
      fun q ↦ (hsub_feas q).2.2.1, fun q ↦ (hsub_feas q).2.2.2.1⟩,
      fun q ↦ (hsub_feas q).2.2.2.2⟩
    exact (hlp_feas.2.1 j).trans (Finset.sum_le_sum fun q _ ↦ (hsub_feas q).2.1 j)
  refine ⟨hstar_feas, hsub_cuts, fun uv huv hcuts ↦ ?_⟩
  have hobj_le : D.objective xStar yStar ≤ D.objective xLP yLP :=
    Finset.sum_le_sum fun q _ ↦ hsub_obj q
  exact hobj_le.trans (hlp_opt uv huv.1 hcuts)

/-- Root specialization of `node_optimal_of_subproblem_objectives_le`. -/
theorem DecomposedMIP.isOptimal_of_subproblem_objectives_le {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow)
    (xLP : ∀ q, n q → ℝ) (yLP : ∀ q, ℓ q → ℝ)
    (hlp_feas : (xLP, yLP) ∈ D.lpRelaxation)
    (hlp_opt : ∀ uv ∈ D.lpRelaxation, D.objective xLP yLP ≤ D.objective uv.1 uv.2)
    (xStar : ∀ q, n q → ℝ) (yStar : ∀ q, ℓ q → ℝ)
    (hsub_feas : ∀ q, (xStar q, yStar q) ∈ D.subproblemFeasibleSet q (xLP q) (yLP q))
    (hsub_obj : ∀ q, D.blockObjective q (xStar q, yStar q) ≤ D.blockObjective q (xLP q, yLP q)) :
    D.IsOptimal (xStar, yStar) := by
  have h := D.node_optimal_of_subproblem_objectives_le (fun _ ↦ Set.univ) xLP yLP hlp_feas
    (fun uv huv _ ↦ hlp_opt uv huv) xStar yStar hsub_feas (fun _ ↦ Set.mem_univ _) hsub_obj
  exact ⟨h.1, fun uv huv ↦ h.2.2 uv huv (fun _ ↦ Set.mem_univ _)⟩

/-! ### Initial strict branching disjunction `(eq:branchingrule:orig)` & `ε`-reformulation -/

/-- Initial Decomposition Branching disjunction `(eq:branchingrule:orig)` on block `q`
(`section_decbranching.tex:94-100`):
`(c_qᵀ x_q + d_qᵀ y_q ≥ z*_q) ∨ ∃ j ∈ [m^{row}], A_q^{row,j} x_q + B_q^{row,j} y_q <
A_q^{row,j} xLP_q + B_q^{row,j} yLP_q`. -/
def DecomposedMIP.OrigBranchDisj {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) : Prop :=
  zStarq ≤ D.blockObjective q (xq, yq) ∨
    ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j

lemma DecomposedMIP.origBranchDisj_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.OrigBranchDisj q xLPq yLPq zStarq xq yq =
      (zStarq ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j) := by rfl

lemma DecomposedMIP.origBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.OrigBranchDisj q xLPq yLPq zStarq xq yq ↔
      zStarq ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j := Iff.rfl

/-- Reduced branching disjunction when block `q`'s subproblem `(eq:DB:subproblem)` is infeasible
(`section_decbranching.tex:256-257, 434-435`): the objective child node is omitted, leaving only
`∃ j ∈ [m^{row}], A_q^{row,j} x_q + B_q^{row,j} y_q < A_q^{row,j} xLP_q + B_q^{row,j} yLP_q`. -/
def DecomposedMIP.InfeasibleSubproblemBranchDisj {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) : Prop :=
  ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j

lemma DecomposedMIP.infeasibleSubproblemBranchDisj_def {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.InfeasibleSubproblemBranchDisj q xLPq yLPq xq yq =
      (∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j) := by rfl

lemma DecomposedMIP.infeasibleSubproblemBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.InfeasibleSubproblemBranchDisj q xLPq yLPq xq yq ↔
      ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j := Iff.rfl

/-- `ε`-reformulation `(eq:epsreform)` of the initial branching disjunction
(`section_decbranching.tex:107-109`). -/
def DecomposedMIP.EpsBranchDisj {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq ε : ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) : Prop :=
  zStarq ≤ D.blockObjective q (xq, yq) ∨
    ∃ j : mRow, D.blockRowVal q xq yq j ≤ D.blockRowVal q xLPq yLPq j - ε

lemma DecomposedMIP.epsBranchDisj_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq ε : ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.EpsBranchDisj q xLPq yLPq zStarq ε xq yq =
      (zStarq ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j ≤ D.blockRowVal q xLPq yLPq j - ε) := by rfl

lemma DecomposedMIP.epsBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq ε : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.EpsBranchDisj q xLPq yLPq zStarq ε xq yq ↔
      zStarq ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j ≤ D.blockRowVal q xLPq yLPq j - ε := Iff.rfl

/-- For `ε > 0`, every point satisfying the `ε`-reformulation `(eq:epsreform)` satisfies the
strict disjunction `(eq:branchingrule:orig)`. -/
theorem DecomposedMIP.EpsBranchDisj.origBranchDisj {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq ε : ℝ} (hε : 0 < ε)
    {xq : n q → ℝ} {yq : ℓ q → ℝ}
    (h : D.EpsBranchDisj q xLPq yLPq zStarq ε xq yq) :
    D.OrigBranchDisj q xLPq yLPq zStarq xq yq := by
  rcases h with hobj | ⟨j, hj⟩
  · exact Or.inl hobj
  · exact Or.inr ⟨j, by linarith⟩

/-- **Integer linking-row `ε`-rounding (`section_decbranching.tex:110`)**:
when `D.blockRowVal q xq yq j` takes an integer value `z : ℤ`, replacing the strict inequality
`D.blockRowVal q xq yq j < rhs` by `D.blockRowVal q xq yq j ≤ ⌊rhs - ε⌋` is exact for every
tolerance `ε` satisfying `0 < ε` and `ε ≤ rhs - ((⌈rhs⌉ - 1 : ℤ) : ℝ)` (a nonempty positive
range since `(⌈rhs⌉ - 1 : ℝ) < rhs`). -/
theorem DecomposedMIP.int_blockRowVal_lt_iff_floor_sub_eps {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) (j : mRow)
    (rhs ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ rhs - ((⌈rhs⌉ - 1 : ℤ) : ℝ))
    (hint : ∃ z : ℤ, (z : ℝ) = D.blockRowVal q xq yq j) :
    D.blockRowVal q xq yq j < rhs ↔ D.blockRowVal q xq yq j ≤ (⌊rhs - ε⌋ : ℝ) := by
  obtain ⟨z, hz⟩ := hint
  rw [← hz]
  have hfloor : ⌊rhs - ε⌋ = ⌈rhs⌉ - 1 := by
    rw [Int.floor_eq_iff]
    have hceil_le : rhs ≤ (⌈rhs⌉ : ℝ) := Int.le_ceil rhs
    push_cast at hε_le ⊢
    exact ⟨by linarith, by linarith⟩
  rw [hfloor, Int.cast_le, Int.le_sub_one_iff, Int.lt_ceil]

/-- **Validity of initial Decomposition Branching `(eq:branchingrule:orig)`
(`section_decbranching.tex:94-101`)**: for any `(xq, yq)` satisfying block `q`'s integer-feasible
constraints (in particular for any `(x, y) ∈ D.feasibleSet`), if `zStarq` is a lower bound on
`D.blockObjective q` over `D.subproblemFeasibleSet q xLPq yLPq`, then `(xq, yq)` satisfies
`(eq:branchingrule:orig)`. -/
theorem DecomposedMIP.origBranchDisj_of_block_feasible {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (hz : ∀ uv ∈ D.subproblemFeasibleSet q xLPq yLPq, zStarq ≤ D.blockObjective q uv)
    (xq : n q → ℝ) (yq : ℓ q → ℝ)
    (hblk : ∀ i, (D.g q i : ℝ) ≤
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xq) i + ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ yq) i)
    (hx0 : ∀ j, 0 ≤ xq j) (hy0 : ∀ j, 0 ≤ yq j) (hyint : yq ∈ intPoints (ℓ q)) :
    D.OrigBranchDisj q xLPq yLPq zStarq xq yq := by
  by_cases hrow : ∀ j : mRow, D.blockRowVal q xLPq yLPq j ≤ D.blockRowVal q xq yq j
  · exact Or.inl (hz (xq, yq) ⟨hblk, hrow, hx0, hy0, hyint⟩)
  · push Not at hrow
    exact Or.inr hrow

/-- Corollary for global MIP-feasible solutions `(x, y) ∈ D.feasibleSet`. -/
theorem DecomposedMIP.origBranchDisj_of_mem_feasibleSet {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (hz : ∀ uv ∈ D.subproblemFeasibleSet q xLPq yLPq, zStarq ≤ D.blockObjective q uv)
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hxy : xy ∈ D.feasibleSet) :
    D.OrigBranchDisj q xLPq yLPq zStarq (xy.1 q) (xy.2 q) :=
  D.origBranchDisj_of_block_feasible q xLPq yLPq zStarq hz (xy.1 q) (xy.2 q)
    (hxy.1.1 q) (hxy.1.2.2.1 q) (hxy.1.2.2.2 q) (hxy.2 q)

/-- **Infeasible subproblem branching validity (`section_decbranching.tex:256-257, 434-435`)**:
when block `q`'s branching subproblem is infeasible (`subproblemFeasibleSet = ∅`), every
block-feasible `(xq, yq)` (and hence every `(x, y) ∈ D.feasibleSet`) strictly decreases at least
one linking row `j : mRow` relative to `(xLPq, yLPq)`. -/
theorem DecomposedMIP.infeasibleSubproblemBranchDisj_of_block_feasible {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (hempty : D.subproblemFeasibleSet q xLPq yLPq = ∅)
    (xq : n q → ℝ) (yq : ℓ q → ℝ)
    (hblk : ∀ i, (D.g q i : ℝ) ≤
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xq) i + ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ yq) i)
    (hx0 : ∀ j, 0 ≤ xq j) (hy0 : ∀ j, 0 ≤ yq j) (hyint : yq ∈ intPoints (ℓ q)) :
    D.InfeasibleSubproblemBranchDisj q xLPq yLPq xq yq := by
  by_cases hrow : ∀ j : mRow, D.blockRowVal q xLPq yLPq j ≤ D.blockRowVal q xq yq j
  · have hmem : (xq, yq) ∈ D.subproblemFeasibleSet q xLPq yLPq :=
      ⟨hblk, hrow, hx0, hy0, hyint⟩
    rw [hempty] at hmem
    exact False.elim hmem
  · push Not at hrow
    exact hrow

/-- **LP-cutoff property (`section_decbranching.tex:101`)**: whenever
`zStarq > c_qᵀ xLPq + d_qᵀ yLPq`, the LP point `(xLP, yLP)` violates every disjunct of
`(eq:branchingrule:orig)`. -/
theorem DecomposedMIP.not_origBranchDisj_self {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (hgt : D.blockObjective q (xLPq, yLPq) < zStarq) :
    ¬ D.OrigBranchDisj q xLPq yLPq zStarq xLPq yLPq := by
  rintro (hobj | ⟨j, hj⟩)
  · linarith
  · exact lt_irrefl _ hj

/-- The LP point `(xLP, yLP)` always violates the reduced infeasible-subproblem disjunction. -/
theorem DecomposedMIP.not_infeasibleSubproblemBranchDisj_self {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) :
    ¬ D.InfeasibleSubproblemBranchDisj q xLPq yLPq xLPq yLPq := by
  rintro ⟨j, hj⟩
  exact lt_irrefl _ hj

/-! ### Section 4.2: Existence of lattice-aligned optimal solutions (`lemma:optsol`) -/

private lemma nonnegPolyhedron_eq_halfspacePolyhedron {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    nonnegPolyhedron A b =
      ((Matrix.fromRows (-A) (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun k ↦ ((Sum.elim (-b) 0 k : ℤ) : ℝ)) := by
  let M : Matrix (m ⊕ n) n ℤ := Matrix.fromRows (-A) (-(1 : Matrix n n ℤ))
  let rhs : m ⊕ n → ℤ := Sum.elim (-b) 0
  let M_ℝ : Matrix (m ⊕ n) n ℝ := M.map (Int.cast : ℤ → ℝ)
  have hmul_inl (y : n → ℝ) (i : m) :
      (M_ℝ *ᵥ y) (Sum.inl i) = -((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i := by
    simp [M_ℝ, M, mulVec, dotProduct]
  have hmul_inr (y : n → ℝ) (j : n) : (M_ℝ *ᵥ y) (Sum.inr j) = -y j := by
    simp [M_ℝ, M, mulVec, dotProduct, Matrix.one_apply, apply_ite]
  ext y
  rw [mem_nonnegPolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩ (i | j)
    · rw [hmul_inl]; have : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
      rw [this]; exact neg_le_neg (h1 i)
    · rw [hmul_inr]; have : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
      rw [this]; exact neg_nonpos.mpr (h2 j)
  · intro h; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := h (Sum.inl i); rw [hmul_inl] at hi
      have : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
      rw [this] at hi; exact neg_le_neg_iff.mp hi
    · have hj := h (Sum.inr j); rw [hmul_inr] at hj
      have : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
      rw [this] at hj; exact neg_nonpos.mp hj

/-- **Fiber-vertex rounding lemma (`section_decbranching.tex:293-308`)**:
on a pointed standard-form polyhedron `P(A, b)` with `Δ`-regular integer matrix `A`, every
point `xBar ∈ P(A, b)` can be improved in linear objective `c` by a point `xDelta ∈ 1/Δ ℤ^n`. -/
theorem exists_mem_nonnegPolyhedron_scaledIntPoints_dotProduct_le {m n : Type*}
    [Finite m] [Fintype n] {Δ : ℕ} {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) (b : m → ℤ) (c : n → ℤ)
    {xBar : n → ℝ} (hxBar : xBar ∈ nonnegPolyhedron A b) :
    ∃ xDelta : n → ℝ,
      xDelta ∈ nonnegPolyhedron A b ∧
      xDelta ∈ Pi.scaledIntPoints Δ n ∧
      (fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ xBar := by
  classical
  let _ := Fintype.ofFinite m
  let M : Matrix (m ⊕ n) n ℤ := Matrix.fromRows (-A) (-(1 : Matrix n n ℤ))
  let rhs : m ⊕ n → ℤ := Sum.elim (-b) 0
  let M_ℝ : Matrix (m ⊕ n) n ℝ := M.map (Int.cast : ℤ → ℝ)
  let rhs_ℝ : m ⊕ n → ℝ := fun k ↦ (rhs k : ℝ)
  let c_ℝ : n → ℝ := fun j ↦ (c j : ℝ)
  have hP_eq : nonnegPolyhedron A b = M_ℝ.halfspacePolyhedron rhs_ℝ :=
    nonnegPolyhedron_eq_halfspacePolyhedron A b
  have hne : (M_ℝ.halfspacePolyhedron rhs_ℝ).Nonempty := ⟨xBar, hP_eq ▸ hxBar⟩
  have hline : LinearProgramming.IsLineFreeMatrix M_ℝ := by
    have hM_eq : M_ℝ = Matrix.fromRows (-(A.map (Int.cast : ℤ → ℝ))) (-1 : Matrix n n ℝ) := by
      ext (i | j) k <;> simp [M_ℝ, M, Matrix.one_apply, apply_ite]
    rw [hM_eq]
    exact LinearProgramming.isLineFreeMatrix_fromRows_neg_one _
  by_cases hbdd : BddBelow ((c_ℝ ⬝ᵥ ·) '' M_ℝ.halfspacePolyhedron rhs_ℝ)
  · obtain ⟨xDelta, hxDelta_ext, hxDelta_min⟩ :=
      LinearProgramming.exists_extremePoint_isMinOn_halfspacePolyhedron hne hline hbdd
    rw [← hP_eq] at hxDelta_ext hxDelta_min
    have hxDelta_grid : xDelta ∈ Pi.scaledIntPoints Δ n := by
      rw [nonnegPolyhedron_def] at hxDelta_ext
      exact hA.extremePoints_nonnegHalfspace_subset_scaledIntPoints b hxDelta_ext
    exact ⟨xDelta, hxDelta_ext.1, hxDelta_grid, hxDelta_min hxBar⟩
  · obtain ⟨v, hv_ext⟩ := LinearProgramming.nonempty_extremePoints_of_isLineFreeMatrix hne hline
    have hv_ext' : v ∈ Set.extremePoints ℝ (nonnegPolyhedron A b) := hP_eq ▸ hv_ext
    have hv_grid : v ∈ Pi.scaledIntPoints Δ n := by
      rw [nonnegPolyhedron_def] at hv_ext'
      exact hA.extremePoints_nonnegHalfspace_subset_scaledIntPoints b hv_ext'
    let M_ℚ : Matrix (m ⊕ n) n ℚ := M.map (Int.cast : ℤ → ℚ)
    let c_ℚ : n → ℚ := fun j ↦ (c j : ℚ)
    have hno_dual : ¬ ∃ u : m ⊕ n → ℚ, 0 ≤ u ∧ M_ℚᵀ *ᵥ u = -c_ℚ := by
      rintro ⟨u, hu0, hu_eq⟩
      apply hbdd
      let u_ℝ : m ⊕ n → ℝ := fun k ↦ (u k : ℝ)
      refine ⟨-(u_ℝ ⬝ᵥ rhs_ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hM_eq_real : M_ℝᵀ *ᵥ u_ℝ = -c_ℝ := by
        ext j
        have hj := congrFun hu_eq j
        change ∑ k : m ⊕ n, ((M k j : ℤ) : ℝ) * (u k : ℝ) = -((c j : ℤ) : ℝ)
        change ∑ k : m ⊕ n, ((M k j : ℤ) : ℚ) * u k = -((c j : ℤ) : ℚ) at hj
        exact_mod_cast hj
      have h1 : u_ℝ ⬝ᵥ (M_ℝ *ᵥ x) ≤ u_ℝ ⬝ᵥ rhs_ℝ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx k) (Rat.cast_nonneg.mpr (hu0 k))
      have h2 : u_ℝ ⬝ᵥ (M_ℝ *ᵥ x) = (M_ℝᵀ *ᵥ u_ℝ) ⬝ᵥ x := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      rw [h2, hM_eq_real, neg_dotProduct] at h1
      linarith
    have hnot_hom : ¬ ∀ r : n → ℚ, M_ℚ *ᵥ r ≤ 0 → (-c_ℚ) ⬝ᵥ r ≤ 0 := by
      rwa [← Matrix.farkas_homogeneous M_ℚ (-c_ℚ)]
    push Not at hnot_hom
    obtain ⟨r, hr_rec, hr_obj⟩ := hnot_hom
    let D : ℕ := ∏ j : n, (r j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (r j).den_pos
    have hDr_int : ∀ j : n, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * r j := fun j ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k : n ↦ (r k).den) (Finset.mem_univ j)
      refine ⟨(q : ℤ) * (r j).num, ?_⟩
      have hden_ne : ((r j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r j).den_nz
      have hD_q : (D : ℚ) = (q : ℚ) * ((r j).den : ℚ) := by
        exact_mod_cast hq.trans (mul_comm _ _)
      have hr_mul : ((r j).den : ℚ) * r j = ((r j).num : ℚ) :=
        (congrArg (((r j).den : ℚ) * ·) (Rat.num_div_den (r j)).symm).trans
          (mul_div_cancel₀ _ hden_ne)
      rw [hD_q, mul_assoc, hr_mul]
      push_cast; ring
    choose r_ℤ hr_ℤ using hDr_int
    let r_ℝ : n → ℝ := fun j ↦ (r_ℤ j : ℝ)
    have hr_eq : ∀ j, r_ℝ j = (D : ℝ) * (r j : ℝ) := fun j ↦ by
      simpa [r_ℝ] using congrArg (Rat.cast : ℚ → ℝ) (hr_ℤ j)
    have hr_rec_ℝ : M_ℝ *ᵥ r_ℝ ≤ 0 := fun k ↦ by
      have hk_real : ((M_ℚ *ᵥ r) k : ℝ) ≤ 0 := by exact_mod_cast hr_rec k
      have hmul : (M_ℝ *ᵥ r_ℝ) k = (D : ℝ) * ((M_ℚ *ᵥ r) k : ℝ) := by
        simp only [mulVec, dotProduct, M_ℝ, M_ℚ, map_apply, hr_eq, Rat.cast_sum, Rat.cast_mul,
          Rat.cast_intCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D) hk_real
    have hr_obj_ℝ : c_ℝ ⬝ᵥ r_ℝ < 0 := by
      have hlt_real : (0 : ℝ) < (((-c_ℚ) ⬝ᵥ r : ℚ) : ℝ) := by exact_mod_cast hr_obj
      have hdot : c_ℝ ⬝ᵥ r_ℝ = -(D : ℝ) * (((-c_ℚ) ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [dotProduct, c_ℝ, c_ℚ, Pi.neg_apply, hr_eq, Rat.cast_sum, Rat.cast_mul,
          Rat.cast_neg, Rat.cast_intCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot]
      nlinarith [show (0 : ℝ) < (D : ℝ) from Nat.cast_pos.mpr hD_pos]
    obtain ⟨t, ht⟩ := exists_nat_ge ((c_ℝ ⬝ᵥ v - c_ℝ ⬝ᵥ xBar) / (-(c_ℝ ⬝ᵥ r_ℝ)))
    have ht_mul := (div_le_iff₀ (neg_pos.mpr hr_obj_ℝ)).mp ht
    refine ⟨v + (t : ℝ) • r_ℝ, ?_, ?_, ?_⟩
    · rw [hP_eq]
      intro k
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hv_ext.1 k,
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) t) (hr_rec_ℝ k)]
    · rw [Pi.mem_scaledIntPoints_iff]
      intro j
      obtain ⟨zv, hzv⟩ := Pi.mem_scaledIntPoints_iff.mp hv_grid j
      refine ⟨zv + (Δ : ℤ) * ((t : ℤ) * r_ℤ j), ?_⟩
      push_cast
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r_ℝ]
      linarith
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith

/-- Boundedness of `P.lpRelaxation` implies boundedness of every fixed-integer fiber polyhedron
`P(P.A, P.g - P.B *ᵥ z)`. -/
theorem MixedIntegerProblem.isBounded_fiber_of_isBounded_lpRelaxation {n ℓ m : Type*}
    [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    (hbdd : Bornology.IsBounded P.lpRelaxation) (z : ℓ → ℤ) (hz : ∀ j, 0 ≤ z j) :
    Bornology.IsBounded (nonnegPolyhedron P.A (P.g - P.B *ᵥ z)) := by
  let y : ℓ → ℝ := fun j ↦ (z j : ℝ)
  rw [Metric.isBounded_iff] at hbdd ⊢
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hx₁_lp : (x₁, y) ∈ P.lpRelaxation :=
    (P.mem_feasibleSet_iff.mp
      ((P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron x₁ z hz).mpr hx₁)).1
  have hx₂_lp : (x₂, y) ∈ P.lpRelaxation :=
    (P.mem_feasibleSet_iff.mp
      ((P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron x₂ z hz).mpr hx₂)).1
  exact (le_max_left (dist x₁ x₂) (dist y y)).trans (hC hx₁_lp hx₂_lp)

/-- **Fiber-rounding for `(eq:MIP)` (`section_decbranching.tex:293-308`)**:
given any MIP-feasible solution `(xBar, yBar) ∈ P.feasibleSet` with `A` `Δ`-regular (without
assuming `P.lpRelaxation` is bounded), there exists `xDelta ∈ 1/Δ ℤ^n` such that
`(xDelta, yBar) ∈ P.feasibleSet ∩ 1/Δ ℤ^{n+ℓ}` and `cᵀ xDelta + dᵀ yBar ≤ cᵀ xBar + dᵀ yBar`. -/
theorem MixedIntegerProblem.exists_fiber_mem_scaledIntPoints_le {n ℓ m : Type*}
    [Finite m] [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    {Δ : ℕ} (hA : (P.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    {xBar : n → ℝ} {yBar : ℓ → ℝ} (hxy : (xBar, yBar) ∈ P.feasibleSet) :
    ∃ xDelta : n → ℝ,
      (xDelta, yBar) ∈ P.feasibleSet ∧
      xDelta ∈ Pi.scaledIntPoints Δ n ∧
      yBar ∈ Pi.scaledIntPoints Δ ℓ ∧
      P.objective (xDelta, yBar) ≤ P.objective (xBar, yBar) := by
  obtain ⟨hlp, ⟨z, rfl⟩⟩ := P.mem_feasibleSet_iff.mp hxy
  have hlp' := P.mem_lpRelaxation_iff.mp hlp
  have hz : ∀ j, 0 ≤ z j := fun j ↦ Int.cast_nonneg_iff.mp (hlp'.2.2 j)
  have hxBar : xBar ∈ nonnegPolyhedron P.A (P.g - P.B *ᵥ z) :=
    (P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron xBar z hz).mp hxy
  obtain ⟨xDelta, hxDelta_poly, hxDelta_grid, hobj⟩ :=
    exists_mem_nonnegPolyhedron_scaledIntPoints_dotProduct_le hA (P.g - P.B *ᵥ z) P.c hxBar
  refine ⟨xDelta, (P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron xDelta z hz).mpr hxDelta_poly,
    hxDelta_grid, Pi.intPoints_subset_scaledIntPoints Δ ℓ ⟨z, rfl⟩, ?_⟩
  simp only [MixedIntegerProblem.objective_mk]
  linarith

/-- **Lemma 4.2 (`lemma:optsol`, upgrade form, `section_decbranching.tex:310-313`)**:
if `A` is `Δ`-regular and `(x*, y*)` is an optimal solution of `(eq:MIP)` (without assuming
`P.lpRelaxation` is bounded), then there exists `x^{Δ*} ∈ 1/Δ ℤ^n` such that
`(x^{Δ*}, y*) ∈ X ∩ 1/Δ ℤ^{n+ℓ}` is also an optimal solution of `(eq:MIP)`. -/
theorem MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints_of_isOptimal {n ℓ m : Type*}
    [Finite m] [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    {Δ : ℕ} (hA : (P.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    {xyStar : (n → ℝ) × (ℓ → ℝ)} (hopt : P.IsOptimal xyStar) :
    ∃ xDelta : n → ℝ,
      P.IsOptimal (xDelta, xyStar.2) ∧
      xDelta ∈ Pi.scaledIntPoints Δ n ∧
      xyStar.2 ∈ Pi.scaledIntPoints Δ ℓ := by
  obtain ⟨hfeas₀, hopt₀⟩ := P.isOptimal_iff.mp hopt
  obtain ⟨xDelta, hfeas, hxgrid, hygrid, hobj⟩ :=
    P.exists_fiber_mem_scaledIntPoints_le hA hfeas₀
  exact ⟨xDelta, P.isOptimal_iff.mpr ⟨hfeas, fun uv huv ↦ hobj.trans (hopt₀ uv huv)⟩,
    hxgrid, hygrid⟩

/-- Boundedness of `P.lpRelaxation` implies `P.objective` is bounded below on
`P.feasibleSet`. -/
theorem MixedIntegerProblem.bddBelow_objective_of_isBounded_lpRelaxation {n ℓ m : Type*}
    [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    (hbdd : Bornology.IsBounded P.lpRelaxation) :
    BddBelow (P.objective '' P.feasibleSet) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : (n → ℝ) × (ℓ → ℝ))
  refine ⟨-(∑ j : n, |(P.c j : ℝ)| * R + ∑ j : ℓ, |(P.d j : ℝ)| * R), ?_⟩
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  have hball := Metric.mem_closedBall.mp (hR (P.mem_feasibleSet_iff.mp hxy).1)
  rw [dist_zero_right, Prod.norm_def, max_le_iff] at hball
  have hx_bound : |((fun j ↦ (P.c j : ℝ)) ⬝ᵥ x)| ≤ ∑ j : n, |(P.c j : ℝ)| * R :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans hball.1) (abs_nonneg _)
  have hy_bound : |((fun j ↦ (P.d j : ℝ)) ⬝ᵥ y)| ≤ ∑ j : ℓ, |(P.d j : ℝ)| * R :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs (y j) ▸ norm_le_pi_norm y j).trans hball.2) (abs_nonneg _)
  simp only [MixedIntegerProblem.objective_mk]
  linarith [(abs_le.mp hx_bound).1, (abs_le.mp hy_bound).1]

/-- **Existence of lattice-aligned optimal solutions (`lemma:optsol`,
`section_decbranching.tex:310-313`)**:
for any feasible mixed-integer linear problem `(eq:MIP)` whose objective is bounded below on
`P.feasibleSet` (without assuming `P.lpRelaxation` is bounded) and whose continuous constraint
matrix `A` is `Δ`-regular, there exists at least one optimal solution
`(x^{Δ*}, y^{Δ*}) ∈ X ∩ 1/Δ ℤ^{n+ℓ}`. -/
theorem MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints {n ℓ m : Type*}
    [Finite m] [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    {Δ : ℕ} (hA : (P.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    (hbdd : BddBelow (P.objective '' P.feasibleSet))
    (hne : P.feasibleSet.Nonempty) :
    ∃ xyStar : (n → ℝ) × (ℓ → ℝ),
      P.IsOptimal xyStar ∧
      xyStar.1 ∈ Pi.scaledIntPoints Δ n ∧
      xyStar.2 ∈ Pi.scaledIntPoints Δ ℓ := by
  classical
  let _ := Fintype.ofFinite m
  let M : Matrix (m ⊕ n ⊕ ℓ) (n ⊕ ℓ) ℝ := Matrix.of fun row col ↦
    match row, col with
    | Sum.inl i, Sum.inl j => -(P.A i j : ℝ)
    | Sum.inl i, Sum.inr j => -(P.B i j : ℝ)
    | Sum.inr (Sum.inl k), Sum.inl j => if k = j then -1 else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr k), Sum.inr j => if k = j then -1 else 0
  let rhs : (m ⊕ n ⊕ ℓ) → ℝ := Sum.elim (fun i ↦ -(P.g i : ℝ)) (fun _ ↦ 0)
  let I : Set (n ⊕ ℓ) := Set.range Sum.inr
  let S : Set ((n ⊕ ℓ) → ℝ) := PaperLib.Optimization.mixedIntFeasibleSet M I rhs
  have hM_rat : PaperLib.Matrix.IsRational M :=
    PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row col ↦ by
      rcases row with i | k | k <;> rcases col with j | j
      · exact ⟨-(P.A i j : ℚ), by simp [M]⟩
      · exact ⟨-(P.B i j : ℚ), by simp [M]⟩
      · by_cases h : k = j <;> [exact ⟨-1, by simp [M, h]⟩; exact ⟨0, by simp [M, h]⟩]
      · exact ⟨0, by simp [M]⟩
      · exact ⟨0, by simp [M]⟩
      · by_cases h : k = j <;> [exact ⟨-1, by simp [M, h]⟩; exact ⟨0, by simp [M, h]⟩]
  have hS_rep : Optimization.IsMilpRepresentable S :=
    Optimization.isMilpRepresentable_mixedIntFeasibleSet hM_rat I rhs
  have hmem_S : ∀ xy : (n → ℝ) × (ℓ → ℝ), Sum.elim xy.1 xy.2 ∈ S ↔ xy ∈ P.feasibleSet := by
    intro ⟨x, y⟩
    rw [PaperLib.Optimization.mem_mixedIntFeasibleSet_iff, P.mem_feasibleSet_iff,
      P.mem_lpRelaxation_iff, mem_intPoints_iff]
    constructor
    · rintro ⟨hMle, hint⟩
      refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩
      · have hi := hMle (Sum.inl i)
        simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at hi
        change (P.g i : ℝ) ≤ ∑ j : n, (P.A i j : ℝ) * x j + ∑ j : ℓ, (P.B i j : ℝ) * y j
        linarith
      · have hj := hMle (Sum.inr (Sum.inl j))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_const_zero,
          add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
        linarith
      · have hj := hMle (Sum.inr (Sum.inr j))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_const_zero,
          zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
        linarith
      · simpa using hint (Sum.inr j) ⟨j, rfl⟩
    · rintro ⟨⟨h1, h2, h3⟩, hint⟩
      refine ⟨?_, fun _ ⟨j, hj⟩ ↦ hj ▸ by simpa using hint j⟩
      rintro (i | k | k)
      · have hi := h1 i
        simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
        change (P.g i : ℝ) ≤ ∑ j : n, (P.A i j : ℝ) * x j + ∑ j : ℓ, (P.B i j : ℝ) * y j at hi
        linarith
      · have hk := h2 k
        simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith
      · have hk := h3 k
        simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith
  have hS_ne : S.Nonempty := by
    obtain ⟨xy, hxy⟩ := hne
    exact ⟨Sum.elim xy.1 xy.2, (hmem_S xy).mpr hxy⟩
  let c_cd : (n ⊕ ℓ) → ℝ := Sum.elim (fun j ↦ (P.c j : ℝ)) (fun j ↦ (P.d j : ℝ))
  have hc_eq : ∀ w : (n ⊕ ℓ) → ℝ,
      c_cd ⬝ᵥ w = P.objective (fun j ↦ w (Sum.inl j), fun j ↦ w (Sum.inr j)) := fun w ↦ by
    simp [c_cd, dotProduct, Fintype.sum_sum_type, MixedIntegerProblem.objective_mk]
  have hS_bdd : BddBelow ((c_cd ⬝ᵥ ·) '' S) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [hc_eq]
    have hw_eq : Sum.elim (fun j ↦ w (Sum.inl j)) (fun j ↦ w (Sum.inr j)) = w := by
      ext (i | j) <;> rfl
    exact hB ⟨(fun j ↦ w (Sum.inl j), fun j ↦ w (Sum.inr j)), (hmem_S _).mp (hw_eq.symm ▸ hw), rfl⟩
  obtain ⟨V, -, hV_sub, hV_att⟩ := hS_rep.exists_finset_isLeast_dotProduct hS_ne
  obtain ⟨wStar, hwStar_mem, hwStar_least⟩ := hV_att c_cd hS_bdd
  let xy₀ : (n → ℝ) × (ℓ → ℝ) := (fun j ↦ wStar (Sum.inl j), fun j ↦ wStar (Sum.inr j))
  have hwStar_eq : Sum.elim xy₀.1 xy₀.2 = wStar := by ext (i | j) <;> rfl
  have hopt₀ : P.IsOptimal xy₀ := by
    refine P.isOptimal_iff.mpr
      ⟨(hmem_S xy₀).mp (hwStar_eq.symm ▸ hV_sub hwStar_mem), fun uv huv ↦ ?_⟩
    have hle := hwStar_least.2 ⟨Sum.elim uv.1 uv.2, (hmem_S uv).mpr huv, rfl⟩
    have huv_eq : P.objective uv = c_cd ⬝ᵥ Sum.elim uv.1 uv.2 := by rw [hc_eq]; rfl
    rw [huv_eq, ← hc_eq wStar]
    exact hle
  obtain ⟨xDelta, hopt_delta, hxgrid, hygrid⟩ :=
    P.exists_isOptimal_mem_scaledIntPoints_of_isOptimal hA hopt₀
  exact ⟨(xDelta, xy₀.2), hopt_delta, hxgrid, hygrid⟩

/-! ### Lemma 4.3 (`lemma:rounding:ineq`) & Rounded `Δ`DB Branching Inequalities -/

private lemma sum_elim_mem_scaledIntPoints {Δ : ℕ} {n ℓ : Type*}
    {x : n → ℝ} (hx : x ∈ Pi.scaledIntPoints Δ n)
    {y : ℓ → ℝ} (hy : y ∈ Pi.scaledIntPoints Δ ℓ) :
    Sum.elim x y ∈ Pi.scaledIntPoints Δ (n ⊕ ℓ) := by
  rw [Pi.mem_scaledIntPoints_iff] at hx hy ⊢
  rintro (i | j)
  · exact hx i
  · exact hy j

private lemma sum_elim_dotProduct_sum_elim {n ℓ : Type*} [Fintype n] [Fintype ℓ]
    (u : n → ℤ) (w : ℓ → ℤ) (x : n → ℝ) (y : ℓ → ℝ) :
    (fun k : n ⊕ ℓ ↦ ((Sum.elim u w k : ℤ) : ℝ)) ⬝ᵥ Sum.elim x y =
      (fun i ↦ (u i : ℝ)) ⬝ᵥ x + (fun j ↦ (w j : ℝ)) ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- **Lemma 4.3(i) (`lemma:rounding:ineq`, `eq:ineq-tightened`,
`section_decbranching.tex:326-335`)**:
on `(x^Δ, y^Δ) ∈ 1/Δ ℤ^{n+ℓ}` with `0 < Δ` and integer vectors `u ∈ ℤ^n, w ∈ ℤ^ℓ`, the non-strict
inequality `uᵀ x^Δ + wᵀ y^Δ ≥ γ` is equivalent to `uᵀ x^Δ + wᵀ y^Δ ≥ ⌈Δ γ⌉ / Δ`. -/
theorem scaledIntPoints_pair_dotProduct_ge_iff {Δ : ℕ} (hΔ : 0 < Δ)
    {n ℓ : Type*} [Fintype n] [Fintype ℓ]
    {xDelta : n → ℝ} (hx : xDelta ∈ Pi.scaledIntPoints Δ n)
    {yDelta : ℓ → ℝ} (hy : yDelta ∈ Pi.scaledIntPoints Δ ℓ)
    (u : n → ℤ) (w : ℓ → ℤ) (γ : ℝ) :
    γ ≤ (fun i ↦ (u i : ℝ)) ⬝ᵥ xDelta + (fun j ↦ (w j : ℝ)) ⬝ᵥ yDelta ↔
      (⌈(Δ : ℝ) * γ⌉ : ℝ) / (Δ : ℝ) ≤
        (fun i ↦ (u i : ℝ)) ⬝ᵥ xDelta + (fun j ↦ (w j : ℝ)) ⬝ᵥ yDelta := by
  have hiff := Pi.scaledIntPoints_dotProduct_ge_iff hΔ
    (sum_elim_mem_scaledIntPoints hx hy) (Sum.elim u w) γ
  rwa [sum_elim_dotProduct_sum_elim] at hiff

/-- **Lemma 4.3(ii) (`lemma:rounding:ineq`, `eq:strict-ineq:epsilon`,
`section_decbranching.tex:336-346`)**:
on `(x^Δ, y^Δ) ∈ 1/Δ ℤ^{n+ℓ}` with `0 < Δ` and integer vectors `u ∈ ℤ^n, w ∈ ℤ^ℓ`, the strict
inequality `uᵀ x^Δ + wᵀ y^Δ > γ` is equivalent to `uᵀ x^Δ + wᵀ y^Δ ≥ (⌊Δ γ⌋ + 1) / Δ`. -/
theorem scaledIntPoints_pair_dotProduct_gt_iff {Δ : ℕ} (hΔ : 0 < Δ)
    {n ℓ : Type*} [Fintype n] [Fintype ℓ]
    {xDelta : n → ℝ} (hx : xDelta ∈ Pi.scaledIntPoints Δ n)
    {yDelta : ℓ → ℝ} (hy : yDelta ∈ Pi.scaledIntPoints Δ ℓ)
    (u : n → ℤ) (w : ℓ → ℤ) (γ : ℝ) :
    γ < (fun i ↦ (u i : ℝ)) ⬝ᵥ xDelta + (fun j ↦ (w j : ℝ)) ⬝ᵥ yDelta ↔
      ((⌊(Δ : ℝ) * γ⌋ + 1 : ℤ) : ℝ) / (Δ : ℝ) ≤
        (fun i ↦ (u i : ℝ)) ⬝ᵥ xDelta + (fun j ↦ (w j : ℝ)) ⬝ᵥ yDelta := by
  have hiff := Pi.scaledIntPoints_dotProduct_gt_iff hΔ
    (sum_elim_mem_scaledIntPoints hx hy) (Sum.elim u w) γ
  rwa [sum_elim_dotProduct_sum_elim] at hiff

/-- Ceiling-floor negation identity `-⌈f⌉ = ⌊-f⌋` (`section_decbranching.tex:360`). -/
private lemma neg_ceil_eq_floor_neg (f : ℝ) : -(⌈f⌉ : ℤ) = ⌊-f⌋ := by
  rw [Int.floor_neg]

/-- **Turned rounded linking-row inequality (`eq:branchingrule:DB:turned`,
`section_decbranching.tex:356-359`)**:
on `(x^Δ_q, y^Δ_q) ∈ 1/Δ ℤ^{n_q + ℓ_q}` with `0 < Δ`,
`A_q^{row,j} x^Δ_q + B_q^{row,j} y^Δ_q < rhs` is equivalent to
`-A_q^{row,j} x^Δ_q - B_q^{row,j} y^Δ_q ≥ (⌊Δ (-rhs)⌋ + 1) / Δ`. -/
theorem DecomposedMIP.blockRowVal_lt_iff_rounded_turned {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (q : Fin k)
    {xDeltaq : n q → ℝ} (hx : xDeltaq ∈ Pi.scaledIntPoints Δ (n q))
    {yDeltaq : ℓ q → ℝ} (hy : yDeltaq ∈ Pi.scaledIntPoints Δ (ℓ q))
    (j : mRow) (rhs : ℝ) :
    D.blockRowVal q xDeltaq yDeltaq j < rhs ↔
      ((⌊(Δ : ℝ) * (-rhs)⌋ + 1 : ℤ) : ℝ) / (Δ : ℝ) ≤ -D.blockRowVal q xDeltaq yDeltaq j := by
  have hiff := scaledIntPoints_pair_dotProduct_gt_iff hΔ hx hy
    (fun i ↦ -D.ARow q j i) (fun i ↦ -D.BRow q j i) (-rhs)
  have hdot :
      (fun i ↦ ((-D.ARow q j i : ℤ) : ℝ)) ⬝ᵥ xDeltaq +
      (fun i ↦ ((-D.BRow q j i : ℤ) : ℝ)) ⬝ᵥ yDeltaq =
        -D.blockRowVal q xDeltaq yDeltaq j := by
    simp [DecomposedMIP.blockRowVal_apply, mulVec, dotProduct, Finset.sum_neg_distrib]
    ring
  rw [hdot, neg_lt_neg_iff] at hiff
  exact hiff

/-- **Rounded linking-row inequality (`eq:branchingrule:DB`, `section_decbranching.tex:360-363`)**:
on `(x^Δ_q, y^Δ_q) ∈ 1/Δ ℤ^{n_q + ℓ_q}` with `0 < Δ`,
`A_q^{row,j} x^Δ_q + B_q^{row,j} y^Δ_q < rhs` is equivalent to
`A_q^{row,j} x^Δ_q + B_q^{row,j} y^Δ_q ≤ (⌈Δ rhs⌉ - 1) / Δ`. -/
theorem DecomposedMIP.blockRowVal_lt_iff_rounded {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (q : Fin k)
    {xDeltaq : n q → ℝ} (hx : xDeltaq ∈ Pi.scaledIntPoints Δ (n q))
    {yDeltaq : ℓ q → ℝ} (hy : yDeltaq ∈ Pi.scaledIntPoints Δ (ℓ q))
    (j : mRow) (rhs : ℝ) :
    D.blockRowVal q xDeltaq yDeltaq j < rhs ↔
      D.blockRowVal q xDeltaq yDeltaq j ≤ ((⌈(Δ : ℝ) * rhs⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ) := by
  rw [D.blockRowVal_lt_iff_rounded_turned hΔ q hx hy j rhs]
  have hceil : (⌊(Δ : ℝ) * (-rhs)⌋ + 1 : ℤ) = -(⌈(Δ : ℝ) * rhs⌉ - 1) := by
    have hmul : (Δ : ℝ) * (-rhs) = -((Δ : ℝ) * rhs) := by ring
    rw [hmul, ← neg_ceil_eq_floor_neg]
    ring
  rw [hceil, Int.cast_neg, neg_div, neg_le_neg_iff]

/-- **Rounded objective cut (`eq:branchingrule:DB:obj`, `section_decbranching.tex:365-370`)**:
on `(x^Δ_q, y^Δ_q) ∈ 1/Δ ℤ^{n_q + ℓ_q}` with `0 < Δ`,
`c_qᵀ x^Δ_q + d_qᵀ y^Δ_q ≥ z*_q` is equivalent to
`c_qᵀ x^Δ_q + d_qᵀ y^Δ_q ≥ ⌈Δ z*_q⌉ / Δ`. -/
theorem DecomposedMIP.blockObjective_ge_iff_rounded {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (q : Fin k)
    {xDeltaq : n q → ℝ} (hx : xDeltaq ∈ Pi.scaledIntPoints Δ (n q))
    {yDeltaq : ℓ q → ℝ} (hy : yDeltaq ∈ Pi.scaledIntPoints Δ (ℓ q))
    (zStarq : ℝ) :
    zStarq ≤ D.blockObjective q (xDeltaq, yDeltaq) ↔
      (⌈(Δ : ℝ) * zStarq⌉ : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xDeltaq, yDeltaq) := by
  simpa [DecomposedMIP.blockObjective_mk] using
    scaledIntPoints_pair_dotProduct_ge_iff hΔ hx hy (D.c q) (D.d q) zStarq

/-- Rounded `Δ`DB branching disjunction combining `(eq:branchingrule:DB:obj)` and
`(eq:branchingrule:DB)` (`section_decbranching.tex:361-369`). -/
def DecomposedMIP.RoundedDBBranchDisj {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) : Prop :=
  (⌈(Δ : ℝ) * zStarq⌉ : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xq, yq) ∨
    ∃ j : mRow, D.blockRowVal q xq yq j ≤
      ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ)

lemma DecomposedMIP.roundedDBBranchDisj_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.RoundedDBBranchDisj Δ q xLPq yLPq zStarq xq yq =
      ((⌈(Δ : ℝ) * zStarq⌉ : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j ≤
          ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ)) := by rfl

lemma DecomposedMIP.roundedDBBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.RoundedDBBranchDisj Δ q xLPq yLPq zStarq xq yq ↔
      (⌈(Δ : ℝ) * zStarq⌉ : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j ≤
          ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ) := Iff.rfl

/-- Reduced rounded `Δ`DB branching disjunction when block `q`'s subproblem is infeasible
(`section_decbranching.tex:376-379, 434-435`). -/
def DecomposedMIP.RoundedInfeasibleSubproblemBranchDisj {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) : Prop :=
  ∃ j : mRow, D.blockRowVal q xq yq j ≤
    ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ)

lemma DecomposedMIP.roundedInfeasibleSubproblemBranchDisj_def {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (Δ : ℕ) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.RoundedInfeasibleSubproblemBranchDisj Δ q xLPq yLPq xq yq =
      (∃ j : mRow, D.blockRowVal q xq yq j ≤
        ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ)) := by rfl

lemma DecomposedMIP.roundedInfeasibleSubproblemBranchDisj_iff {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.RoundedInfeasibleSubproblemBranchDisj Δ q xLPq yLPq xq yq ↔
      ∃ j : mRow, D.blockRowVal q xq yq j ≤
        ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ) := Iff.rfl

/-- Every point satisfying the rounded `Δ`DB branching disjunction satisfies the initial
strict disjunction `(eq:branchingrule:orig)`. -/
theorem DecomposedMIP.RoundedDBBranchDisj.origBranchDisj {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} (hΔ : 0 < Δ) {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ}
    (h : D.RoundedDBBranchDisj Δ q xLPq yLPq zStarq xq yq) :
    D.OrigBranchDisj q xLPq yLPq zStarq xq yq := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  rcases h with hobj | ⟨j, hj⟩
  · refine Or.inl (le_trans ?_ hobj)
    rw [le_div_iff₀ hΔ_pos, mul_comm]
    exact Int.le_ceil _
  · refine Or.inr ⟨j, lt_of_le_of_lt hj ?_⟩
    rw [div_lt_iff₀ hΔ_pos, Int.cast_sub, Int.cast_one, sub_lt_iff_lt_add]
    have hceil := Int.ceil_lt_add_one ((Δ : ℝ) * D.blockRowVal q xLPq yLPq j)
    nlinarith

/-- **Validity of rounded `Δ`DB branching on lattice points `(x^Δ, y^Δ) ∈ 1/Δ ℤ^{n+ℓ}`
(`section_decbranching.tex:355-370`)**:
any MIP-feasible solution `(x^Δ, y^Δ)` whose `q`-th block lies in `1/Δ ℤ^{n_q + ℓ_q}` (in
particular, any lattice-aligned optimal solution `(x^{Δ*}, y^{Δ*})` guaranteed by Lemma 4.2)
satisfies the rounded `Δ`DB branching disjunction. -/
theorem DecomposedMIP.roundedDBBranchDisj_of_mem_scaledIntPoints {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ) (zStarq : ℝ)
    (hz : ∀ uv ∈ D.subproblemFeasibleSet q xLPq yLPq, zStarq ≤ D.blockObjective q uv)
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hxy : xy ∈ D.feasibleSet)
    (hxgrid : xy.1 q ∈ Pi.scaledIntPoints Δ (n q))
    (hygrid : xy.2 q ∈ Pi.scaledIntPoints Δ (ℓ q)) :
    D.RoundedDBBranchDisj Δ q xLPq yLPq zStarq (xy.1 q) (xy.2 q) := by
  rcases D.origBranchDisj_of_mem_feasibleSet q xLPq yLPq zStarq hz hxy with hobj | ⟨j, hj⟩
  · exact Or.inl ((D.blockObjective_ge_iff_rounded hΔ q hxgrid hygrid zStarq).mp hobj)
  · exact Or.inr ⟨j, (D.blockRowVal_lt_iff_rounded hΔ q hxgrid hygrid j _).mp hj⟩

/-- **Validity of reduced rounded `Δ`DB branching when block `q`'s subproblem is infeasible
(`section_decbranching.tex:376-379, 434-435`)**. -/
theorem DecomposedMIP.roundedInfeasibleSubproblemBranchDisj_of_mem_scaledIntPoints {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) {Δ : ℕ} (hΔ : 0 < Δ) (q : Fin k)
    (xLPq : n q → ℝ) (yLPq : ℓ q → ℝ)
    (hempty : D.subproblemFeasibleSet q xLPq yLPq = ∅)
    {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} (hxy : xy ∈ D.feasibleSet)
    (hxgrid : xy.1 q ∈ Pi.scaledIntPoints Δ (n q))
    (hygrid : xy.2 q ∈ Pi.scaledIntPoints Δ (ℓ q)) :
    D.RoundedInfeasibleSubproblemBranchDisj Δ q xLPq yLPq (xy.1 q) (xy.2 q) := by
  obtain ⟨j, hj⟩ := D.infeasibleSubproblemBranchDisj_of_block_feasible q xLPq yLPq hempty
    (xy.1 q) (xy.2 q) (hxy.1.1 q) (hxy.1.2.2.1 q) (hxy.1.2.2.2 q) (hxy.2 q)
  exact ⟨j, (D.blockRowVal_lt_iff_rounded hΔ q hxgrid hygrid j _).mp hj⟩

end Papers.arxiv_2410_22147
