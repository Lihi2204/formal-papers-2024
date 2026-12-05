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

- `\label{eq:DB:orig}` (`section_decbranching.tex:14-47`): `DecomposedMIP`,
  `DecomposedMIP.toMixedIntegerProblem`, `DecomposedMIP.lpRelaxation`,
  `DecomposedMIP.feasibleSet`, `DecomposedMIP.IsOptimal`.
- `\label{eq:DB:reform}` (`section_decbranching.tex:54-62`): `DecomposedMIP.reformFeasibleSet`,
  `DecomposedMIP.mem_feasibleSet_iff_exists_reformFeasibleSet`,
  `DecomposedMIP.isOptimal_iff_exists_isReformOptimal`.
- `\label{eq:DB:subproblem}` (`section_decbranching.tex:66-88`):
  `DecomposedMIP.subproblemFeasibleSet`, `DecomposedMIP.isOptimal_of_lpRelaxation_intPoints`,
  `DecomposedMIP.self_mem_subproblemFeasibleSet_of_intPoints`,
  `DecomposedMIP.isOptimal_of_subproblem_objectives_le`.
- `\label{eq:branchingrule:orig}`, `\label{eq:epsreform}` (`section_decbranching.tex:94-111`):
  `DecomposedMIP.OrigBranchDisj`, `DecomposedMIP.InfeasibleSubproblemBranchDisj`,
  `DecomposedMIP.EpsBranchDisj`, `DecomposedMIP.int_blockRowVal_lt_iff_floor_sub_eps`,
  `DecomposedMIP.origBranchDisj_of_block_feasible`, `DecomposedMIP.not_origBranchDisj_self`.
- `\label{lemma:optsol}` (`section_decbranching.tex:293-313`):
  `MixedIntegerProblem.exists_fiber_mem_scaledIntPoints_le`,
  `MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints_of_isOptimal`,
  `MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints`.
- `\label{lemma:rounding:ineq}` (`section_decbranching.tex:321-350`):
  `scaledIntPoints_pair_dotProduct_ge_iff`, `scaledIntPoints_pair_dotProduct_gt_iff`.
- `\label{eq:branchingrule:DB:turned}`,
  `\label{eq:branchingrule:DB:obj}` (`section_decbranching.tex:355-370`):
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
  A_row : ∀ q, Matrix mRow (n q) ℤ
  /-- Linking-row matrix `B_q^{row} ∈ ℤ^{m^{row} × ℓ_q}` on integer variables. -/
  B_row : ∀ q, Matrix mRow (ℓ q) ℤ
  /-- Linking-row right-hand side vector `g^{row} ∈ ℤ^{m^{row}}`. -/
  g_row : mRow → ℤ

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
    | Sum.inr jRow => D.A_row col.1 jRow col.2
  B := Matrix.of fun row col ↦ match row with
    | Sum.inl ⟨q₁, i⟩ => if h : q₁ = col.1 then D.B q₁ i (h ▸ col.2) else 0
    | Sum.inr jRow => D.B_row col.1 jRow col.2
  g := Sum.elim (fun p ↦ D.g p.1 p.2) D.g_row

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_c {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (j : n q) :
    D.toMixedIntegerProblem.c ⟨q, j⟩ = D.c q j := by
  rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_d {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (j : ℓ q) :
    D.toMixedIntegerProblem.d ⟨q, j⟩ = D.d q j := by
  rfl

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
    D.toMixedIntegerProblem.A (Sum.inr jRow) ⟨q, j⟩ = D.A_row q jRow j := by
  rfl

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
    D.toMixedIntegerProblem.B (Sum.inr jRow) ⟨q, j⟩ = D.B_row q jRow j := by
  rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_g_inl {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (i : m q) :
    D.toMixedIntegerProblem.g (Sum.inl ⟨q, i⟩) = D.g q i := by
  rfl

@[simp]
lemma DecomposedMIP.toMixedIntegerProblem_g_inr {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    (D : DecomposedMIP k n ℓ m mRow) (jRow : mRow) :
    D.toMixedIntegerProblem.g (Sum.inr jRow) = D.g_row jRow := by
  rfl

/-- Block objective contribution `c_qᵀ x_q + d_qᵀ y_q` of block `q`. -/
def DecomposedMIP.blockObjective {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xyq : (n q → ℝ) × (ℓ q → ℝ)) : ℝ :=
  (fun j ↦ (D.c q j : ℝ)) ⬝ᵥ xyq.1 + (fun j ↦ (D.d q j : ℝ)) ⬝ᵥ xyq.2

lemma DecomposedMIP.blockObjective_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xyq : (n q → ℝ) × (ℓ q → ℝ)) :
    D.blockObjective q xyq =
      (fun j ↦ (D.c q j : ℝ)) ⬝ᵥ xyq.1 + (fun j ↦ (D.d q j : ℝ)) ⬝ᵥ xyq.2 := by
  rfl

@[simp]
lemma DecomposedMIP.blockObjective_mk {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.blockObjective q (xq, yq) =
      (fun j ↦ (D.c q j : ℝ)) ⬝ᵥ xq + (fun j ↦ (D.d q j : ℝ)) ⬝ᵥ yq := by
  rfl

/-- Total objective `∑_{q ∈ [k]} (c_qᵀ x_q + d_qᵀ y_q)` of `(eq:DB:orig)`. -/
def DecomposedMIP.objective {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) : ℝ :=
  ∑ q : Fin k, D.blockObjective q (x q, y q)

lemma DecomposedMIP.objective_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (x : ∀ q, n q → ℝ) (y : ∀ q, ℓ q → ℝ) :
    D.objective x y = ∑ q : Fin k, D.blockObjective q (x q, y q) := by
  rfl

/-- LP relaxation feasible set of `(eq:DB:orig)` (`section_decbranching.tex:43-45, 65`). -/
def DecomposedMIP.lpRelaxation {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) : Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  {xy |
    (∀ q i, (D.g q i : ℝ) ≤
      ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
      ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i) ∧
    (∀ j, (D.g_row j : ℝ) ≤ ∑ q : Fin k,
      (((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
       ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)) ∧
    (∀ q j, 0 ≤ xy.1 q j) ∧ (∀ q j, 0 ≤ xy.2 q j)}

lemma DecomposedMIP.lpRelaxation_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    D.lpRelaxation =
      {xy |
        (∀ q i, (D.g q i : ℝ) ≤
          ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
          ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i) ∧
        (∀ j, (D.g_row j : ℝ) ≤ ∑ q : Fin k,
          (((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
           ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)) ∧
        (∀ q j, 0 ≤ xy.1 q j) ∧ (∀ q j, 0 ≤ xy.2 q j)} := by
  rfl

@[simp]
lemma DecomposedMIP.mem_lpRelaxation_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    xy ∈ D.lpRelaxation ↔
      (∀ q i, (D.g q i : ℝ) ≤
        ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) i +
        ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) i) ∧
      (∀ j, (D.g_row j : ℝ) ≤ ∑ q : Fin k,
        (((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.1 q) j +
         ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xy.2 q) j)) ∧
      (∀ q j, 0 ≤ xy.1 q j) ∧ (∀ q j, 0 ≤ xy.2 q j) := by
  rfl

/-- Mixed-integer feasible set of `(eq:DB:orig)` (`section_decbranching.tex:43-45`). -/
def DecomposedMIP.feasibleSet {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) : Set ((∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)) :=
  {xy ∈ D.lpRelaxation | ∀ q, xy.2 q ∈ intPoints (ℓ q)}

lemma DecomposedMIP.feasibleSet_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) :
    D.feasibleSet = {xy ∈ D.lpRelaxation | ∀ q, xy.2 q ∈ intPoints (ℓ q)} := by
  rfl

@[simp]
lemma DecomposedMIP.mem_feasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {xy : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ)} :
    xy ∈ D.feasibleSet ↔ xy ∈ D.lpRelaxation ∧ ∀ q, xy.2 q ∈ intPoints (ℓ q) := by
  rfl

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
      ∑ q : Fin k, ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ x q) jRow := by
  simp only [DecomposedMIP.toMixedIntegerProblem, mulVec, dotProduct, map_apply, of_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma toMixedIntegerProblem_mulVec_inr_B {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (ℓ q)] (D : DecomposedMIP k n ℓ m mRow) (y : ∀ q, ℓ q → ℝ) (jRow : mRow) :
    ((D.toMixedIntegerProblem.B.map (Int.cast : ℤ → ℝ)) *ᵥ sigmaPack y) (Sum.inr jRow) =
      ∑ q : Fin k, ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ y q) jRow := by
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
      ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) j +
      ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) j) ∧
    (∀ j, (D.g_row j : ℝ) ≤ ∑ q : Fin k, xyp.2.2 q j) ∧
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
          ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) j +
          ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) j) ∧
        (∀ j, (D.g_row j : ℝ) ≤ ∑ q : Fin k, xyp.2.2 q j) ∧
        (∀ q j, 0 ≤ xyp.1 q j) ∧ (∀ q j, 0 ≤ xyp.2.1 q j) ∧
        (∀ q, xyp.2.1 q ∈ intPoints (ℓ q))} := by
  rfl

@[simp]
lemma DecomposedMIP.mem_reformFeasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow}
    {xyp : (∀ q, n q → ℝ) × (∀ q, ℓ q → ℝ) × (Fin k → mRow → ℝ)} :
    xyp ∈ D.reformFeasibleSet ↔
      (∀ q i, (D.g q i : ℝ) ≤
        ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) i +
        ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) i) ∧
      (∀ q j, xyp.2.2 q j ≤
        ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.1 q) j +
        ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ xyp.2.1 q) j) ∧
      (∀ j, (D.g_row j : ℝ) ≤ ∑ q : Fin k, xyp.2.2 q j) ∧
      (∀ q j, 0 ≤ xyp.1 q j) ∧ (∀ q j, 0 ≤ xyp.2.1 q j) ∧
      (∀ q, xyp.2.1 q ∈ intPoints (ℓ q)) := by
  rfl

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
      ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ x q) j +
      ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ y q) j, ?_⟩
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
  ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xq) + ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ yq)

lemma DecomposedMIP.blockRowVal_def {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) :
    D.blockRowVal q xq yq =
      ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xq) + ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ yq) := by
  rfl

@[simp]
lemma DecomposedMIP.blockRowVal_apply {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    (D : DecomposedMIP k n ℓ m mRow) (q : Fin k) (xq : n q → ℝ) (yq : ℓ q → ℝ) (j : mRow) :
    D.blockRowVal q xq yq j =
      ((D.A_row q).map (Int.cast : ℤ → ℝ) *ᵥ xq) j +
      ((D.B_row q).map (Int.cast : ℤ → ℝ) *ᵥ yq) j := by
  rfl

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
        (∀ j, 0 ≤ xyq.1 j) ∧ (∀ j, 0 ≤ xyq.2 j) ∧ xyq.2 ∈ intPoints (ℓ q)} := by
  rfl

@[simp]
lemma DecomposedMIP.mem_subproblemFeasibleSet_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k} {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ}
    {xyq : (n q → ℝ) × (ℓ q → ℝ)} :
    xyq ∈ D.subproblemFeasibleSet q xLPq yLPq ↔
      (∀ i, (D.g q i : ℝ) ≤
        ((D.A q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.1) i +
        ((D.B q).map (Int.cast : ℤ → ℝ) *ᵥ xyq.2) i) ∧
      (∀ j, D.blockRowVal q xLPq yLPq j ≤ D.blockRowVal q xyq.1 xyq.2 j) ∧
      (∀ j, 0 ≤ xyq.1 j) ∧ (∀ j, 0 ≤ xyq.2 j) ∧ xyq.2 ∈ intPoints (ℓ q) := by
  rfl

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
        ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j) := by
  rfl

@[simp]
lemma DecomposedMIP.origBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.OrigBranchDisj q xLPq yLPq zStarq xq yq ↔
      zStarq ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j := by
  rfl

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
      (∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j) := by
  rfl

@[simp]
lemma DecomposedMIP.infeasibleSubproblemBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*}
    {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.InfeasibleSubproblemBranchDisj q xLPq yLPq xq yq ↔
      ∃ j : mRow, D.blockRowVal q xq yq j < D.blockRowVal q xLPq yLPq j := by
  rfl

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
        ∃ j : mRow, D.blockRowVal q xq yq j ≤ D.blockRowVal q xLPq yLPq j - ε) := by
  rfl

@[simp]
lemma DecomposedMIP.epsBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq ε : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.EpsBranchDisj q xLPq yLPq zStarq ε xq yq ↔
      zStarq ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j ≤ D.blockRowVal q xLPq yLPq j - ε := by
  rfl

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
    · rw [hmul_inl]
      have hrhs : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
      rw [hrhs]
      exact neg_le_neg (h1 i)
    · rw [hmul_inr]
      have hrhs : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
      rw [hrhs]
      exact neg_nonpos.mpr (h2 j)
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := h (Sum.inl i)
      have hrhs : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
      rw [hmul_inl, hrhs] at hi
      exact neg_le_neg_iff.mp hi
    · have hj := h (Sum.inr j)
      have hrhs : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
      rw [hmul_inr, hrhs] at hj
      exact neg_nonpos.mp hj

private lemma convexHull_extremePoints_nonnegPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (hbdd : Bornology.IsBounded (nonnegPolyhedron A b)) :
    convexHull ℝ (Set.extremePoints ℝ (nonnegPolyhedron A b)) = nonnegPolyhedron A b := by
  classical
  rw [nonnegPolyhedron_eq_halfspacePolyhedron] at hbdd ⊢
  exact Matrix.convexHull_extremePoints_halfspacePolyhedron hbdd

private lemma finite_extremePoints_nonnegPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    (Set.extremePoints ℝ (nonnegPolyhedron A b)).Finite := by
  classical
  rw [nonnegPolyhedron_eq_halfspacePolyhedron]
  exact Matrix.finite_extremePoints_halfspacePolyhedron _ _

/-- **Fiber-vertex rounding lemma (`section_decbranching.tex:293-308`)**:
given a `Δ`-regular matrix `A ∈ ℤ^{m × n}`, integer vector `b ∈ ℤ^m`, linear objective `c ∈ ℤ^n`,
and a point `xBar ∈ P(A, b)` where `P(A, b)` is bounded, there exists a vertex
`xDelta ∈ P(A, b) ∩ 1/Δ ℤ^n` with `cᵀ xDelta ≤ cᵀ xBar`. -/
theorem exists_mem_nonnegPolyhedron_scaledIntPoints_dotProduct_le {m n : Type*}
    [Finite m] [Fintype n] {Δ : ℕ} {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) (b : m → ℤ) (c : n → ℤ)
    (hbdd : Bornology.IsBounded (nonnegPolyhedron A b))
    {xBar : n → ℝ} (hxBar : xBar ∈ nonnegPolyhedron A b) :
    ∃ xDelta : n → ℝ,
      xDelta ∈ nonnegPolyhedron A b ∧
      xDelta ∈ Pi.scaledIntPoints Δ n ∧
      (fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ xBar := by
  have hconv := convexHull_extremePoints_nonnegPolyhedron A b hbdd
  have hfin := finite_extremePoints_nonnegPolyhedron A b
  let S : Finset (n → ℝ) := hfin.toFinset
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hext_empty : Set.extremePoints ℝ (nonnegPolyhedron A b) = ∅ := by
      ext x
      simpa [S] using Finset.eq_empty_iff_forall_notMem.mp hempty x
    rw [hext_empty, convexHull_empty] at hconv
    rw [← hconv] at hxBar
    exact hxBar
  obtain ⟨xDelta, hxDelta_mem, hxDelta_min⟩ :=
    Finset.exists_min_image S (fun x ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) hS_ne
  have hxDelta_ext : xDelta ∈ Set.extremePoints ℝ (nonnegPolyhedron A b) :=
    hfin.mem_toFinset.mp hxDelta_mem
  have hxDelta_grid : xDelta ∈ Pi.scaledIntPoints Δ n := by
    rw [nonnegPolyhedron_def] at hxDelta_ext
    exact hA.extremePoints_nonnegHalfspace_subset_scaledIntPoints b hxDelta_ext
  refine ⟨xDelta, hxDelta_ext.1, hxDelta_grid, ?_⟩
  let H : Set (n → ℝ) :=
    {x | (fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change (fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ (a • x + b • y)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      (fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta
          = (a + b) * ((fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta) := by rw [hab, one_mul]
      _ = a * ((fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta) + b * ((fun j ↦ (c j : ℝ)) ⬝ᵥ xDelta) := by ring
      _ ≤ a * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x) + b * ((fun j ↦ (c j : ℝ)) ⬝ᵥ y) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hext_sub_H : Set.extremePoints ℝ (nonnegPolyhedron A b) ⊆ H := fun x hx ↦
    hxDelta_min x (hfin.mem_toFinset.mpr hx)
  have hsub : convexHull ℝ (Set.extremePoints ℝ (nonnegPolyhedron A b)) ⊆ H :=
    convexHull_min hext_sub_H hH_conv
  rw [hconv] at hsub
  exact hsub hxBar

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
given a MIP-feasible solution `(xBar, yBar) ∈ P.feasibleSet` with `A` `Δ`-regular and bounded
LP relaxation, there exists `xDelta ∈ 1/Δ ℤ^n` such that `(xDelta, yBar) ∈ P.feasibleSet ∩
1/Δ ℤ^{n+ℓ}` and `cᵀ xDelta + dᵀ yBar ≤ cᵀ xBar + dᵀ yBar`. -/
theorem MixedIntegerProblem.exists_fiber_mem_scaledIntPoints_le {n ℓ m : Type*}
    [Finite m] [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    {Δ : ℕ} (hA : (P.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    (hbdd : Bornology.IsBounded P.lpRelaxation)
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
    exists_mem_nonnegPolyhedron_scaledIntPoints_dotProduct_le hA (P.g - P.B *ᵥ z) P.c
      (P.isBounded_fiber_of_isBounded_lpRelaxation hbdd z hz) hxBar
  refine ⟨xDelta, (P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron xDelta z hz).mpr hxDelta_poly,
    hxDelta_grid, Pi.intPoints_subset_scaledIntPoints Δ ℓ ⟨z, rfl⟩, ?_⟩
  simp only [MixedIntegerProblem.objective_mk]
  linarith

/-- **Lemma 4.2 (`lemma:optsol`, upgrade form, `section_decbranching.tex:310-313`)**:
if `A` is `Δ`-regular, `P.lpRelaxation` is bounded, and `(x*, y*)` is an optimal solution of
`(eq:MIP)`, then there exists `x^{Δ*} ∈ 1/Δ ℤ^n` such that `(x^{Δ*}, y*) ∈ X ∩ 1/Δ ℤ^{n+ℓ}`
is also an optimal solution of `(eq:MIP)`. -/
theorem MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints_of_isOptimal {n ℓ m : Type*}
    [Finite m] [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    {Δ : ℕ} (hA : (P.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    (hbdd : Bornology.IsBounded P.lpRelaxation)
    {xyStar : (n → ℝ) × (ℓ → ℝ)} (hopt : P.IsOptimal xyStar) :
    ∃ xDelta : n → ℝ,
      P.IsOptimal (xDelta, xyStar.2) ∧
      xDelta ∈ Pi.scaledIntPoints Δ n ∧
      xyStar.2 ∈ Pi.scaledIntPoints Δ ℓ := by
  obtain ⟨hfeas₀, hopt₀⟩ := P.isOptimal_iff.mp hopt
  obtain ⟨xDelta, hfeas, hxgrid, hygrid, hobj⟩ :=
    P.exists_fiber_mem_scaledIntPoints_le hA hbdd hfeas₀
  exact ⟨xDelta, P.isOptimal_iff.mpr ⟨hfeas, fun uv huv ↦ hobj.trans (hopt₀ uv huv)⟩,
    hxgrid, hygrid⟩

/-- **Unconditional existence of lattice-aligned optimal solutions (`lemma:optsol`,
`section_decbranching.tex:310-313`)**:
for a feasible mixed-integer linear problem `(eq:MIP)` with bounded LP relaxation and
`Δ`-regular continuous constraint matrix `A`, there exists at least one optimal solution
`(x^{Δ*}, y^{Δ*}) ∈ X ∩ 1/Δ ℤ^{n+ℓ}`. -/
theorem MixedIntegerProblem.exists_isOptimal_mem_scaledIntPoints {n ℓ m : Type*}
    [Finite m] [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    {Δ : ℕ} (hA : (P.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ)
    (hbdd : Bornology.IsBounded P.lpRelaxation)
    (hne : P.feasibleSet.Nonempty) :
    ∃ xyStar : (n → ℝ) × (ℓ → ℝ),
      P.IsOptimal xyStar ∧
      xyStar.1 ∈ Pi.scaledIntPoints Δ n ∧
      xyStar.2 ∈ Pi.scaledIntPoints Δ ℓ := by
  classical
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : (n → ℝ) × (ℓ → ℝ))
  let U : ℤ := max 0 ⌊R⌋
  let box : Finset (ℓ → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc 0 U
  let Z_feas : Finset (ℓ → ℤ) :=
    box.filter fun z ↦ (nonnegPolyhedron P.A (P.g - P.B *ᵥ z)).Nonempty
  have hZ_ne : Z_feas.Nonempty := by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hne
    obtain ⟨hlp₀, ⟨z₀, rfl⟩⟩ := P.mem_feasibleSet_iff.mp hxy₀
    have hlp₀' := P.mem_lpRelaxation_iff.mp hlp₀
    have hz₀_nonneg : ∀ j, 0 ≤ z₀ j := fun j ↦ Int.cast_nonneg_iff.mp (hlp₀'.2.2 j)
    have hz₀_box : z₀ ∈ box := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      refine ⟨hz₀_nonneg j, le_trans ?_ (le_max_right 0 ⌊R⌋)⟩
      rw [Int.le_floor]
      have hball := Metric.mem_closedBall.mp (hR hlp₀)
      rw [dist_zero_right, Prod.norm_def, max_le_iff] at hball
      have hcoord : ‖(z₀ j : ℝ)‖ ≤ ‖fun k ↦ (z₀ k : ℝ)‖ :=
        norm_le_pi_norm (f := fun k ↦ (z₀ k : ℝ)) j
      rw [Real.norm_of_nonneg (Int.cast_nonneg_iff.mpr (hz₀_nonneg j))] at hcoord
      exact hcoord.trans hball.2
    have hpoly_ne : (nonnegPolyhedron P.A (P.g - P.B *ᵥ z₀)).Nonempty :=
      ⟨x₀, (P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron x₀ z₀ hz₀_nonneg).mp hxy₀⟩
    exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_box, hpoly_ne⟩⟩
  have hz_nonneg : ∀ z ∈ Z_feas, ∀ j, 0 ≤ z j := by
    intro z hz j
    have hbox := (Finset.mem_filter.mp hz).1
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox j)).1
  have hchoose : ∀ z : ℓ → ℤ, ∃ x : n → ℝ,
      z ∈ Z_feas →
        x ∈ nonnegPolyhedron P.A (P.g - P.B *ᵥ z) ∧
        x ∈ Pi.scaledIntPoints Δ n ∧
        ∀ x' ∈ nonnegPolyhedron P.A (P.g - P.B *ᵥ z),
          (fun j ↦ (P.c j : ℝ)) ⬝ᵥ x ≤ (fun j ↦ (P.c j : ℝ)) ⬝ᵥ x' := by
    intro z
    by_cases hz : z ∈ Z_feas
    · obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hz).2
      have hconv := convexHull_extremePoints_nonnegPolyhedron P.A (P.g - P.B *ᵥ z)
        (P.isBounded_fiber_of_isBounded_lpRelaxation hbdd z (hz_nonneg z hz))
      have hfin := finite_extremePoints_nonnegPolyhedron P.A (P.g - P.B *ᵥ z)
      let S : Finset (n → ℝ) := hfin.toFinset
      have hS_ne : S.Nonempty := by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        have hext_empty : Set.extremePoints ℝ (nonnegPolyhedron P.A (P.g - P.B *ᵥ z)) = ∅ := by
          ext u
          simpa [S] using Finset.eq_empty_iff_forall_notMem.mp hnot u
        rw [hext_empty, convexHull_empty] at hconv
        rw [← hconv] at hx₀
        exact hx₀
      obtain ⟨xMin, hxMin_mem, hxMin_le⟩ :=
        Finset.exists_min_image S (fun x ↦ (fun j ↦ (P.c j : ℝ)) ⬝ᵥ x) hS_ne
      have hxMin_ext : xMin ∈ Set.extremePoints ℝ (nonnegPolyhedron P.A (P.g - P.B *ᵥ z)) :=
        hfin.mem_toFinset.mp hxMin_mem
      have hxMin_grid : xMin ∈ Pi.scaledIntPoints Δ n := by
        rw [nonnegPolyhedron_def] at hxMin_ext
        exact hA.extremePoints_nonnegHalfspace_subset_scaledIntPoints _ hxMin_ext
      refine ⟨xMin, fun _ ↦ ⟨hxMin_ext.1, hxMin_grid, fun x' hx' ↦ ?_⟩⟩
      let H : Set (n → ℝ) :=
        {x | (fun j ↦ (P.c j : ℝ)) ⬝ᵥ xMin ≤ (fun j ↦ (P.c j : ℝ)) ⬝ᵥ x}
      have hH_conv : Convex ℝ H := by
        intro u hu v hv a b ha hb hab
        change (fun j ↦ (P.c j : ℝ)) ⬝ᵥ xMin ≤ (fun j ↦ (P.c j : ℝ)) ⬝ᵥ (a • u + b • v)
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc
          (fun j ↦ (P.c j : ℝ)) ⬝ᵥ xMin
              = (a + b) * ((fun j ↦ (P.c j : ℝ)) ⬝ᵥ xMin) := by rw [hab, one_mul]
          _ = a * ((fun j ↦ (P.c j : ℝ)) ⬝ᵥ xMin) + b * ((fun j ↦ (P.c j : ℝ)) ⬝ᵥ xMin) := by ring
          _ ≤ a * ((fun j ↦ (P.c j : ℝ)) ⬝ᵥ u) + b * ((fun j ↦ (P.c j : ℝ)) ⬝ᵥ v) :=
              add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      have hsub : convexHull ℝ (Set.extremePoints ℝ (nonnegPolyhedron P.A (P.g - P.B *ᵥ z))) ⊆ H :=
        convexHull_min (fun u hu ↦ hxMin_le u (hfin.mem_toFinset.mpr hu)) hH_conv
      rw [hconv] at hsub
      exact hsub hx'
    · exact ⟨0, fun h ↦ False.elim (hz h)⟩
  choose xOf hxOf using hchoose
  let cand : (ℓ → ℤ) → (n → ℝ) × (ℓ → ℝ) := fun z ↦ (xOf z, fun j ↦ (z j : ℝ))
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    Finset.exists_min_image Z_feas (fun z ↦ P.objective (cand z)) hZ_ne
  obtain ⟨hxStar_poly, hxStar_grid, hxStar_opt⟩ := hxOf zStar hzStar_mem
  refine ⟨cand zStar, P.isOptimal_iff.mpr ⟨(P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron
      _ zStar (hz_nonneg zStar hzStar_mem)).mpr hxStar_poly, fun uv huv ↦ ?_⟩,
    hxStar_grid, Pi.intPoints_subset_scaledIntPoints Δ ℓ ⟨zStar, rfl⟩⟩
  obtain ⟨hlp_uv, ⟨z', hz'⟩⟩ := P.mem_feasibleSet_iff.mp huv
  have huv_eq : uv = (uv.1, fun j ↦ (z' j : ℝ)) := Prod.ext rfl hz'.symm
  rw [huv_eq] at huv hlp_uv ⊢
  have hlp_uv' := P.mem_lpRelaxation_iff.mp hlp_uv
  have hz'_nonneg : ∀ j, 0 ≤ z' j := fun j ↦ Int.cast_nonneg_iff.mp (hlp_uv'.2.2 j)
  have hz'_mem : z' ∈ Z_feas := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_,
      ⟨uv.1, (P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron uv.1 z' hz'_nonneg).mp huv⟩⟩
    refine ⟨hz'_nonneg j, le_trans ?_ (le_max_right 0 ⌊R⌋)⟩
    rw [Int.le_floor]
    have hball := Metric.mem_closedBall.mp (hR hlp_uv)
    rw [dist_zero_right, Prod.norm_def, max_le_iff] at hball
    have hcoord : ‖(z' j : ℝ)‖ ≤ ‖fun k ↦ (z' k : ℝ)‖ :=
      norm_le_pi_norm (f := fun k ↦ (z' k : ℝ)) j
    rw [Real.norm_of_nonneg (Int.cast_nonneg_iff.mpr (hz'_nonneg j))] at hcoord
    exact hcoord.trans hball.2
  obtain ⟨_, _, hx'_opt⟩ := hxOf z' hz'_mem
  have h1 := hzStar_min z' hz'_mem
  have h2 : P.objective (cand z') ≤ P.objective (uv.1, fun j ↦ (z' j : ℝ)) := by
    simp only [cand, MixedIntegerProblem.objective_mk]
    linarith [hx'_opt uv.1 ((P.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron uv.1 z'
      hz'_nonneg).mp huv)]
  exact h1.trans h2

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
    (fun i ↦ -D.A_row q j i) (fun i ↦ -D.B_row q j i) (-rhs)
  have hdot :
      (fun i ↦ ((-D.A_row q j i : ℤ) : ℝ)) ⬝ᵥ xDeltaq +
      (fun i ↦ ((-D.B_row q j i : ℤ) : ℝ)) ⬝ᵥ yDeltaq =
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
          ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ)) := by
  rfl

@[simp]
lemma DecomposedMIP.roundedDBBranchDisj_iff {k : ℕ} {n ℓ m : Fin k → Type*} {mRow : Type*}
    [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ} {zStarq : ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.RoundedDBBranchDisj Δ q xLPq yLPq zStarq xq yq ↔
      (⌈(Δ : ℝ) * zStarq⌉ : ℝ) / (Δ : ℝ) ≤ D.blockObjective q (xq, yq) ∨
        ∃ j : mRow, D.blockRowVal q xq yq j ≤
          ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ) := by
  rfl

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
        ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ)) := by
  rfl

@[simp]
lemma DecomposedMIP.roundedInfeasibleSubproblemBranchDisj_iff {k : ℕ}
    {n ℓ m : Fin k → Type*} {mRow : Type*} [∀ q, Fintype (n q)] [∀ q, Fintype (ℓ q)]
    {D : DecomposedMIP k n ℓ m mRow} {Δ : ℕ} {q : Fin k}
    {xLPq : n q → ℝ} {yLPq : ℓ q → ℝ}
    {xq : n q → ℝ} {yq : ℓ q → ℝ} :
    D.RoundedInfeasibleSubproblemBranchDisj Δ q xLPq yLPq xq yq ↔
      ∃ j : mRow, D.blockRowVal q xq yq j ≤
        ((⌈(Δ : ℝ) * D.blockRowVal q xLPq yLPq j⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ) := by
  rfl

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
