module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 2, Preliminary test", arXiv:2405.16613, https://arxiv.org/abs/2405.16613.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2405_16613.Defs
public import Papers.arxiv_2405_16613.Rules

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

/-!
# Sections 6–7: Integer Matrix Representation, I/O Binding Matrices, and Structural Equivalence

Formalizes the integer array representation of PECR programs (Section 6), the isolated-label
I/O matrix decomposition, I/O binding matrices, binary I/O binding matrix templates, and
structural equivalence (Section 7) of G. Pantelis, *RA: A machine based rational agent, Part 2,
Preliminary test* (`arXiv:2405.16613`), using canonical Mathlib `Matrix`.

## Main definitions

- `encodeTerm`, `programMatrix`, `ioMatrix`: integer matrix and I/O matrix representations of
  programs with `nx = 2, ny = 1` (Section 6).
- `isolatedMatrix`, `nonzeroLabels`, `entryCount`, `IsBindingLabel`: I/O matrix decomposition
  and binding-matrix characterization (Section 7).
- `TemplateTag`, `BinaryTemplate`, `bindingTemplates`, `StructEquiv`: binary I/O binding matrix
  templates and structural equivalence (Section 7).

## Main results

- `sum_isolatedMatrix_eq`: every finite `ℕ`-valued matrix equals the matrix sum of its
  isolated-label matrices (Section 7, `paper.md:412`).
- `structEquiv_refl`, `structEquiv_symm`, `structEquiv_trans`, `structEquiv_of_labelMap`:
  structural equivalence is an equivalence relation invariant under variable-label renamings.
- `same_partition_of_structEquiv`: binary I/O binding matrix templates together with active-slot
  support uniquely determine both constant placements and the variable-equality partition
  (Section 7, `paper.md:439`).
- Concrete Section 7 verifications (`nat2a`/`nat2b` decompositions and all structural equivalence
  claims in `paper.md:426–432`, including `nat4b_structEquiv_nat6bPrinted` and
  `nat4b_not_structEquiv_nat6bRepaired`).
-/

public section

namespace Papers.arxiv_2405_16613

/-! ### Section 6: Integer Matrix Representation of Programs -/

/-- Encode a term into its Section 6 integer label (`paper.md:360–366`):
variable `k` maps to `k` (`1 ≤ k ≤ nvar`), constant `cst[m]` maps to `nvar + m`. -/
@[expose] def encodeTerm (nvar : ℕ) : Term ℕ → ℕ
  | .var k => k
  | .cst c => nvar + c.index

@[simp] theorem encodeTerm_var (nvar k : ℕ) : encodeTerm nvar (.var k) = k := rfl
@[simp] theorem encodeTerm_cst (nvar : ℕ) (c : ArithConst) :
    encodeTerm nvar (.cst c) = nvar + c.index := rfl

/-- Integer row `[pn x₁ x₂ y₁]` of an atomic program in `nat[pname mach]` (`nx = 2`, `ny = 1`,
null variable encoded as `0`, Section 6). -/
@[expose] def atomRow (nvar : ℕ) (a : Atom ℕ) (j : Fin 4) : ℕ :=
  match a, j.val with
  | .typen _, 0 => ApName.typen.code
  | .typen x, 1 => encodeTerm nvar x
  | .typen _, _ => 0
  | .eqn _ _, 0 => ApName.eqn.code
  | .eqn x _, 1 => encodeTerm nvar x
  | .eqn _ y, 2 => encodeTerm nvar y
  | .eqn _ _, _ => 0
  | .lt _ _, 0 => ApName.lt.code
  | .lt x _, 1 => encodeTerm nvar x
  | .lt _ y, 2 => encodeTerm nvar y
  | .lt _ _, _ => 0
  | .add _ _ _, 0 => ApName.add.code
  | .add x _ _, 1 => encodeTerm nvar x
  | .add _ y _, 2 => encodeTerm nvar y
  | .add _ _ c, _ => c
  | .mult _ _ _, 0 => ApName.mult.code
  | .mult x _ _, 1 => encodeTerm nvar x
  | .mult _ y _, 2 => encodeTerm nvar y
  | .mult _ _ c, _ => c
  | .le _ _, 0 => ApName.le.code
  | .le x _, 1 => encodeTerm nvar x
  | .le _ y, 2 => encodeTerm nvar y
  | .le _ _, _ => 0
  | .trich _ _, 0 => ApName.trich.code
  | .trich x _, 1 => encodeTerm nvar x
  | .trich _ y, 2 => encodeTerm nvar y
  | .trich _ _, _ => 0

/-- I/O row `[x₁ x₂ y₁]` obtained by dropping the program-name column (Section 6,
`paper.md:381`). -/
@[expose] def atomIoRow (nvar : ℕ) (a : Atom ℕ) : Fin 3 → ℕ :=
  fun j ↦ atomRow nvar a j.succ

/-- Full `n × 4` integer matrix of a program `p` in `nat[pname mach]` (Section 6). -/
@[expose] def programMatrix (nvar : ℕ) (p : List (Atom ℕ)) : Matrix (Fin p.length) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ atomRow nvar p[i] j

/-- `n × 3` I/O matrix of a program `p` obtained by removing the first column (Section 6). -/
@[expose] def ioMatrix (nvar : ℕ) (p : List (Atom ℕ)) : Matrix (Fin p.length) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ atomIoRow nvar p[i] j

/-- Concatenated program list `conc[p c]` of an IEP (or `p` for a falsity IEP). -/
@[expose] def iepProgram {V : Type*} (e : IEP V) : List (Atom V) :=
  match e.conclusion with
  | .atom c => e.premise ++ [c]
  | .falsum => e.premise

/-! ### Section 7: I/O Matrix Decomposition and Binary Binding Matrix Templates -/

/-- Isolate a single integer label `ℓ` inside a matrix `M`, setting all other entries to `0`
(Section 7, `paper.md:402–412`). -/
@[expose] def isolatedMatrix {m n : Type*} (M : Matrix m n ℕ) (ℓ : ℕ) : Matrix m n ℕ :=
  Matrix.of fun i j ↦ if M i j = ℓ then ℓ else 0

/-- Binary indicator matrix obtained by replacing every entry equal to `ℓ` with `1` and all
other entries with `0` (Section 7, `paper.md:424`). -/
@[expose] def binaryMatrix {m n : Type*} (M : Matrix m n ℕ) (ℓ : ℕ) : Matrix m n ℕ :=
  Matrix.of fun i j ↦ if M i j = ℓ then 1 else 0

/-- Finite set of all distinct nonzero labels occurring in a finite matrix `M`. -/
def nonzeroLabels {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℕ) : Finset ℕ :=
  (Finset.univ.image fun p : m × n ↦ M p.1 p.2).filter (· ≠ 0)

/-- Characterization of membership in `nonzeroLabels M`. -/
theorem mem_nonzeroLabels_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℕ} {ℓ : ℕ} :
    ℓ ∈ nonzeroLabels M ↔ (∃ i j, M i j = ℓ) ∧ ℓ ≠ 0 := by
  simp only [nonzeroLabels, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]

/-- **Section 7 Matrix Decomposition Theorem (`paper.md:412`)**: Every finite `ℕ`-valued matrix
equals the matrix sum of its isolated-label matrices over all distinct nonzero labels. -/
theorem sum_isolatedMatrix_eq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℕ) :
    ∑ ℓ ∈ nonzeroLabels M, isolatedMatrix M ℓ = M := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [isolatedMatrix, Matrix.of_apply]
  by_cases h0 : M i j = 0
  · rw [h0]
    refine Finset.sum_eq_zero (fun ℓ hℓ ↦ ?_)
    have hne : ℓ ≠ 0 := (mem_nonzeroLabels_iff.mp hℓ).2
    simp [hne.symm]
  · have hmem : M i j ∈ nonzeroLabels M :=
      mem_nonzeroLabels_iff.mpr ⟨⟨i, j, rfl⟩, h0⟩
    rw [Finset.sum_eq_single (M i j)]
    · simp
    · intro ℓ _ hne
      simp [hne.symm]
    · intro hnot
      exact False.elim (hnot hmem)

/-- Number of entries of `M` equal to `ℓ`. -/
@[expose] def entryCount {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℕ) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = ℓ).card

/-- `entryCount M ℓ ≥ 1` iff `ℓ` appears in `M`. -/
theorem one_le_entryCount_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℕ} {ℓ : ℕ} :
    1 ≤ entryCount M ℓ ↔ ∃ i j, M i j = ℓ := by
  simp only [entryCount, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_not, Prod.exists]

/-- `entryCount M ℓ ≥ 2` iff `ℓ` appears at two distinct coordinates of `M`. -/
theorem two_le_entryCount_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℕ} {ℓ : ℕ} :
    2 ≤ entryCount M ℓ ↔ ∃ p q : m × n, p ≠ q ∧ M p.1 p.2 = ℓ ∧ M q.1 q.2 = ℓ := by
  simp only [entryCount, Nat.succ_le_iff, Finset.one_lt_card, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨p, hp, q, hq, hne⟩; exact ⟨p, q, hne, hp, hq⟩
  · rintro ⟨p, q, hne, hp, hq⟩; exact ⟨p, hp, q, hq, hne⟩

/-- Section 7 I/O binding matrix criterion (`paper.md:402`): label `ℓ` yields an I/O binding
matrix iff it is a variable (`1 ≤ ℓ ≤ nvar`) occurring at least twice, or a constant (`nvar < ℓ`)
occurring at least once. -/
def IsBindingLabel {m n : Type*} [Fintype m] [Fintype n]
    (nvar : ℕ) (M : Matrix m n ℕ) (ℓ : ℕ) : Prop :=
  (1 ≤ ℓ ∧ ℓ ≤ nvar ∧ 2 ≤ entryCount M ℓ) ∨ (nvar < ℓ ∧ 1 ≤ entryCount M ℓ)

/-- Characterization of `IsBindingLabel`. -/
theorem isBindingLabel_iff {m n : Type*} [Fintype m] [Fintype n]
    (nvar : ℕ) (M : Matrix m n ℕ) (ℓ : ℕ) :
    IsBindingLabel nvar M ℓ ↔
      (1 ≤ ℓ ∧ ℓ ≤ nvar ∧ 2 ≤ entryCount M ℓ) ∨ (nvar < ℓ ∧ 1 ≤ entryCount M ℓ) := Iff.rfl

/-- Connection tag retained by a binary I/O matrix template to distinguish variables from constants
(Section 7, `paper.md:424`). -/
inductive TemplateTag : Type
  /-- Template associated with a repeated variable. -/
  | var
  /-- Template associated with the `idx`-th constant `cst[idx]`. -/
  | cst (idx : ℕ)
  deriving DecidableEq, Repr

/-- Map an integer I/O label `ℓ` (given variable count `nvar`) to its template tag. -/
@[expose] def labelTag (nvar ℓ : ℕ) : TemplateTag :=
  if ℓ ≤ nvar then .var else .cst (ℓ - nvar)

/-- A binary I/O binding matrix template (`0`/`1` matrix tagged by variable vs constant,
Section 7, `paper.md:424`). -/
@[ext]
structure BinaryTemplate (m n : Type*) where
  /-- Distinguishes variable templates from constant templates. -/
  tag : TemplateTag
  /-- Binary `0`/`1` occurrence pattern. -/
  pattern : Matrix m n ℕ

/-- The set of binary I/O binding matrix templates of an I/O matrix `M` with variable count
`nvar` (Section 7, `paper.md:424`). -/
def bindingTemplates {m n : Type*} [Fintype m] [Fintype n]
    (nvar : ℕ) (M : Matrix m n ℕ) : Set (BinaryTemplate m n) :=
  { T | ∃ ℓ, IsBindingLabel nvar M ℓ ∧ T = ⟨labelTag nvar ℓ, binaryMatrix M ℓ⟩ }

/-- Characterization of membership in `bindingTemplates`. -/
theorem mem_bindingTemplates_iff {m n : Type*} [Fintype m] [Fintype n]
    {nvar : ℕ} {M : Matrix m n ℕ} {T : BinaryTemplate m n} :
    T ∈ bindingTemplates nvar M ↔
      ∃ ℓ, IsBindingLabel nvar M ℓ ∧ T = ⟨labelTag nvar ℓ, binaryMatrix M ℓ⟩ := Iff.rfl

/-- Section 7 structural equivalence (`paper.md:424`): two I/O matrices are structurally
equivalent iff they have identical sets of binary I/O binding matrix templates. -/
def StructEquiv {m n : Type*} [Fintype m] [Fintype n]
    (nvar₁ : ℕ) (M₁ : Matrix m n ℕ) (nvar₂ : ℕ) (M₂ : Matrix m n ℕ) : Prop :=
  bindingTemplates nvar₁ M₁ = bindingTemplates nvar₂ M₂

/-- Characterization of `StructEquiv`. -/
theorem structEquiv_iff {m n : Type*} [Fintype m] [Fintype n]
    (nvar₁ : ℕ) (M₁ : Matrix m n ℕ) (nvar₂ : ℕ) (M₂ : Matrix m n ℕ) :
    StructEquiv nvar₁ M₁ nvar₂ M₂ ↔ bindingTemplates nvar₁ M₁ = bindingTemplates nvar₂ M₂ :=
  Iff.rfl

/-- Reflexivity of structural equivalence. -/
theorem structEquiv_refl {m n : Type*} [Fintype m] [Fintype n]
    (nvar : ℕ) (M : Matrix m n ℕ) : StructEquiv nvar M nvar M := by
  rw [structEquiv_iff]

/-- Symmetry of structural equivalence. -/
theorem structEquiv_symm {m n : Type*} [Fintype m] [Fintype n]
    {nvar₁ nvar₂ : ℕ} {M₁ M₂ : Matrix m n ℕ}
    (h : StructEquiv nvar₁ M₁ nvar₂ M₂) : StructEquiv nvar₂ M₂ nvar₁ M₁ :=
  (structEquiv_iff _ _ _ _).mpr ((structEquiv_iff _ _ _ _).mp h).symm

/-- Transitivity of structural equivalence. -/
theorem structEquiv_trans {m n : Type*} [Fintype m] [Fintype n]
    {nvar₁ nvar₂ nvar₃ : ℕ} {M₁ M₂ M₃ : Matrix m n ℕ}
    (h12 : StructEquiv nvar₁ M₁ nvar₂ M₂) (h23 : StructEquiv nvar₂ M₂ nvar₃ M₃) :
    StructEquiv nvar₁ M₁ nvar₃ M₃ :=
  (structEquiv_iff _ _ _ _).mpr
    (((structEquiv_iff _ _ _ _).mp h12).trans ((structEquiv_iff _ _ _ _).mp h23))

/-- **Alpha-invariance of structural equivalence (Section 7, `paper.md:398`)**: Relabeling
variables by an injective map preserving `{1, …, nvar}` and shifting constants by `nvar₂ - nvar₁`
yields a structurally equivalent I/O matrix. -/
theorem structEquiv_of_labelMap {m n : Type*} [Fintype m] [Fintype n]
    {nvar₁ nvar₂ : ℕ} (M : Matrix m n ℕ) (f : ℕ → ℕ)
    (hinj : Function.Injective f)
    (hvar : ∀ ℓ, 1 ≤ ℓ ∧ ℓ ≤ nvar₁ → 1 ≤ f ℓ ∧ f ℓ ≤ nvar₂)
    (hcst : ∀ k, 1 ≤ k → f (nvar₁ + k) = nvar₂ + k)
    (hzero : f 0 = 0) :
    StructEquiv nvar₁ M nvar₂ (M.map f) := by
  have hcnt : ∀ ℓ, entryCount (M.map f) (f ℓ) = entryCount M ℓ := fun ℓ ↦ by
    simp only [entryCount, Matrix.map_apply, hinj.eq_iff]
  have hbin : ∀ ℓ, binaryMatrix (M.map f) (f ℓ) = binaryMatrix M ℓ := fun ℓ ↦ by
    ext i j; simp only [binaryMatrix, Matrix.of_apply, Matrix.map_apply, hinj.eq_iff]
  have htag : ∀ ℓ, 1 ≤ ℓ → labelTag nvar₂ (f ℓ) = labelTag nvar₁ ℓ := fun ℓ hℓ ↦ by
    by_cases hle : ℓ ≤ nvar₁
    · have hf := hvar ℓ ⟨hℓ, hle⟩
      simp [labelTag, hle, hf.2]
    · have hgt : nvar₁ < ℓ := Nat.lt_of_not_ge hle
      have hk : 1 ≤ ℓ - nvar₁ := by omega
      have heq : ℓ = nvar₁ + (ℓ - nvar₁) := by omega
      have hfk : f ℓ = nvar₂ + (ℓ - nvar₁) := by
        calc
          f ℓ = f (nvar₁ + (ℓ - nvar₁)) := by rw [← heq]
          _ = nvar₂ + (ℓ - nvar₁) := hcst (ℓ - nvar₁) hk
      have hnotle : ¬ f ℓ ≤ nvar₂ := by omega
      unfold labelTag
      simp only [hnotle, hle, ↓reduceIte]
      rw [hfk, Nat.add_sub_cancel_left]
  rw [structEquiv_iff]
  ext T
  simp only [mem_bindingTemplates_iff]
  constructor
  · rintro ⟨ℓ, hbind, rfl⟩
    refine ⟨f ℓ, ?_, ?_⟩
    · rw [isBindingLabel_iff] at hbind ⊢
      rcases hbind with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hvar ℓ ⟨h1, h2⟩).1, (hvar ℓ ⟨h1, h2⟩).2, by rwa [hcnt]⟩
      · right
        have hk : 1 ≤ ℓ - nvar₁ := by omega
        have heq : ℓ = nvar₁ + (ℓ - nvar₁) := by omega
        have hfk : f ℓ = nvar₂ + (ℓ - nvar₁) := by
          calc
            f ℓ = f (nvar₁ + (ℓ - nvar₁)) := by rw [← heq]
            _ = nvar₂ + (ℓ - nvar₁) := hcst (ℓ - nvar₁) hk
        exact ⟨by omega, by rwa [hcnt]⟩
    · have h1 : 1 ≤ ℓ := by
        rw [isBindingLabel_iff] at hbind
        rcases hbind with ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
      rw [htag ℓ h1, hbin ℓ]
  · rintro ⟨ℓ', hbind', rfl⟩
    have hpos : 1 ≤ entryCount (M.map f) ℓ' := by
      rw [isBindingLabel_iff] at hbind'
      rcases hbind' with ⟨_, _, h2⟩ | ⟨_, h1⟩ <;> omega
    rcases one_le_entryCount_iff.mp hpos with ⟨i, j, hij⟩
    simp only [Matrix.map_apply] at hij
    have hℓ_ne0 : M i j ≠ 0 := by
      intro h0
      rw [h0, hzero] at hij
      rw [isBindingLabel_iff] at hbind'
      rcases hbind' with ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
    refine ⟨M i j, ?_, ?_⟩
    · rw [isBindingLabel_iff] at hbind' ⊢
      rw [← hij, hcnt] at hbind'
      by_cases hle : M i j ≤ nvar₁
      · left
        have hf := hvar (M i j) ⟨by omega, hle⟩
        rcases hbind' with ⟨_, _, h3⟩ | ⟨hgt, _⟩
        · exact ⟨by omega, hle, h3⟩
        · omega
      · right
        have hk : 1 ≤ M i j - nvar₁ := by omega
        have heq : M i j = nvar₁ + (M i j - nvar₁) := by omega
        have hfk : f (M i j) = nvar₂ + (M i j - nvar₁) := by
          calc
            f (M i j) = f (nvar₁ + (M i j - nvar₁)) := by rw [← heq]
            _ = nvar₂ + (M i j - nvar₁) := hcst (M i j - nvar₁) hk
        rcases hbind' with ⟨_, hle2, _⟩ | ⟨_, h1⟩
        · omega
        · exact ⟨by omega, h1⟩
    · rw [← hij, htag (M i j) (by omega), hbin (M i j)]

/-- **Section 7 Determination Theorem (`paper.md:439`)**: Two I/O matrices with the same active
nonzero-slot support that are structurally equivalent agree on all constant placements and induce
the exact same equality partition on matrix coordinates (hence agree up to variable relabeling). -/
theorem same_partition_of_structEquiv {m n : Type*} [Fintype m] [Fintype n]
    {nvar₁ nvar₂ : ℕ} {M₁ M₂ : Matrix m n ℕ}
    (hsupp : ∀ i j, M₁ i j ≠ 0 ↔ M₂ i j ≠ 0)
    (heq : StructEquiv nvar₁ M₁ nvar₂ M₂) :
    (∀ i j, (nvar₁ < M₁ i j ↔ nvar₂ < M₂ i j) ∧
      (nvar₁ < M₁ i j → M₁ i j - nvar₁ = M₂ i j - nvar₂)) ∧
    (∀ p q : m × n, M₁ p.1 p.2 = M₁ q.1 q.2 ↔ M₂ p.1 p.2 = M₂ q.1 q.2) := by
  have hdir : ∀ (k₁ k₂ : ℕ) (A B : Matrix m n ℕ),
      (∀ i j, A i j ≠ 0 ↔ B i j ≠ 0) → StructEquiv k₁ A k₂ B →
      (∀ i j, k₁ < A i j → k₂ < B i j ∧ A i j - k₁ = B i j - k₂) ∧
      (∀ p q : m × n, A p.1 p.2 = A q.1 q.2 → B p.1 p.2 = B q.1 q.2) := by
    intro k₁ k₂ A B hs hse
    constructor
    · intro i j hgt
      rw [structEquiv_iff] at hse
      have hbind : IsBindingLabel k₁ A (A i j) :=
        Or.inr ⟨hgt, one_le_entryCount_iff.mpr ⟨i, j, rfl⟩⟩
      have hmem : (⟨labelTag k₁ (A i j), binaryMatrix A (A i j)⟩ : BinaryTemplate m n) ∈
          bindingTemplates k₂ B := by
        rw [← hse]; exact ⟨A i j, hbind, rfl⟩
      rcases mem_bindingTemplates_iff.mp hmem with ⟨ℓ', hbind', hTeq⟩
      have htag := congrArg BinaryTemplate.tag hTeq
      have hpat := congrArg BinaryTemplate.pattern hTeq
      have hpat_ij := congrFun (congrFun hpat i) j
      simp only [binaryMatrix, Matrix.of_apply, ↓reduceIte] at hpat_ij
      have hBij : B i j = ℓ' := by
        by_contra hne
        simp [hne] at hpat_ij
      have hnotle₁ : ¬ A i j ≤ k₁ := Nat.not_le_of_gt hgt
      simp only [labelTag, hnotle₁, ↓reduceIte] at htag
      by_cases hle₂ : ℓ' ≤ k₂
      · simp [hle₂] at htag
      · simp only [hle₂, ↓reduceIte, TemplateTag.cst.injEq] at htag
        rw [hBij]
        exact ⟨Nat.lt_of_not_ge hle₂, htag⟩
    · intro p q hpq
      by_cases h0 : A p.1 p.2 = 0
      · have h0q : A q.1 q.2 = 0 := hpq.symm.trans h0
        have hb1 : B p.1 p.2 = 0 := by
          by_contra hne; exact (hs p.1 p.2).mpr hne h0
        have hb2 : B q.1 q.2 = 0 := by
          by_contra hne; exact (hs q.1 q.2).mpr hne h0q
        exact hb1.trans hb2.symm
      · by_cases hpq_eq : p = q
        · rw [hpq_eq]
        · have hcnt2 : 2 ≤ entryCount A (A p.1 p.2) :=
            two_le_entryCount_iff.mpr ⟨p, q, hpq_eq, rfl, hpq.symm⟩
          have hbind : IsBindingLabel k₁ A (A p.1 p.2) := by
            by_cases hle : A p.1 p.2 ≤ k₁
            · exact Or.inl ⟨by omega, hle, hcnt2⟩
            · exact Or.inr ⟨Nat.lt_of_not_ge hle, by omega⟩
          have hmem : (⟨labelTag k₁ (A p.1 p.2), binaryMatrix A (A p.1 p.2)⟩ :
              BinaryTemplate m n) ∈ bindingTemplates k₂ B := by
            rw [← (structEquiv_iff _ _ _ _).mp hse]; exact ⟨A p.1 p.2, hbind, rfl⟩
          rcases mem_bindingTemplates_iff.mp hmem with ⟨ℓ', _, hTeq⟩
          have hpat := congrArg BinaryTemplate.pattern hTeq
          have hp1 := congrFun (congrFun hpat p.1) p.2
          have hq1 := congrFun (congrFun hpat q.1) q.2
          simp only [binaryMatrix, Matrix.of_apply, ↓reduceIte, hpq.symm] at hp1 hq1
          have hBp : B p.1 p.2 = ℓ' := by by_contra hne; simp [hne] at hp1
          have hBq : B q.1 q.2 = ℓ' := by by_contra hne; simp [hne] at hq1
          exact hBp.trans hBq.symm
  have h1 := hdir nvar₁ nvar₂ M₁ M₂ hsupp heq
  have h2 := hdir nvar₂ nvar₁ M₂ M₁ (fun i j ↦ (hsupp i j).symm) (structEquiv_symm heq)
  refine ⟨fun i j ↦ ⟨⟨fun h ↦ (h1.1 i j h).1, fun h ↦ (h2.1 i j h).1⟩, fun h ↦ (h1.1 i j h).2⟩,
    fun p q ↦ ⟨h1.2 p q, h2.2 p q⟩⟩

/-! ### Concrete Section 7 Decompositions and Structural Equivalences -/

/-- Section 7 (`paper.md:404–413`): `Nat 2a`'s I/O matrix decomposes into four isolated-label
matrices (labels `1, 2, 3, 4`), where `1, 2` are I/O binding labels and `3, 4` are not. -/
theorem nat2a_decomp_and_binding :
    let M := ioMatrix 4 (iepProgram nat2a)
    isolatedMatrix M 1 + isolatedMatrix M 2 + isolatedMatrix M 3 + isolatedMatrix M 4 = M ∧
    IsBindingLabel 4 M 1 ∧ IsBindingLabel 4 M 2 ∧
    ¬ IsBindingLabel 4 M 3 ∧ ¬ IsBindingLabel 4 M 4 := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · left; exact ⟨by omega, by omega, by decide⟩
  · left; exact ⟨by omega, by omega, by decide⟩
  · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
    · exact absurd h (by decide)
    · omega
  · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
    · exact absurd h (by decide)
    · omega

/-- Section 7 (`paper.md:414–423`): `Nat 2b`'s I/O matrix decomposes into four isolated-label
matrices (labels `1, 2, 3, 4`), and all four are I/O binding labels. -/
theorem nat2b_decomp_and_binding :
    let M := ioMatrix 4 (iepProgram nat2b)
    isolatedMatrix M 1 + isolatedMatrix M 2 + isolatedMatrix M 3 + isolatedMatrix M 4 = M ∧
    IsBindingLabel 4 M 1 ∧ IsBindingLabel 4 M 2 ∧
    IsBindingLabel 4 M 3 ∧ IsBindingLabel 4 M 4 := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · left; exact ⟨by omega, by omega, by decide⟩
  · left; exact ⟨by omega, by omega, by decide⟩
  · left; exact ⟨by omega, by omega, by decide⟩
  · left; exact ⟨by omega, by omega, by decide⟩

private lemma structEquiv_of_eq_ioMatrix {m n : Type*} [Fintype m] [Fintype n]
    {nvar : ℕ} {M₁ M₂ : Matrix m n ℕ} (h : M₁ = M₂) :
    StructEquiv nvar M₁ nvar M₂ := by
  subst h; rfl

/-- Section 7 (`paper.md:426`): `Nat 2a` and `Nat 5a` are structurally equivalent. -/
theorem nat2a_structEquiv_nat5a :
    StructEquiv 4 (ioMatrix 4 (iepProgram nat2a)) 4 (ioMatrix 4 (iepProgram nat5a)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:426`): `Nat 2b` and `Nat 5b` are structurally equivalent. -/
theorem nat2b_structEquiv_nat5b :
    StructEquiv 4 (ioMatrix 4 (iepProgram nat2b)) 4 (ioMatrix 4 (iepProgram nat5b)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:426`): `Nat 2a` and `Nat 1b` are structurally equivalent
(the single-occurrence outputs `c, d` of `Nat 2a` are non-binding and discarded). -/
theorem nat2a_structEquiv_nat1b :
    StructEquiv 4 (ioMatrix 4 (iepProgram nat2a)) 2 (ioMatrix 2 (iepProgram nat1b)) := by
  let M₁ : Matrix (Fin 2) (Fin 3) ℕ := ioMatrix 4 (iepProgram nat2a)
  let M₂ : Matrix (Fin 2) (Fin 3) ℕ := ioMatrix 2 (iepProgram nat1b)
  have h1 : ∀ ℓ, IsBindingLabel 4 M₁ ℓ ↔ ℓ = 1 ∨ ℓ = 2 := by
    intro ℓ
    constructor
    · intro h
      have hpos : 1 ≤ entryCount M₁ ℓ := by
        rcases h with ⟨_, _, h2⟩ | ⟨_, h1⟩ <;> omega
      rcases one_le_entryCount_iff.mp hpos with ⟨i, j, hij⟩
      fin_cases i <;> fin_cases j
      · left; exact hij.symm
      · right; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨_, _, h2⟩ | ⟨hgt, _⟩
        · exact absurd h2 (by decide)
        · exact absurd hgt (by decide)
      · right; exact hij.symm
      · left; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨_, _, h2⟩ | ⟨hgt, _⟩
        · exact absurd h2 (by decide)
        · exact absurd hgt (by decide)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, by omega, by decide⟩
      · exact Or.inl ⟨by omega, by omega, by decide⟩
  have h2 : ∀ ℓ, IsBindingLabel 2 M₂ ℓ ↔ ℓ = 1 ∨ ℓ = 2 := by
    intro ℓ
    constructor
    · intro h
      have hpos : 1 ≤ entryCount M₂ ℓ := by
        rcases h with ⟨_, _, h2⟩ | ⟨_, h1⟩ <;> omega
      rcases one_le_entryCount_iff.mp hpos with ⟨i, j, hij⟩
      fin_cases i <;> fin_cases j
      · left; exact hij.symm
      · right; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
      · right; exact hij.symm
      · left; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, by omega, by decide⟩
      · exact Or.inl ⟨by omega, by omega, by decide⟩
  refine (structEquiv_iff 4 M₁ 2 M₂).mpr ?_
  ext T
  simp only [mem_bindingTemplates_iff, h1, h2]
  constructor
  · rintro ⟨ℓ, rfl | rfl, rfl⟩
    · refine ⟨1, Or.inl rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨2, Or.inr rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨ℓ, rfl | rfl, rfl⟩
    · refine ⟨1, Or.inl rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨2, Or.inr rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Section 7 (`paper.md:428`): `Nat 1c` and `Ord 3` are structurally equivalent. -/
theorem nat1c_structEquiv_ord3 :
    StructEquiv 3 (ioMatrix 3 (iepProgram nat1c)) 3 (ioMatrix 3 (iepProgram ord3)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:430`): `Nat 3a` and `Nat 8a` are structurally equivalent. -/
theorem nat3a_structEquiv_nat8a :
    StructEquiv 7 (ioMatrix 7 (iepProgram nat3a)) 7 (ioMatrix 7 (iepProgram nat8a)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:430`): `Nat 3b` and `Nat 8b` are structurally equivalent. -/
theorem nat3b_structEquiv_nat8b :
    StructEquiv 7 (ioMatrix 7 (iepProgram nat3b)) 7 (ioMatrix 7 (iepProgram nat8b)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:430`): `Nat 3c` and `Nat 8c` are structurally equivalent. -/
theorem nat3c_structEquiv_nat8c :
    StructEquiv 7 (ioMatrix 7 (iepProgram nat3c)) 7 (ioMatrix 7 (iepProgram nat8c)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:432`): `Nat 4a` and `Nat 6a` are structurally equivalent. -/
theorem nat4a_structEquiv_nat6a :
    StructEquiv 2 (ioMatrix 2 (iepProgram nat4a)) 2 (ioMatrix 2 (iepProgram nat6a)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Section 7 (`paper.md:432`): `Nat 4a` and `Ord 7a` are structurally equivalent. -/
theorem nat4a_structEquiv_ord7a :
    StructEquiv 2 (ioMatrix 2 (iepProgram nat4a)) 1 (ioMatrix 1 (iepProgram ord7a)) := by
  let M₁ : Matrix (Fin 2) (Fin 3) ℕ := ioMatrix 2 (iepProgram nat4a)
  let M₂ : Matrix (Fin 2) (Fin 3) ℕ := ioMatrix 1 (iepProgram ord7a)
  have h1 : ∀ ℓ, IsBindingLabel 2 M₁ ℓ ↔ ℓ = 1 ∨ ℓ = 3 := by
    intro ℓ
    constructor
    · intro h
      have hpos : 1 ≤ entryCount M₁ ℓ := by
        rcases h with ⟨_, _, h2⟩ | ⟨_, h1⟩ <;> omega
      rcases one_le_entryCount_iff.mp hpos with ⟨i, j, hij⟩
      fin_cases i <;> fin_cases j
      · left; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
      · right; exact hij.symm
      · left; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨_, _, h2⟩ | ⟨hgt, _⟩
        · exact absurd h2 (by decide)
        · exact absurd hgt (by decide)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, by omega, by decide⟩
      · exact Or.inr ⟨by omega, by decide⟩
  have h2 : ∀ ℓ, IsBindingLabel 1 M₂ ℓ ↔ ℓ = 1 ∨ ℓ = 2 := by
    intro ℓ
    constructor
    · intro h
      have hpos : 1 ≤ entryCount M₂ ℓ := by
        rcases h with ⟨_, _, h2⟩ | ⟨_, h1⟩ <;> omega
      rcases one_le_entryCount_iff.mp hpos with ⟨i, j, hij⟩
      fin_cases i <;> fin_cases j
      · left; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
      · right; exact hij.symm
      · left; exact hij.symm
      · rw [← hij] at h
        rcases h with ⟨h1, _, _⟩ | ⟨hgt, _⟩
        · exact absurd h1 (by decide)
        · exact absurd hgt (by decide)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, by omega, by decide⟩
      · exact Or.inr ⟨by omega, by decide⟩
  refine (structEquiv_iff 2 M₁ 1 M₂).mpr ?_
  ext T
  simp only [mem_bindingTemplates_iff, h1, h2]
  constructor
  · rintro ⟨ℓ, rfl | rfl, rfl⟩
    · refine ⟨1, Or.inl rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨2, Or.inr rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨ℓ, rfl | rfl, rfl⟩
    · refine ⟨1, Or.inl rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨3, Or.inr rfl, BinaryTemplate.ext rfl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Section 7 (`paper.md:432`): `Nat 6a` and `Ord 7a` are structurally equivalent. -/
theorem nat6a_structEquiv_ord7a :
    StructEquiv 2 (ioMatrix 2 (iepProgram nat6a)) 1 (ioMatrix 1 (iepProgram ord7a)) :=
  structEquiv_trans (structEquiv_symm nat4a_structEquiv_nat6a) nat4a_structEquiv_ord7a

/-- Section 7 (`paper.md:432`): `Nat 4b` is structurally equivalent to the literal printed
`Nat 6b` (`paper.md:218`, which carries the typo `eqn [b a] []`). -/
theorem nat4b_structEquiv_nat6bPrinted :
    StructEquiv 2 (ioMatrix 2 (iepProgram nat4b)) 2 (ioMatrix 2 (iepProgram nat6bPrinted)) :=
  structEquiv_of_eq_ioMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- **Discrepancy impact on Section 7 (`paper.md:432`)**: `Nat 4b` is *not* structurally
equivalent to the repaired (semantically valid) `Nat 6b` (`mult [0 a] [b] ⊢ eqn [b 0] []`,
Appendix A2 Axiom 24), because `Nat 4b`'s constant-`0` template has a single `1` at `(0, 0)`
while repaired `Nat 6b`'s constant-`0` template has `1`s at both `(0, 0)` and `(1, 1)`. -/
theorem nat4b_not_structEquiv_nat6bRepaired :
    ¬ StructEquiv 2 (ioMatrix 2 (iepProgram nat4b)) 2 (ioMatrix 2 (iepProgram nat6bRepaired)) := by
  intro hse
  let M₁ : Matrix (Fin 2) (Fin 3) ℕ := ioMatrix 2 (iepProgram nat4b)
  let M₂ : Matrix (Fin 2) (Fin 3) ℕ := ioMatrix 2 (iepProgram nat6bRepaired)
  have hse' : bindingTemplates 2 M₁ = bindingTemplates 2 M₂ :=
    (structEquiv_iff 2 M₁ 2 M₂).mp hse
  have hbind : IsBindingLabel 2 M₁ 3 := Or.inr ⟨by omega, by decide⟩
  have hmem : (⟨labelTag 2 3, binaryMatrix M₁ 3⟩ : BinaryTemplate (Fin 2) (Fin 3)) ∈
      bindingTemplates 2 M₂ := by
    rw [← hse']; exact ⟨3, hbind, rfl⟩
  rcases mem_bindingTemplates_iff.mp hmem with ⟨ℓ', _, hTeq⟩
  have htag := congrArg BinaryTemplate.tag hTeq
  have hpat := congrArg BinaryTemplate.pattern hTeq
  have h11 := congrFun (congrFun hpat 1) 1
  have hℓ'_eq : ℓ' = 3 := by
    by_cases hle : ℓ' ≤ 2
    · simp only [labelTag, show ¬ (3 ≤ 2) by omega, hle, ↓reduceIte] at htag
      cases htag
    · simp only [labelTag, show ¬ (3 ≤ 2) by omega, hle, ↓reduceIte, TemplateTag.cst.injEq] at htag
      omega
  subst hℓ'_eq
  exact absurd h11 (by decide)

end Papers.arxiv_2405_16613
