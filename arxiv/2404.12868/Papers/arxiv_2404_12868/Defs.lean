module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Walter, Omer Sabary, Antonia
   Wachter-Zeh, Eitan Yaakobi, "Coding for Composite DNA to Correct Substitutions, Strand
   Losses, and Deletions", arXiv:2404.12868 (v1), https://arxiv.org/abs/2404.12868v1, DOI:
   https://doi.org/10.1109/ISIT57864.2024.10619202. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_12868/README.md.
-/

public import PaperLib.InformationTheory.Coding.Insdel
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases

/-!
# Composite DNA Representations, Error Balls, and Channel Models

This module formalizes Section 2 and Appendix A of Walter, Sabary,
Wachter-Zeh, and Yaakobi (*"Coding for Composite DNA to Correct Substitutions, Strand Losses, and
Deletions"*, `arXiv:2404.12868v1`):
1. **Composite vectors and matrix representations**: composite vectors $\mathbf{x} \in [0, M]^n$
   modeled on `Fin n → Fin (M + 1)`, binary $M \times n$ matrix representations
   `matrixSet M n x` ($\mathcal{X}(\mathbf{x})$), the exact column-binomial product formula
   $|\mathcal{X}(\mathbf{x})| = \prod_{j=1}^n \binom{M}{x_j}$, total matrix count $2^{Mn}$,
   average cardinality
   $\mathrm{E}_{\mathbf{x}}(|\mathcal{X}(\mathbf{x})|) = 2^{Mn} / (M + 1)^n$,
   and row/column permutation invariance.
2. **General error-ball codes and partition bound**: generic
   error-correcting codes `IsErrorCode`, extremal code cardinalities `maxErrorCodeCard` and
   `maxErrorCodeCardOn`, and the partition upper bound
   $A_n^{\mathbb{E}}(M, t) \le \sum_{i=1}^r A_n^{\mathbb{E}, i}(M, t)$.
3. **Channel error balls and codes**: substitution errors ($\mathbb{S}$), strand losses
($\mathbb{L}$), symbol
   deletions ($\mathbb{D}$), symbol insertions ($\mathbb{I}$), and insertion–deletion errors
   ($\mathbb{ID}$).
4. **Running channel example**: explicit composite vector
   $\mathbf{x} = (3, 5, 3, 2)$ ($M = 5, n = 4$), matrix representation
   $X \in \mathcal{X}(\mathbf{x})$, and concrete channel outputs
   $R^{\mathbb{S}}, R^{\mathbb{L}}, R^{\mathbb{D}}, R^{\mathbb{I}}$.

## Main declarations

* `Papers.arxiv_2404_12868.matrixSet`, `Papers.arxiv_2404_12868.mem_matrixSet_iff`,
  `Papers.arxiv_2404_12868.rowPerm_mem_matrixSet`,
  `Papers.arxiv_2404_12868.colPerm_mem_matrixSet`: binary matrix representations
  $\mathcal{X}(\mathbf{x})$ of a composite vector $\mathbf{x} \in [0, M]^n$.
* `Papers.arxiv_2404_12868.ncard_matrixSet_eq_prod_choose`,
  `Papers.arxiv_2404_12868.sum_ncard_matrixSet_eq_pow`,
  `Papers.arxiv_2404_12868.avg_ncard_matrixSet_eq`: exact cardinality
  $|\mathcal{X}(\mathbf{x})| = \prod_{j=0}^{n-1} \binom{M}{x_j}$, total count $2^{Mn}$, and
  average cardinality $2^{Mn} / (M + 1)^n$.
* `Papers.arxiv_2404_12868.IsErrorCode`, `Papers.arxiv_2404_12868.maxErrorCodeCard`,
  `Papers.arxiv_2404_12868.maxErrorCodeCardOn`,
  `Papers.arxiv_2404_12868.maxErrorCodeCard_le_sum_maxErrorCodeCardOn`: general error-ball
  codes and the partition upper bound.
* `Papers.arxiv_2404_12868.matrixEntryHammingDist`, `Papers.arxiv_2404_12868.subBall`,
  `Papers.arxiv_2404_12868.IsSubCode`, `Papers.arxiv_2404_12868.maxSubCodeCard`: substitution
  error ball $B_t^{\mathbb{S}}(\mathbf{x})$ and $A_n^{\mathbb{S}}(M, t)$.
* `Papers.arxiv_2404_12868.strandLossBall`, `Papers.arxiv_2404_12868.IsStrandLossCode`,
  `Papers.arxiv_2404_12868.maxStrandLossCodeCard`: strand-loss error ball
  $B_t^{\mathbb{L}}(\mathbf{x})$ and $A_n^{\mathbb{L}}(M, t)$.
* `Papers.arxiv_2404_12868.delBall`, `Papers.arxiv_2404_12868.IsDelCode`,
  `Papers.arxiv_2404_12868.maxDelCodeCard`, `Papers.arxiv_2404_12868.insBall`,
  `Papers.arxiv_2404_12868.indelBall`, `Papers.arxiv_2404_12868.IsIndelCode`,
  `Papers.arxiv_2404_12868.maxIndelCodeCard`: deletion, insertion, and indel error balls and
  extremal code sizes.
* `Papers.arxiv_2404_12868.exampleOneVec`, `Papers.arxiv_2404_12868.exampleOneMatrix`,
  `Papers.arxiv_2404_12868.exampleOneSubMatrix`,
  `Papers.arxiv_2404_12868.exampleOneStrandLossMatrix`,
  `Papers.arxiv_2404_12868.exampleOneDelMatrix`,
  `Papers.arxiv_2404_12868.exampleOneInsMatrix`: concrete channel witnesses for
  `\label{exa:errors}`.

## Source correspondence

* `isit-composite-dna.tex` (`arXiv:2404.12868v1`):
  * Section 2 (`\label{sec:defs}`, lines 203–245): `matrixSet`,
    `ncard_matrixSet_eq_prod_choose`, `sum_ncard_matrixSet_eq_pow`, `avg_ncard_matrixSet_eq`,
    `IsErrorCode`, `maxErrorCodeCard`.
  * Definition 2 (`\label{def:substitution}`, lines 246–262): `subBall`, `IsSubCode`,
    `maxSubCodeCard`.
  * Definition 3 (`\label{def:strandloss}`, lines 268–272): `strandLossBall`,
    `IsStrandLossCode`, `maxStrandLossCodeCard`.
  * Definition 4 (`\label{def:deletion}`, lines 279–283): `delBall`, `IsDelCode`,
    `maxDelCodeCard`.
  * Definition 21 (`\label{def:insertion}`, lines 291–294, 711): `insBall`.
  * Definition 22 (`\label{def:indel}`, lines 298–302, 712): `indelBall`, `IsIndelCode`,
    `maxIndelCodeCard`.
  * Example 5 (`\label{exa:errors}`, lines 308–358): `exampleOneVec` and witness theorems.
  * Proposition 10 (`\label{pro:partition}`, lines 477–488):
    `maxErrorCodeCard_le_sum_maxErrorCodeCardOn`.
-/

@[expose] public section

open scoped List

namespace Papers.arxiv_2404_12868

/-! ### Composite vectors, matrix representations, and enumeration -/

section MatrixRepresentations

/-- The set $\mathcal{X}(\mathbf{x})$ of binary $M \times n$ matrix representations of a
composite vector $\mathbf{x} \in \{0, \dots, M\}^n$, consisting of all matrices
$X \in \mathbb{F}_2^{M \times n}$ whose $j$-th column sums in $\mathbb{N}$ to $x_j$. -/
def matrixSet (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    Set (Matrix (Fin M) (Fin n) (ZMod 2)) :=
  {X : Matrix (Fin M) (Fin n) (ZMod 2) |
    ∀ j : Fin n, (∑ i : Fin M, (X i j).val) = (x j).val}

/-- Membership characterization for `matrixSet`. -/
@[simp, grind =]
theorem mem_matrixSet_iff {M n : ℕ} {x : Fin n → Fin (M + 1)}
    {X : Matrix (Fin M) (Fin n) (ZMod 2)} :
    X ∈ matrixSet M n x ↔ ∀ j : Fin n, (∑ i : Fin M, (X i j).val) = (x j).val :=
  Iff.rfl

/-- Permuting the rows of a matrix in $\mathcal{X}(\mathbf{x})$ preserves membership in
$\mathcal{X}(\mathbf{x})$. -/
theorem rowPerm_mem_matrixSet {M n : ℕ} {x : Fin n → Fin (M + 1)}
    {X : Matrix (Fin M) (Fin n) (ZMod 2)} (hX : X ∈ matrixSet M n x)
    (σ : Equiv.Perm (Fin M)) :
    Matrix.of (fun i j ↦ X (σ i) j) ∈ matrixSet M n x := by
  intro j
  simp only [Matrix.of_apply]
  rw [Equiv.sum_comp σ fun i ↦ (X i j).val]
  exact hX j

/-- Permuting the entries within each column independently preserves membership in
$\mathcal{X}(\mathbf{x})$. -/
theorem colPerm_mem_matrixSet {M n : ℕ} {x : Fin n → Fin (M + 1)}
    {X : Matrix (Fin M) (Fin n) (ZMod 2)} (hX : X ∈ matrixSet M n x)
    (σ : Fin n → Equiv.Perm (Fin M)) :
    Matrix.of (fun i j ↦ X (σ j i) j) ∈ matrixSet M n x := by
  intro j
  simp only [Matrix.of_apply]
  rw [Equiv.sum_comp (σ j) fun i ↦ (X i j).val]
  exact hX j

private lemma zmod_two_val_eq_ite (z : ZMod 2) :
    z.val = if z = 1 then 1 else 0 := by
  revert z
  decide

private lemma ite_zmod_two_eq_self (z : ZMod 2) :
    (if z = 1 then (1 : ZMod 2) else 0) = z := by
  revert z
  decide

private def matrixFinsetEquiv (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    ↥(Finset.univ.filter fun X : Matrix (Fin M) (Fin n) (ZMod 2) ↦
        ∀ j : Fin n, (∑ i : Fin M, (X i j).val) = (x j).val) ≃
      ∀ j : Fin n, {S : Finset (Fin M) // S.card = (x j).val} where
  toFun X := fun j ↦
    ⟨Finset.univ.filter fun i : Fin M ↦ X.1 i j = 1, by
      have hcol := (Finset.mem_filter.mp X.2).2 j
      rw [← hcol, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (zmod_two_val_eq_ite (X.1 i j)).symm⟩
  invFun S :=
    ⟨Matrix.of fun i j ↦ if i ∈ (S j).1 then (1 : ZMod 2) else 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
        simp only [Matrix.of_apply]
        have hsum : (∑ i : Fin M, (if i ∈ (S j).1 then (1 : ZMod 2) else 0).val) =
            ∑ i : Fin M, if i ∈ (S j).1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> decide
        rw [hsum, ← Finset.card_filter]
        simpa using (S j).2⟩⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ite_zmod_two_eq_self (X.1 i j)
  right_inv S := by
    ext j i
    by_cases hi : i ∈ (S j).1
    · simp [hi]
    · simp [hi]

private def powersetCardSubtypeEquiv (M k : ℕ) :
    {S : Finset (Fin M) // S.card = k} ≃
      ↥(Finset.powersetCard k (Finset.univ : Finset (Fin M))) where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact cardinality of the matrix representation set $\mathcal{X}(\mathbf{x})$:
$|\mathcal{X}(\mathbf{x})| = \prod_{j=0}^{n-1} \binom{M}{x_j}$. -/
theorem ncard_matrixSet_eq_prod_choose (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    (matrixSet M n x).ncard = ∏ j : Fin n, Nat.choose M (x j).val := by
  let F : Finset (Matrix (Fin M) (Fin n) (ZMod 2)) :=
    Finset.univ.filter fun X : Matrix (Fin M) (Fin n) (ZMod 2) ↦
      ∀ j : Fin n, (∑ i : Fin M, (X i j).val) = (x j).val
  have hset : matrixSet M n x = (F : Set (Matrix (Fin M) (Fin n) (ZMod 2))) := by
    ext X
    simp [F, mem_matrixSet_iff]
  rw [hset, Set.ncard_coe_finset, ← Fintype.card_coe,
    Fintype.card_congr (matrixFinsetEquiv M n x), Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_congr (powersetCardSubtypeEquiv M (x j).val), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Total number of matrix representations across all composite vectors $\mathbf{x} \in [0, M]^n$:
$\sum_{\mathbf{x} \in [0, M]^n} |\mathcal{X}(\mathbf{x})| = 2^{Mn}$. -/
theorem sum_ncard_matrixSet_eq_pow (M n : ℕ) :
    (∑ x : Fin n → Fin (M + 1), (matrixSet M n x).ncard) = 2 ^ (M * n) := by
  simp_rw [ncard_matrixSet_eq_prod_choose]
  rw [← Fintype.sum_pow (fun k : Fin (M + 1) ↦ Nat.choose M k.val) n]
  have himg : ((Finset.univ : Finset (Fin (M + 1))).image Fin.val : Finset ℕ) =
      Finset.range (M + 1) := by
    ext k
    simp [Fin.exists_iff]
  have hsum : (∑ k : Fin (M + 1), Nat.choose M k.val) =
      ∑ k ∈ Finset.range (M + 1), Nat.choose M k := by
    rw [← himg, Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
  rw [hsum, Nat.sum_range_choose, ← pow_mul]

/-- Average cardinality $\mathrm{E}_{\mathbf{x}}(|\mathcal{X}(\mathbf{x})|) = 2^{Mn} / (M + 1)^n$
over uniformly chosen $\mathbf{x} \in [0, M]^n$. -/
theorem avg_ncard_matrixSet_eq (M n : ℕ) :
    (∑ x : Fin n → Fin (M + 1), ((matrixSet M n x).ncard : ℚ)) / ((M + 1 : ℚ) ^ n) =
      (2 : ℚ) ^ (M * n) / (M + 1 : ℚ) ^ n := by
  congr 1
  exact_mod_cast sum_ncard_matrixSet_eq_pow M n

end MatrixRepresentations

/-! ### Generic error-ball codes and partition upper bound -/

section GenericErrorCodes

/-- A code $C \subseteq [0, M]^n$ is error-correcting for an error-ball map
$B : [0, M]^n \to \mathcal{P}(\mathcal{R})$ if distinct codewords have disjoint error balls. -/
def IsErrorCode {M n : ℕ} {α : Type*} (B : (Fin n → Fin (M + 1)) → Set α)
    (C : Set (Fin n → Fin (M + 1))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (B x) (B y)

/-- Definitional unfolding of `IsErrorCode`. -/
theorem isErrorCode_def {M n : ℕ} {α : Type*} (B : (Fin n → Fin (M + 1)) → Set α)
    (C : Set (Fin n → Fin (M + 1))) :
    IsErrorCode B C = (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (B x) (B y)) :=
  rfl

/-- Equivalence characterization of `IsErrorCode`. -/
@[simp, grind =]
theorem isErrorCode_iff {M n : ℕ} {α : Type*} {B : (Fin n → Fin (M + 1)) → Set α}
    {C : Set (Fin n → Fin (M + 1))} :
    IsErrorCode B C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (B x) (B y) :=
  Iff.rfl

/-- Maximum cardinality of a code in $[0, M]^n$ with pairwise disjoint error balls under $B$. -/
noncomputable def maxErrorCodeCard {M n : ℕ} {α : Type*}
    (B : (Fin n → Fin (M + 1)) → Set α) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin (M + 1)) ↦
    IsErrorCode B (C : Set (Fin n → Fin (M + 1)))).sup Finset.card

/-- Maximum cardinality of a code contained in a subset $P \subseteq [0, M]^n$ with pairwise
disjoint error balls under $B$. -/
noncomputable def maxErrorCodeCardOn {M n : ℕ} {α : Type*}
    (B : (Fin n → Fin (M + 1)) → Set α) (P : Set (Fin n → Fin (M + 1))) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin (M + 1)) ↦
    (C : Set (Fin n → Fin (M + 1))) ⊆ P ∧
      IsErrorCode B (C : Set (Fin n → Fin (M + 1)))).sup Finset.card

/-- Upper bound criterion for `maxErrorCodeCardOn`: if every $B$-error-correcting finite code
contained in $P$ has cardinality at most $k$, then `maxErrorCodeCardOn B P ≤ k`. -/
theorem maxErrorCodeCardOn_le {M n : ℕ} {α : Type*}
    {B : (Fin n → Fin (M + 1)) → Set α} {P : Set (Fin n → Fin (M + 1))} {k : ℕ}
    (h : ∀ C : Finset (Fin n → Fin (M + 1)),
      (C : Set (Fin n → Fin (M + 1))) ⊆ P →
        IsErrorCode B (C : Set (Fin n → Fin (M + 1))) → C.card ≤ k) :
    maxErrorCodeCardOn B P ≤ k := by
  classical
  rw [maxErrorCodeCardOn]
  refine Finset.sup_le fun C hC ↦ ?_
  obtain ⟨hsub, hCerr⟩ := (Finset.mem_filter.mp hC).2
  exact h C hsub hCerr

/-- Lower bound criterion for `maxErrorCodeCardOn`: every finite $B$-error-correcting code
contained in $P$ has cardinality at most `maxErrorCodeCardOn B P`. -/
theorem card_le_maxErrorCodeCardOn {M n : ℕ} {α : Type*}
    {B : (Fin n → Fin (M + 1)) → Set α} {P : Set (Fin n → Fin (M + 1))}
    {C : Finset (Fin n → Fin (M + 1))}
    (hsub : (C : Set (Fin n → Fin (M + 1))) ⊆ P)
    (hC : IsErrorCode B (C : Set (Fin n → Fin (M + 1)))) :
    C.card ≤ maxErrorCodeCardOn B P := by
  classical
  rw [maxErrorCodeCardOn]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hsub, hC⟩)

/-- Every finite $B$-error-correcting code has cardinality at most `maxErrorCodeCard B`. -/
theorem IsErrorCode.card_le_maxErrorCodeCard {M n : ℕ} {α : Type*}
    {B : (Fin n → Fin (M + 1)) → Set α} {C : Finset (Fin n → Fin (M + 1))}
    (hC : IsErrorCode B (C : Set (Fin n → Fin (M + 1)))) :
    C.card ≤ maxErrorCodeCard B := by
  classical
  rw [maxErrorCodeCard]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- Every $B$-error-correcting code has `Set.ncard` at most `maxErrorCodeCard B`. -/
theorem IsErrorCode.ncard_le_maxErrorCodeCard {M n : ℕ} {α : Type*}
    {B : (Fin n → Fin (M + 1)) → Set α} {C : Set (Fin n → Fin (M + 1))}
    (hC : IsErrorCode B C) :
    C.ncard ≤ maxErrorCodeCard B := by
  have hfin : C.Finite := Set.toFinite C
  rw [Set.ncard_eq_toFinset_card C hfin]
  exact (by simpa using hC : IsErrorCode B (hfin.toFinset : Set (Fin n → Fin (M + 1)))
    ).card_le_maxErrorCodeCard

/-- Existence of an optimal $B$-error-correcting code attaining `maxErrorCodeCard B`. -/
theorem exists_isErrorCode_card_eq_maxErrorCodeCard {M n : ℕ} {α : Type*}
    (B : (Fin n → Fin (M + 1)) → Set α) :
    ∃ C : Finset (Fin n → Fin (M + 1)),
      IsErrorCode B (C : Set (Fin n → Fin (M + 1))) ∧ C.card = maxErrorCodeCard B := by
  classical
  let ℱ : Finset (Finset (Fin n → Fin (M + 1))) :=
    Finset.univ.filter fun C : Finset (Fin n → Fin (M + 1)) ↦
      IsErrorCode B (C : Set (Fin n → Fin (M + 1)))
  have hne : ℱ.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image ℱ Finset.card hne
  have hCerr : IsErrorCode B (C : Set (Fin n → Fin (M + 1))) := (Finset.mem_filter.mp hC).2
  refine ⟨C, hCerr, le_antisymm hCerr.card_le_maxErrorCodeCard ?_⟩
  rw [maxErrorCodeCard]
  exact Finset.sup_le fun D hD ↦ hmax D hD

/-- **Partition upper bound**: for any exhaustive family $\{P_i\}_{i \in s}$ covering $[0, M]^n$
(whether pairwise disjoint or overlapping),
$A_n^{\mathbb{E}}(M, t) \le \sum_{i \in s} A_n^{\mathbb{E}, i}(M, t)$. -/
theorem maxErrorCodeCard_le_sum_maxErrorCodeCardOn {M n : ℕ} {α ι : Type*}
    (B : (Fin n → Fin (M + 1)) → Set α) (s : Finset ι)
    (P : ι → Set (Fin n → Fin (M + 1)))
    (hcov : ∀ x : Fin n → Fin (M + 1), ∃ i ∈ s, x ∈ P i) :
    maxErrorCodeCard B ≤ ∑ i ∈ s, maxErrorCodeCardOn B (P i) := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_isErrorCode_card_eq_maxErrorCodeCard B
  have hsub_union : C ⊆ s.biUnion fun i ↦ C.filter (· ∈ P i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcov x
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
  have hpart : ∀ i ∈ s, (C.filter (· ∈ P i)).card ≤ maxErrorCodeCardOn B (P i) := by
    intro i _
    rw [maxErrorCodeCardOn]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · intro x hx y hy hne
      exact hC x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 hne
  calc maxErrorCodeCard B
      = C.card := hcard.symm
    _ ≤ (s.biUnion fun i ↦ C.filter (· ∈ P i)).card := Finset.card_le_card hsub_union
    _ ≤ ∑ i ∈ s, (C.filter (· ∈ P i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, maxErrorCodeCardOn B (P i) := Finset.sum_le_sum hpart

end GenericErrorCodes

/-! ### Channel error balls for $\mathbb{S}$, $\mathbb{L}$, $\mathbb{D}$, $\mathbb{I}$,
and $\mathbb{ID}$ -/

section ChannelErrorBalls

/-- Entrywise Hamming distance between two binary $M \times n$ matrices. -/
def matrixEntryHammingDist {M n : ℕ} (X R : Matrix (Fin M) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ R p.1 p.2).card

/-- Definitional unfolding of `matrixEntryHammingDist`. -/
theorem matrixEntryHammingDist_def {M n : ℕ} (X R : Matrix (Fin M) (Fin n) (ZMod 2)) :
    matrixEntryHammingDist X R =
      (Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ R p.1 p.2).card :=
  rfl

/-- Entrywise Hamming distance equals the sum of row Hamming distances. -/
theorem matrixEntryHammingDist_eq_sum_row {M n : ℕ} (X R : Matrix (Fin M) (Fin n) (ZMod 2)) :
    matrixEntryHammingDist X R = ∑ i : Fin M, hammingDist (X i) (R i) := by
  rw [matrixEntryHammingDist_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hammingDist, Finset.card_filter]

/-- Entrywise Hamming distance equals the sum of column Hamming distances. -/
theorem matrixEntryHammingDist_eq_sum_col {M n : ℕ} (X R : Matrix (Fin M) (Fin n) (ZMod 2)) :
    matrixEntryHammingDist X R =
      ∑ j : Fin n, hammingDist (fun i ↦ X i j) (fun i ↦ R i j) := by
  rw [matrixEntryHammingDist_def, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hammingDist, Finset.card_filter]

/-- Substitution error ball $B_t^{\mathbb{S}}(\mathbf{x})$ of radius $t$ around
$\mathbf{x} \in [0, M]^n$. -/
def subBall (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    Set (Matrix (Fin M) (Fin n) (ZMod 2)) :=
  {R : Matrix (Fin M) (Fin n) (ZMod 2) |
    ∃ X ∈ matrixSet M n x, matrixEntryHammingDist X R ≤ t}

/-- Definitional unfolding of `subBall`. -/
theorem subBall_def (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    subBall M n t x =
      {R : Matrix (Fin M) (Fin n) (ZMod 2) |
        ∃ X ∈ matrixSet M n x, matrixEntryHammingDist X R ≤ t} :=
  rfl

/-- Membership characterization for `subBall`. -/
@[simp, grind =]
theorem mem_subBall_iff {M n t : ℕ} {x : Fin n → Fin (M + 1)}
    {R : Matrix (Fin M) (Fin n) (ZMod 2)} :
    R ∈ subBall M n t x ↔ ∃ X ∈ matrixSet M n x, matrixEntryHammingDist X R ≤ t :=
  Iff.rfl

/-- A code $C \subseteq [0, M]^n$ is a $t$-substitution-correcting code
($\mathcal{C}_t^{\mathbb{S}}$). -/
def IsSubCode (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) : Prop :=
  IsErrorCode (subBall M n t) C

/-- Definitional unfolding of `IsSubCode`. -/
theorem isSubCode_def (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) :
    IsSubCode M n t C = IsErrorCode (subBall M n t) C :=
  rfl

/-- Equivalence characterization of `IsSubCode`. -/
@[simp, grind =]
theorem isSubCode_iff {M n t : ℕ} {C : Set (Fin n → Fin (M + 1))} :
    IsSubCode M n t C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (subBall M n t x) (subBall M n t y) :=
  Iff.rfl

/-- Maximum cardinality $A_n^{\mathbb{S}}(M, t)$ of a $t$-substitution-correcting code in
$[0, M]^n$. -/
noncomputable def maxSubCodeCard (M n t : ℕ) : ℕ :=
  maxErrorCodeCard (subBall M n t)

/-- Definitional unfolding of `maxSubCodeCard`. -/
theorem maxSubCodeCard_def (M n t : ℕ) :
    maxSubCodeCard M n t = maxErrorCodeCard (subBall M n t) :=
  rfl

/-- Every finite $t$-substitution-correcting code has cardinality at most `maxSubCodeCard`. -/
theorem IsSubCode.card_le_maxSubCodeCard {M n t : ℕ}
    {C : Finset (Fin n → Fin (M + 1))}
    (hC : IsSubCode M n t (C : Set (Fin n → Fin (M + 1)))) :
    C.card ≤ maxSubCodeCard M n t :=
  IsErrorCode.card_le_maxErrorCodeCard hC

/-- Every $t$-substitution-correcting code has `Set.ncard` at most `maxSubCodeCard`. -/
theorem IsSubCode.ncard_le_maxSubCodeCard {M n t : ℕ}
    {C : Set (Fin n → Fin (M + 1))} (hC : IsSubCode M n t C) :
    C.ncard ≤ maxSubCodeCard M n t :=
  IsErrorCode.ncard_le_maxErrorCodeCard hC

/-- Existence of an optimal $t$-substitution-correcting code attaining `maxSubCodeCard`. -/
theorem exists_isSubCode_card_eq_maxSubCodeCard (M n t : ℕ) :
    ∃ C : Finset (Fin n → Fin (M + 1)),
      IsSubCode M n t (C : Set (Fin n → Fin (M + 1))) ∧ C.card = maxSubCodeCard M n t :=
  exists_isErrorCode_card_eq_maxErrorCodeCard (subBall M n t)

/-- Strand-loss error ball $B_t^{\mathbb{L}}(\mathbf{x})$: all $(M - t) \times n$ binary
submatrices obtained by removing $t$ rows from some matrix representation
$X \in \mathcal{X}(\mathbf{x})$ (for $t \le M$). -/
def strandLossBall (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    Set (Matrix (Fin (M - t)) (Fin n) (ZMod 2)) :=
  {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2) |
    t ≤ M ∧ ∃ X ∈ matrixSet M n x, ∃ ι : Fin (M - t) ↪o Fin M,
      ∀ i : Fin (M - t), ∀ j : Fin n, R i j = X (ι i) j}

/-- Definitional unfolding of `strandLossBall`. -/
theorem strandLossBall_def (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    strandLossBall M n t x =
      {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2) |
        t ≤ M ∧ ∃ X ∈ matrixSet M n x, ∃ ι : Fin (M - t) ↪o Fin M,
          ∀ i : Fin (M - t), ∀ j : Fin n, R i j = X (ι i) j} :=
  rfl

/-- Membership characterization for `strandLossBall`. -/
@[simp, grind =]
theorem mem_strandLossBall_iff {M n t : ℕ} {x : Fin n → Fin (M + 1)}
    {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2)} :
    R ∈ strandLossBall M n t x ↔
      t ≤ M ∧ ∃ X ∈ matrixSet M n x, ∃ ι : Fin (M - t) ↪o Fin M,
        ∀ i : Fin (M - t), ∀ j : Fin n, R i j = X (ι i) j :=
  Iff.rfl

/-- A code $C \subseteq [0, M]^n$ is a $t$-strand-loss-correcting code
($\mathcal{C}_t^{\mathbb{L}}$). -/
def IsStrandLossCode (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) : Prop :=
  IsErrorCode (strandLossBall M n t) C

/-- Definitional unfolding of `IsStrandLossCode`. -/
theorem isStrandLossCode_def (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) :
    IsStrandLossCode M n t C = IsErrorCode (strandLossBall M n t) C :=
  rfl

/-- Equivalence characterization of `IsStrandLossCode`. -/
@[simp, grind =]
theorem isStrandLossCode_iff {M n t : ℕ} {C : Set (Fin n → Fin (M + 1))} :
    IsStrandLossCode M n t C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        Disjoint (strandLossBall M n t x) (strandLossBall M n t y) :=
  Iff.rfl

/-- Maximum cardinality $A_n^{\mathbb{L}}(M, t)$ of a $t$-strand-loss-correcting code in
$[0, M]^n$. -/
noncomputable def maxStrandLossCodeCard (M n t : ℕ) : ℕ :=
  maxErrorCodeCard (strandLossBall M n t)

/-- Definitional unfolding of `maxStrandLossCodeCard`. -/
theorem maxStrandLossCodeCard_def (M n t : ℕ) :
    maxStrandLossCodeCard M n t = maxErrorCodeCard (strandLossBall M n t) :=
  rfl

/-- Every finite $t$-strand-loss-correcting code has cardinality at most
`maxStrandLossCodeCard`. -/
theorem IsStrandLossCode.card_le_maxStrandLossCodeCard {M n t : ℕ}
    {C : Finset (Fin n → Fin (M + 1))}
    (hC : IsStrandLossCode M n t (C : Set (Fin n → Fin (M + 1)))) :
    C.card ≤ maxStrandLossCodeCard M n t :=
  IsErrorCode.card_le_maxErrorCodeCard hC

/-- Every $t$-strand-loss-correcting code has `Set.ncard` at most `maxStrandLossCodeCard`. -/
theorem IsStrandLossCode.ncard_le_maxStrandLossCodeCard {M n t : ℕ}
    {C : Set (Fin n → Fin (M + 1))} (hC : IsStrandLossCode M n t C) :
    C.ncard ≤ maxStrandLossCodeCard M n t :=
  IsErrorCode.ncard_le_maxErrorCodeCard hC

/-- Existence of an optimal $t$-strand-loss-correcting code attaining
`maxStrandLossCodeCard`. -/
theorem exists_isStrandLossCode_card_eq_maxStrandLossCodeCard (M n t : ℕ) :
    ∃ C : Finset (Fin n → Fin (M + 1)),
      IsStrandLossCode M n t (C : Set (Fin n → Fin (M + 1))) ∧
        C.card = maxStrandLossCodeCard M n t :=
  exists_isErrorCode_card_eq_maxErrorCodeCard (strandLossBall M n t)

/-- Deletion error ball $B_t^{\mathbb{D}}(\mathbf{x})$: all $M$-row binary list arrays obtained by
deleting a total of $t$ symbols across the $M$ rows of some $X \in \mathcal{X}(\mathbf{x})$. -/
def delBall (M n t : ℕ) (x : Fin n → Fin (M + 1)) : Set (Fin M → List (ZMod 2)) :=
  {R : Fin M → List (ZMod 2) |
    ∃ X ∈ matrixSet M n x,
      (∀ i : Fin M, R i <+ List.ofFn (X i)) ∧
      (∑ i : Fin M, (n - (R i).length)) = t}

/-- Definitional unfolding of `delBall`. -/
theorem delBall_def (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    delBall M n t x =
      {R : Fin M → List (ZMod 2) |
        ∃ X ∈ matrixSet M n x,
          (∀ i : Fin M, R i <+ List.ofFn (X i)) ∧
          (∑ i : Fin M, (n - (R i).length)) = t} :=
  rfl

/-- Membership characterization for `delBall`. -/
@[simp, grind =]
theorem mem_delBall_iff {M n t : ℕ} {x : Fin n → Fin (M + 1)}
    {R : Fin M → List (ZMod 2)} :
    R ∈ delBall M n t x ↔
      ∃ X ∈ matrixSet M n x,
        (∀ i : Fin M, R i <+ List.ofFn (X i)) ∧
        (∑ i : Fin M, (n - (R i).length)) = t :=
  Iff.rfl

/-- A code $C \subseteq [0, M]^n$ is a $t$-deletion-correcting code
($\mathcal{C}_t^{\mathbb{D}}$). -/
def IsDelCode (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) : Prop :=
  IsErrorCode (delBall M n t) C

/-- Definitional unfolding of `IsDelCode`. -/
theorem isDelCode_def (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) :
    IsDelCode M n t C = IsErrorCode (delBall M n t) C :=
  rfl

/-- Equivalence characterization of `IsDelCode`. -/
@[simp, grind =]
theorem isDelCode_iff {M n t : ℕ} {C : Set (Fin n → Fin (M + 1))} :
    IsDelCode M n t C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (delBall M n t x) (delBall M n t y) :=
  Iff.rfl

/-- Maximum cardinality $A_n^{\mathbb{D}}(M, t)$ of a $t$-deletion-correcting code in
$[0, M]^n$. -/
noncomputable def maxDelCodeCard (M n t : ℕ) : ℕ :=
  maxErrorCodeCard (delBall M n t)

/-- Definitional unfolding of `maxDelCodeCard`. -/
theorem maxDelCodeCard_def (M n t : ℕ) :
    maxDelCodeCard M n t = maxErrorCodeCard (delBall M n t) :=
  rfl

/-- Every finite $t$-deletion-correcting code has cardinality at most `maxDelCodeCard`. -/
theorem IsDelCode.card_le_maxDelCodeCard {M n t : ℕ}
    {C : Finset (Fin n → Fin (M + 1))}
    (hC : IsDelCode M n t (C : Set (Fin n → Fin (M + 1)))) :
    C.card ≤ maxDelCodeCard M n t :=
  IsErrorCode.card_le_maxErrorCodeCard hC

/-- Every $t$-deletion-correcting code has `Set.ncard` at most `maxDelCodeCard`. -/
theorem IsDelCode.ncard_le_maxDelCodeCard {M n t : ℕ}
    {C : Set (Fin n → Fin (M + 1))} (hC : IsDelCode M n t C) :
    C.ncard ≤ maxDelCodeCard M n t :=
  IsErrorCode.ncard_le_maxErrorCodeCard hC

/-- Existence of an optimal $t$-deletion-correcting code attaining `maxDelCodeCard`. -/
theorem exists_isDelCode_card_eq_maxDelCodeCard (M n t : ℕ) :
    ∃ C : Finset (Fin n → Fin (M + 1)),
      IsDelCode M n t (C : Set (Fin n → Fin (M + 1))) ∧ C.card = maxDelCodeCard M n t :=
  exists_isErrorCode_card_eq_maxErrorCodeCard (delBall M n t)

/-- Insertion error ball $B_t^{\mathbb{I}}(\mathbf{x})$: all $M$-row binary list arrays obtained by
inserting a total of $t$ symbols across the $M$ rows of some $X \in \mathcal{X}(\mathbf{x})$. -/
def insBall (M n t : ℕ) (x : Fin n → Fin (M + 1)) : Set (Fin M → List (ZMod 2)) :=
  {R : Fin M → List (ZMod 2) |
    ∃ X ∈ matrixSet M n x,
      (∀ i : Fin M, List.ofFn (X i) <+ R i) ∧
      (∑ i : Fin M, ((R i).length - n)) = t}

/-- Definitional unfolding of `insBall`. -/
theorem insBall_def (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    insBall M n t x =
      {R : Fin M → List (ZMod 2) |
        ∃ X ∈ matrixSet M n x,
          (∀ i : Fin M, List.ofFn (X i) <+ R i) ∧
          (∑ i : Fin M, ((R i).length - n)) = t} :=
  rfl

/-- Membership characterization for `insBall`. -/
@[simp, grind =]
theorem mem_insBall_iff {M n t : ℕ} {x : Fin n → Fin (M + 1)}
    {R : Fin M → List (ZMod 2)} :
    R ∈ insBall M n t x ↔
      ∃ X ∈ matrixSet M n x,
        (∀ i : Fin M, List.ofFn (X i) <+ R i) ∧
        (∑ i : Fin M, ((R i).length - n)) = t :=
  Iff.rfl

/-- Indel error ball $B_t^{\mathbb{ID}}(\mathbf{x})$: all $M$-row binary list arrays reachable from
some $X \in \mathcal{X}(\mathbf{x})$ via $t = t_d + t_i$ single-symbol insertions and deletions
across its rows. -/
def indelBall (M n t : ℕ) (x : Fin n → Fin (M + 1)) : Set (Fin M → List (ZMod 2)) :=
  {R : Fin M → List (ZMod 2) |
    ∃ X ∈ matrixSet M n x, ∃ k : Fin M → ℕ,
      (∑ i : Fin M, k i) = t ∧
      ∀ i : Fin M, PaperLib.List.HasInsdelSeq (List.ofFn (X i)) (R i) (k i)}

/-- Definitional unfolding of `indelBall`. -/
theorem indelBall_def (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    indelBall M n t x =
      {R : Fin M → List (ZMod 2) |
        ∃ X ∈ matrixSet M n x, ∃ k : Fin M → ℕ,
          (∑ i : Fin M, k i) = t ∧
          ∀ i : Fin M, PaperLib.List.HasInsdelSeq (List.ofFn (X i)) (R i) (k i)} :=
  rfl

/-- Membership characterization for `indelBall`. -/
@[simp, grind =]
theorem mem_indelBall_iff {M n t : ℕ} {x : Fin n → Fin (M + 1)}
    {R : Fin M → List (ZMod 2)} :
    R ∈ indelBall M n t x ↔
      ∃ X ∈ matrixSet M n x, ∃ k : Fin M → ℕ,
        (∑ i : Fin M, k i) = t ∧
        ∀ i : Fin M, PaperLib.List.HasInsdelSeq (List.ofFn (X i)) (R i) (k i) :=
  Iff.rfl

/-- A code $C \subseteq [0, M]^n$ is a $t$-indel-correcting code ($\mathcal{C}_t^{\mathbb{ID}}$). -/
def IsIndelCode (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) : Prop :=
  IsErrorCode (indelBall M n t) C

/-- Definitional unfolding of `IsIndelCode`. -/
theorem isIndelCode_def (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) :
    IsIndelCode M n t C = IsErrorCode (indelBall M n t) C :=
  rfl

/-- Equivalence characterization of `IsIndelCode`. -/
@[simp, grind =]
theorem isIndelCode_iff {M n t : ℕ} {C : Set (Fin n → Fin (M + 1))} :
    IsIndelCode M n t C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (indelBall M n t x) (indelBall M n t y) :=
  Iff.rfl

/-- Maximum cardinality $A_n^{\mathbb{ID}}(M, t)$ of a $t$-indel-correcting code in
$[0, M]^n$. -/
noncomputable def maxIndelCodeCard (M n t : ℕ) : ℕ :=
  maxErrorCodeCard (indelBall M n t)

/-- Definitional unfolding of `maxIndelCodeCard`. -/
theorem maxIndelCodeCard_def (M n t : ℕ) :
    maxIndelCodeCard M n t = maxErrorCodeCard (indelBall M n t) :=
  rfl

/-- Every finite $t$-indel-correcting code has cardinality at most `maxIndelCodeCard`. -/
theorem IsIndelCode.card_le_maxIndelCodeCard {M n t : ℕ}
    {C : Finset (Fin n → Fin (M + 1))}
    (hC : IsIndelCode M n t (C : Set (Fin n → Fin (M + 1)))) :
    C.card ≤ maxIndelCodeCard M n t :=
  IsErrorCode.card_le_maxErrorCodeCard hC

/-- Every $t$-indel-correcting code has `Set.ncard` at most `maxIndelCodeCard`. -/
theorem IsIndelCode.ncard_le_maxIndelCodeCard {M n t : ℕ}
    {C : Set (Fin n → Fin (M + 1))} (hC : IsIndelCode M n t C) :
    C.ncard ≤ maxIndelCodeCard M n t :=
  IsErrorCode.ncard_le_maxErrorCodeCard hC

/-- Existence of an optimal $t$-indel-correcting code attaining `maxIndelCodeCard`. -/
theorem exists_isIndelCode_card_eq_maxIndelCodeCard (M n t : ℕ) :
    ∃ C : Finset (Fin n → Fin (M + 1)),
      IsIndelCode M n t (C : Set (Fin n → Fin (M + 1))) ∧ C.card = maxIndelCodeCard M n t :=
  exists_isErrorCode_card_eq_maxErrorCodeCard (indelBall M n t)

end ChannelErrorBalls

/-! ### Running example -/

section RunningExample

/-- Concrete composite vector $\mathbf{x} = (3, 5, 3, 2) \in [0, 5]^4$. -/
def exampleOneVec : Fin 4 → Fin 6 := ![3, 5, 3, 2]

/-- Binary $5 \times 4$ matrix representation $X \in \mathcal{X}(\mathbf{x})$ for
$\mathbf{x} = (3, 5, 3, 2)$. -/
def exampleOneMatrix : Matrix (Fin 5) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 0],
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![1, 1, 1, 1],
    ![1, 1, 0, 1]
  ]

/-- Single-substitution noisy matrix $R^{\mathbb{S}} \in B_1^{\mathbb{S}}(\mathbf{x})$ for
$\mathbf{x} = (3, 5, 3, 2)$. -/
def exampleOneSubMatrix : Matrix (Fin 5) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 0],
    ![1, 1, 1, 0],
    ![0, 1, 1, 0],
    ![1, 1, 1, 1],
    ![1, 1, 0, 1]
  ]

/-- Single-strand-loss noisy matrix $R^{\mathbb{L}} \in B_1^{\mathbb{L}}(\mathbf{x})$ for
$\mathbf{x} = (3, 5, 3, 2)$. -/
def exampleOneStrandLossMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 0],
    ![1, 1, 1, 0],
    ![1, 1, 1, 1],
    ![1, 1, 0, 1]
  ]

/-- Single-deletion noisy matrix $R^{\mathbb{D}} \in B_1^{\mathbb{D}}(\mathbf{x})$ for
$\mathbf{x} = (3, 5, 3, 2)$. -/
def exampleOneDelMatrix : Fin 5 → List (ZMod 2) :=
  ![[0, 1, 1, 0], [1, 0, 0], [0, 1, 1, 0], [1, 1, 1, 1], [1, 1, 0, 1]]

/-- Single-insertion noisy matrix $R^{\mathbb{I}} \in B_1^{\mathbb{I}}(\mathbf{x})$ for
$\mathbf{x} = (3, 5, 3, 2)$. -/
def exampleOneInsMatrix : Fin 5 → List (ZMod 2) :=
  ![[0, 1, 1, 0], [1, 1, 0, 0], [0, 1, 0, 1, 0], [1, 1, 1, 1], [1, 1, 0, 1]]

/-- Verification that `exampleOneMatrix` belongs to $\mathcal{X}(\mathbf{x})$ for
$\mathbf{x} = (3, 5, 3, 2)$. -/
theorem exampleOneMatrix_mem_matrixSet :
    exampleOneMatrix ∈ matrixSet 5 4 exampleOneVec := by
  rw [mem_matrixSet_iff]
  decide

/-- Verification that `exampleOneSubMatrix` lies in $B_1^{\mathbb{S}}(\mathbf{x})$. -/
theorem exampleOneSubMatrix_mem_subBall :
    exampleOneSubMatrix ∈ subBall 5 4 1 exampleOneVec := by
  refine ⟨exampleOneMatrix, exampleOneMatrix_mem_matrixSet, ?_⟩
  decide

/-- Verification that `exampleOneStrandLossMatrix` lies in $B_1^{\mathbb{L}}(\mathbf{x})$. -/
theorem exampleOneStrandLossMatrix_mem_strandLossBall :
    exampleOneStrandLossMatrix ∈ strandLossBall 5 4 1 exampleOneVec := by
  let X' : Matrix (Fin 5) (Fin 4) (ZMod 2) :=
    Matrix.of ![
      ![0, 1, 1, 0],
      ![1, 1, 1, 0],
      ![0, 1, 0, 0],
      ![1, 1, 1, 1],
      ![1, 1, 0, 1]
    ]
  have hX' : X' ∈ matrixSet 5 4 exampleOneVec := by
    rw [mem_matrixSet_iff]
    decide
  refine ⟨by omega, X', hX', (2 : Fin 5).succAboveOrderEmb, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Verification that `exampleOneDelMatrix` lies in $B_1^{\mathbb{D}}(\mathbf{x})$. -/
theorem exampleOneDelMatrix_mem_delBall :
    exampleOneDelMatrix ∈ delBall 5 4 1 exampleOneVec := by
  refine ⟨exampleOneMatrix, exampleOneMatrix_mem_matrixSet, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · decide

/-- Verification that `exampleOneInsMatrix` lies in $B_1^{\mathbb{I}}(\mathbf{x})$. -/
theorem exampleOneInsMatrix_mem_insBall :
    exampleOneInsMatrix ∈ insBall 5 4 1 exampleOneVec := by
  refine ⟨exampleOneMatrix, exampleOneMatrix_mem_matrixSet, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · decide

end RunningExample

end Papers.arxiv_2404_12868
