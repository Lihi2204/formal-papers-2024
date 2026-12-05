module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avichai Cohen, Shaul Zemel, "Polynomial
   expressions for the dimensions of the representations of symmetric groups and restricted
   standard Young tableaux", arXiv:2410.16758, https://arxiv.org/abs/2410.16758, DOI:
   https://doi.org/10.1016/j.ejc.2025.104242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import Papers.arxiv_2410_16758.BinomialBasis
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

import Mathlib.Algebra.Polynomial.Roots

/-!
# Rasala's Polynomial of a Partition (`arXiv:2410.16758`, Section 2, Part I)

This module formalizes the first part of Section 2 (`\label{PolofPart}`) of Avichai Cohen and
Shaul Zemel, *Polynomial Expressions for the Dimensions of the Representations of Symmetric Groups
and Restricted Standard Young Tableaux* (`arXiv:2410.16758`,
`main.tex`), under standard Lean axioms.

Given a Young diagram `μ` of size `k = μ.card` and length `ℓ(μ) = μ.colLen 0`, prepending a top row
of length `n - k ≥ μ.rowLen 0` produces `μ.consRow (n - μ.card) _` of size `n`. Using the
Frame–Robinson–Thrall hook-length formula (`TauCeti.standardCount_mul_prod_hookLength`), we express
`TauCeti.standardCount (μ.consRow (n - μ.card) _)` as the evaluation at `n` of Rasala's degree-`k`
integer-valued polynomial `rasalaPoly μ : ℚ[X]`, establish its linear-factor divisibility,
uniqueness, and membership in `Polynomial.intValued ℤ ℚ`, and prove the unit forward-difference
identity relating `rasalaPoly μ` to the sum of `rasalaPoly (μ.erase v)` over inner corners
`v ∈ μ.corners`.

## Main declarations

* `colLen_zero_le_card`, `one_le_colLen_of_lt_rowLen_zero`,
  `eq_vertical_card_iff_rowLen_zero_le_one`, `eq_vertical_card_iff_colLen_zero_eq_card`,
  `exists_mem_corners_colLen_zero_erase_eq`: column bounds, single-column characterizations, and
  row-count-preserving corner existence.
* `mem_consRow_zero_iff`, `mem_consRow_succ_iff`, `card_consRow`, `colLen_consRow`,
  `hookLength_consRow_succ`, `hookLength_consRow_zero_of_lt`, `prod_hookLength_consRow`,
  `isCorner_consRow_zero_iff`, `erase_consRow_zero`, `isCorner_consRow_succ_iff`,
  `erase_consRow_succ`, `corners_consRow`: geometry, hooks, and inner corners of
  `YoungDiagram.consRow`.
* `standardCount_consRow_mul_eq`, `prod_sub_rasalaDenom_pos`, `cast_standardCount_consRow_eq_div`:
  exact hook-quotient formula for `TauCeti.standardCount (μ.consRow (n - μ.card) _)`.
* `standardCount_eq_sum_corners_iff`, `not_forall_standardCount_eq_sum_corners`,
  `standardCount_consRow_eq_add_sum_corners`, `standardCount_consRow_sub_card_eq_add_sum_corners`:
  branching scope (with empty-diagram disproof) and top-row corner decomposition.
* `rasalaDenomRoots`, `rasalaNumerRoots`, `rasalaPoly`, `degree_rasalaPoly`,
  `natDegree_rasalaPoly`, `eval_natCast_rasalaPoly`, `prod_X_sub_C_dvd_rasalaPoly`,
  `existsUnique_rasalaPoly`, `rasalaPoly_mem_intValued`, `comp_X_add_one_sub_rasalaPoly`:
  Rasala's polynomial, degree, evaluation, linear-factor divisibility, uniqueness,
  integer-valuedness, and unit forward-difference corner identity.

## Source correspondence

* `main.tex`, Section 2 (`\label{PolofPart}`, lines 166–258):
  * `\label{hookform}` (lines 185–187): `TauCeti.standardCount_mul_prod_hookLength`,
    `TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength`, `TauCeti.standardCount_pos`.
  * `\label{quotient}` (lines 190–209): `prod_hookLength_consRow`, `standardCount_consRow_mul_eq`,
    `prod_sub_rasalaDenom_pos`, `cast_standardCount_consRow_eq_div`.
  * `\label{fpol}` (lines 194–210): `rasalaDenomRoots`, `rasalaNumerRoots`, `rasalaPoly`,
    `degree_rasalaPoly`, `eval_natCast_rasalaPoly`, `prod_X_sub_C_dvd_rasalaPoly`,
    `existsUnique_rasalaPoly`, `rasalaPoly_mem_intValued`.
  * `\label{branching}` (lines 233–235): `TauCeti.standardCount_eq_sum_corners`,
    `standardCount_eq_sum_corners_iff`, `not_forall_standardCount_eq_sum_corners`.
  * `\label{decomf}` (lines 239–246): `standardCount_consRow_sub_card_eq_add_sum_corners`,
    `comp_X_add_one_sub_rasalaPoly`.
  * Row-preserving corner existence for `\label{poscoeff}` (lines 274–284):
    `exists_mem_corners_colLen_zero_erase_eq`.

## Formalization notes

1. **Missing nonemptiness guard in `\label{branching}` (line 234)**: Stated for "any partition
   $\lambda$", which fails at $\emptyset \vdash 0$ ($f^\emptyset = 1 \ne 0$). Paired with
   `standardCount_eq_sum_corners_iff` and `not_forall_standardCount_eq_sum_corners`.
2. **Prose threshold slip (line 190)**: "$n \ge \lambda_1$" is a slip for $n - k \ge \lambda_1$,
   i.e. `μ.card + μ.rowLen 0 ≤ n`.
3. **Top-row hook typo (line 208)**: $h_{1, j} = n - k + \lambda_1 - j + \mu_j$ contains a spurious
   $+\lambda_1$ dropped on line 209; in 0-indexing the hook length is `r₀ - j + μ.colLen j`.
-/

public section

namespace Papers.arxiv_2410_16758

open Polynomial YoungDiagram TauCeti
open scoped BigOperators Polynomial

/-! ### Column bounds, single-column characterizations, and top-row prepending -/

/-- The length `μ.colLen 0` of a Young diagram is at most its total number of cells `μ.card`. -/
theorem colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [μ.card_eq_sum_range_rowLen le_rfl]
  calc
    μ.colLen 0 = ∑ _i ∈ Finset.range (μ.colLen 0), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := Finset.sum_le_sum fun i hi ↦
      Nat.succ_le_of_lt (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)))

private lemma colLen_le_card (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.card :=
  (μ.colLen_anti 0 j (Nat.zero_le j)).trans (colLen_zero_le_card μ)

/-- Every column within the first row `j < μ.rowLen 0` has positive length `1 ≤ μ.colLen j`. -/
theorem one_le_colLen_of_lt_rowLen_zero {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 0) :
    1 ≤ μ.colLen j :=
  Nat.succ_le_of_lt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj))

private lemma colLen_eq_zero_of_rowLen_zero_le {μ : YoungDiagram} {j : ℕ} (hj : μ.rowLen 0 ≤ j) :
    μ.colLen j = 0 := by
  by_contra hne
  exact not_lt_of_ge hj (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)))

/-- A Young diagram equals the single-column shape `vertical μ.card` if and only if its top row has
length at most `1`. -/
theorem eq_vertical_card_iff_rowLen_zero_le_one {μ : YoungDiagram} :
    μ = vertical μ.card ↔ μ.rowLen 0 ≤ 1 := by
  refine ⟨fun h ↦ by rw [h, rowLen_vertical]; split_ifs <;> omega, fun h ↦ ?_⟩
  have hcard : μ.card = μ.colLen 0 := card_eq_colLen_of_rowLen_le_one h
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_vertical, hcard]
  by_cases hi : i < μ.colLen 0
  · rw [ite_eq_left hi]
    have hpos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
    have hle : μ.rowLen i ≤ 1 := (μ.rowLen_anti 0 i (Nat.zero_le i)).trans h
    omega
  · rw [ite_eq_right hi, rowLen_eq_zero_of_colLen_le (Nat.le_of_not_lt hi)]

/-- A Young diagram equals the single-column shape `vertical μ.card` if and only if its number of
rows `μ.colLen 0` equals `μ.card`. -/
theorem eq_vertical_card_iff_colLen_zero_eq_card {μ : YoungDiagram} :
    μ = vertical μ.card ↔ μ.colLen 0 = μ.card := by
  rw [eq_vertical_card_iff_rowLen_zero_le_one]
  refine ⟨fun h ↦ (card_eq_colLen_of_rowLen_le_one h).symm, fun h ↦ ?_⟩
  by_contra hgt
  have hcol0 : 0 < μ.colLen 0 :=
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < μ.rowLen 0))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcol0.ne'
  have hrest : m ≤ ∑ i ∈ Finset.range m, μ.rowLen (i + 1) := by
    calc
      m = ∑ _i ∈ Finset.range m, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range m, μ.rowLen (i + 1) := Finset.sum_le_sum fun i hi ↦ by
        have hlt : i + 1 < μ.colLen 0 := by have := Finset.mem_range.mp hi; omega
        exact Nat.succ_le_of_lt (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt))
  have hcard := μ.card_eq_sum_range_rowLen le_rfl
  rw [hm, Finset.sum_range_succ'] at hcard
  omega

/-- Any Young diagram `μ` distinct from `vertical μ.card` has first row of length at least `2`. -/
theorem two_le_rowLen_zero_of_ne_vertical {μ : YoungDiagram} (hμ : μ ≠ vertical μ.card) :
    2 ≤ μ.rowLen 0 := by
  have hnot : ¬ μ.rowLen 0 ≤ 1 := mt eq_vertical_card_iff_rowLen_zero_le_one.mpr hμ
  omega

/-- Any Young diagram `μ` distinct from `vertical μ.card` satisfies `μ.colLen 0 < μ.card`. -/
theorem colLen_zero_lt_card_of_ne_vertical {μ : YoungDiagram} (hμ : μ ≠ vertical μ.card) :
    μ.colLen 0 < μ.card :=
  lt_of_le_of_ne (colLen_zero_le_card μ) (mt eq_vertical_card_iff_colLen_zero_eq_card.mpr hμ)

/-- Any Young diagram `μ` distinct from `vertical μ.card` has at least `2` cells. -/
theorem two_le_card_of_ne_vertical {μ : YoungDiagram} (hμ : μ ≠ vertical μ.card) :
    2 ≤ μ.card := by
  have hrow : 2 ≤ μ.rowLen 0 := two_le_rowLen_zero_of_ne_vertical hμ
  have hcol : 1 ≤ μ.colLen 0 :=
    Nat.succ_le_of_lt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega)))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : μ.colLen 0 ≠ 0)
  have hcard := μ.card_eq_sum_range_rowLen le_rfl
  rw [hm, Finset.sum_range_succ'] at hcard
  omega

/-- Every Young diagram `μ` distinct from `vertical μ.card` admits an inner corner `v ∈ μ.corners`
whose erasure preserves the number of rows `(μ.erase v).colLen 0 = μ.colLen 0`. -/
theorem exists_mem_corners_colLen_zero_erase_eq {μ : YoungDiagram} (hμ : μ ≠ vertical μ.card) :
    ∃ v ∈ μ.corners, (μ.erase v).colLen 0 = μ.colLen 0 := by
  have hrow : 2 ≤ μ.rowLen 0 := two_le_rowLen_zero_of_ne_vertical hμ
  have hcol_pos : 0 < μ.colLen (μ.rowLen 0 - 1) := one_le_colLen_of_lt_rowLen_zero (by omega)
  have hc : IsCorner μ (μ.colLen (μ.rowLen 0 - 1) - 1, μ.rowLen 0 - 1) := by
    rw [isCorner_def, mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_colLen]
    have hanti : μ.rowLen (μ.colLen (μ.rowLen 0 - 1) - 1) ≤ μ.rowLen 0 :=
      μ.rowLen_anti 0 _ (Nat.zero_le _)
    dsimp only
    omega
  refine ⟨(μ.colLen (μ.rowLen 0 - 1) - 1, μ.rowLen 0 - 1), mem_corners.mpr hc, ?_⟩
  rw [hc.colLen_erase, ite_eq_right (by dsimp only; omega)]

private lemma consRow_congr {r₁ r₂ : ℕ} (μ : YoungDiagram) (hr₁ : μ.rowLen 0 ≤ r₁)
    (hr₂ : μ.rowLen 0 ≤ r₂) (h : r₁ = r₂) :
    μ.consRow r₁ hr₁ = μ.consRow r₂ hr₂ := by
  subst h
  rfl

/-- Cell `(0, j)` lies in `μ.consRow r₀ hr₀` if and only if `j < r₀`. -/
@[scoped simp]
theorem mem_consRow_zero_iff (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) (j : ℕ) :
    (0, j) ∈ μ.consRow r₀ hr₀ ↔ j < r₀ := by
  rw [mem_iff_lt_rowLen, rowLen_consRow_zero]

/-- Cell `(i + 1, j)` lies in `μ.consRow r₀ hr₀` if and only if `(i, j) ∈ μ`. -/
@[scoped simp]
theorem mem_consRow_succ_iff (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) (i j : ℕ) :
    (i + 1, j) ∈ μ.consRow r₀ hr₀ ↔ (i, j) ∈ μ := by
  rw [mem_iff_lt_rowLen, rowLen_consRow_succ, ← mem_iff_lt_rowLen]

/-- Column `j` of `μ.consRow r₀ hr₀` has length `μ.colLen j + 1` for `j < r₀` and `0` otherwise. -/
@[scoped simp]
theorem colLen_consRow (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) (j : ℕ) :
    (μ.consRow r₀ hr₀).colLen j = if j < r₀ then μ.colLen j + 1 else 0 := by
  split_ifs with hj
  · refine le_antisymm ?_ ?_
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_consRow_succ_iff, mem_iff_lt_colLen]
      exact lt_irrefl _
    · rw [Nat.succ_le_iff, ← mem_iff_lt_colLen]
      rcases eq_or_ne (μ.colLen j) 0 with h0 | hpos
      · rwa [h0, mem_consRow_zero_iff]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        rw [hk, mem_consRow_succ_iff, mem_iff_lt_colLen]
        omega
  · by_contra hne
    exact hj ((mem_consRow_zero_iff r₀ μ hr₀ j).mp
      (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)))

/-- For `j < r₀`, column `j` of `μ.consRow r₀ hr₀` has length `μ.colLen j + 1`. -/
theorem colLen_consRow_of_lt {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {j : ℕ}
    (hj : j < r₀) :
    (μ.consRow r₀ hr₀).colLen j = μ.colLen j + 1 := by
  rw [colLen_consRow, ite_eq_left hj]

/-- For `j < μ.rowLen 0`, column `j` of `μ.consRow r₀ hr₀` has length `μ.colLen j + 1`. -/
theorem colLen_consRow_of_lt_rowLen {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {j : ℕ}
    (hj : j < μ.rowLen 0) :
    (μ.consRow r₀ hr₀).colLen j = μ.colLen j + 1 :=
  colLen_consRow_of_lt hr₀ (hj.trans_le hr₀)

/-- For `μ.rowLen 0 ≤ j < r₀`, column `j` of `μ.consRow r₀ hr₀` has length `1`. -/
theorem colLen_consRow_of_rowLen_le {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {j : ℕ}
    (hj₁ : μ.rowLen 0 ≤ j) (hj₂ : j < r₀) :
    (μ.consRow r₀ hr₀).colLen j = 1 := by
  rw [colLen_consRow_of_lt hr₀ hj₂, colLen_eq_zero_of_rowLen_zero_le hj₁]

/-- For `r₀ ≤ j`, column `j` of `μ.consRow r₀ hr₀` is empty. -/
theorem colLen_consRow_eq_zero_of_le {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {j : ℕ}
    (hj : r₀ ≤ j) :
    (μ.consRow r₀ hr₀).colLen j = 0 := by
  rw [colLen_consRow, ite_eq_right (not_lt_of_ge hj)]

/-- Prepending a top row of length `r₀` increases the cell count by `r₀`. -/
@[scoped simp]
theorem card_consRow (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) :
    (μ.consRow r₀ hr₀).card = r₀ + μ.card := by
  have hcol : (μ.consRow r₀ hr₀).colLen 0 ≤ μ.colLen 0 + 1 := by
    rw [colLen_consRow]; split_ifs <;> omega
  rw [(μ.consRow r₀ hr₀).card_eq_sum_range_rowLen hcol, Finset.sum_range_succ',
    rowLen_consRow_zero, add_comm, μ.card_eq_sum_range_rowLen le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_consRow_succ r₀ μ hr₀ i

/-- When `μ.card + μ.rowLen 0 ≤ n`, prepending a top row of length `n - μ.card` produces a diagram
of `n` cells. -/
theorem card_consRow_sub_card {μ : YoungDiagram} {n : ℕ} (hn : μ.card + μ.rowLen 0 ≤ n) :
    (μ.consRow (n - μ.card) (by omega)).card = n := by
  rw [card_consRow]
  omega

/-- Hook lengths in rows strictly below the top row of `μ.consRow r₀ hr₀` coincide with the
corresponding hook lengths in `μ`. -/
theorem hookLength_consRow_succ {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {i j : ℕ}
    (hij : (i, j) ∈ μ) :
    (μ.consRow r₀ hr₀).hookLength (i + 1, j) = μ.hookLength (i, j) := by
  have hjr : j < r₀ :=
    (mem_iff_lt_rowLen.mp hij).trans_le ((μ.rowLen_anti 0 i (Nat.zero_le i)).trans hr₀)
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_consRow_succ,
    colLen_consRow_of_lt hr₀ hjr]
  omega

/-- Every top-row cell `(0, j)` (`j < r₀`) of `μ.consRow r₀ hr₀` has hook length
`r₀ - j + μ.colLen j`. -/
theorem hookLength_consRow_zero_of_lt {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {j : ℕ}
    (hj : j < r₀) :
    (μ.consRow r₀ hr₀).hookLength (0, j) = r₀ - j + μ.colLen j := by
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_consRow_zero,
    colLen_consRow_of_lt hr₀ hj]
  omega

/-- Within the first `μ.rowLen 0` columns (`j < μ.rowLen 0`), the top-row cell `(0, j)` of
`μ.consRow r₀ hr₀` has hook length `r₀ - j + μ.colLen j`. -/
theorem hookLength_consRow_zero_of_lt_rowLen {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀)
    {j : ℕ} (hj : j < μ.rowLen 0) :
    (μ.consRow r₀ hr₀).hookLength (0, j) = r₀ - j + μ.colLen j :=
  hookLength_consRow_zero_of_lt hr₀ (hj.trans_le hr₀)

/-- Beyond `μ.rowLen 0` (`μ.rowLen 0 ≤ j < r₀`), the top-row cell `(0, j)` of `μ.consRow r₀ hr₀`
has hook length `r₀ - j`. -/
theorem hookLength_consRow_zero_of_rowLen_le {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀)
    {j : ℕ} (hj₁ : μ.rowLen 0 ≤ j) (hj₂ : j < r₀) :
    (μ.consRow r₀ hr₀).hookLength (0, j) = r₀ - j := by
  rw [hookLength_consRow_zero_of_lt hr₀ hj₂, colLen_eq_zero_of_rowLen_zero_le hj₁, add_zero]

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    ∏ k ∈ Finset.range m, (m - k) = m.factorial := by
  rw [← Finset.prod_range_reflect (fun k ↦ m - k) m,
    Finset.prod_congr rfl fun k hk ↦ show m - (m - 1 - k) = k + 1 by
      have := Finset.mem_range.mp hk; omega]
  exact Finset.prod_range_add_one_eq_factorial m

private lemma prod_range_sub_mul_factorial {m n : ℕ} (hmn : m ≤ n) :
    (∏ i ∈ Finset.range m, (n - i)) * (n - m).factorial = n.factorial := by
  rw [← prod_range_sub_eq_factorial (n - m),
    Finset.prod_congr (s₁ := Finset.range (n - m)) rfl fun k _ ↦
      show n - m - k = n - (m + k) by omega,
    ← Finset.prod_range_add _ m (n - m), Nat.add_sub_cancel' hmn, prod_range_sub_eq_factorial]

/-- Product of all hook lengths of `μ.consRow r₀ hr₀` factored into the first `μ.rowLen 0` top-row
hooks, the overhanging factorial `(r₀ - μ.rowLen 0)!`, and the hook product of `μ`. -/
theorem prod_hookLength_consRow (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) :
    ∏ c ∈ (μ.consRow r₀ hr₀).cells, (μ.consRow r₀ hr₀).hookLength c =
      (∏ j ∈ Finset.range (μ.rowLen 0), (r₀ - j + μ.colLen j)) *
        (r₀ - μ.rowLen 0).factorial * ∏ c ∈ μ.cells, μ.hookLength c := by
  have hcol : (μ.consRow r₀ hr₀).colLen 0 ≤ μ.colLen 0 + 1 := by
    rw [colLen_consRow]; split_ifs <;> omega
  rw [(μ.consRow r₀ hr₀).prod_cells_eq_prod_range hcol, Finset.prod_range_succ',
    rowLen_consRow_zero, mul_comm _ (∏ j ∈ Finset.range r₀, _)]
  have hlower :
      (∏ i ∈ Finset.range (μ.colLen 0),
          ∏ j ∈ Finset.range ((μ.consRow r₀ hr₀).rowLen (i + 1)),
            (μ.consRow r₀ hr₀).hookLength (i + 1, j)) =
        ∏ c ∈ μ.cells, μ.hookLength c := by
    rw [μ.prod_cells_eq_prod_range le_rfl]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [rowLen_consRow_succ]
    exact Finset.prod_congr rfl fun j hj ↦
      hookLength_consRow_succ hr₀ (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  have hrange : Finset.range r₀ = Finset.range (μ.rowLen 0 + (r₀ - μ.rowLen 0)) :=
    congrArg Finset.range (Nat.add_sub_cancel' hr₀).symm
  rw [hlower, hrange, Finset.prod_range_add]
  congr 2
  · exact Finset.prod_congr rfl fun j hj ↦
      hookLength_consRow_zero_of_lt_rowLen hr₀ (Finset.mem_range.mp hj)
  · rw [← prod_range_sub_eq_factorial (r₀ - μ.rowLen 0)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hlt : k < r₀ - μ.rowLen 0 := Finset.mem_range.mp hk
    rw [hookLength_consRow_zero_of_rowLen_le hr₀ (Nat.le_add_right _ _) (by omega)]
    omega

/-- A top-row cell `(0, j)` is a corner of `μ.consRow r₀ hr₀` if and only if `μ.rowLen 0 < r₀` and
`j = r₀ - 1`. -/
@[scoped simp]
theorem isCorner_consRow_zero_iff {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) (j : ℕ) :
    IsCorner (μ.consRow r₀ hr₀) (0, j) ↔ μ.rowLen 0 < r₀ ∧ j = r₀ - 1 := by
  rw [isCorner_def, mem_consRow_zero_iff, mem_consRow_zero_iff,
    show (0 + 1, j) = (1, j) from rfl, mem_consRow_succ_iff, mem_iff_lt_rowLen]
  omega

/-- When `μ.rowLen 0 < r₀`, the rightmost cell `(0, r₀ - 1)` of the top row is a corner of
`μ.consRow r₀ hlt.le`. -/
theorem isCorner_consRow_zero {r₀ : ℕ} {μ : YoungDiagram} (hlt : μ.rowLen 0 < r₀) :
    IsCorner (μ.consRow r₀ hlt.le) (0, r₀ - 1) :=
  (isCorner_consRow_zero_iff hlt.le (r₀ - 1)).mpr ⟨hlt, rfl⟩

/-- When `μ.rowLen 0 < r₀`, erasing the top-row corner `(0, r₀ - 1)` from `μ.consRow r₀ hlt.le`
shortens the top row to `r₀ - 1`. -/
theorem erase_consRow_zero {r₀ : ℕ} {μ : YoungDiagram} (hlt : μ.rowLen 0 < r₀) :
    (μ.consRow r₀ hlt.le).erase (0, r₀ - 1) = μ.consRow (r₀ - 1) (by omega) := by
  have hc : IsCorner (μ.consRow r₀ hlt.le) (0, r₀ - 1) := isCorner_consRow_zero hlt
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases i with _ | k
  · rw [hc.rowLen_erase, ite_eq_left rfl, rowLen_consRow_zero, rowLen_consRow_zero]
  · rw [hc.rowLen_erase, ite_eq_right (Nat.succ_ne_zero k).symm, rowLen_consRow_succ,
      rowLen_consRow_succ]

/-- A cell `(i + 1, j)` in row `i + 1` is a corner of `μ.consRow r₀ hr₀` if and only if `(i, j)` is
a corner of `μ`. -/
@[scoped simp]
theorem isCorner_consRow_succ_iff (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) (i j : ℕ) :
    IsCorner (μ.consRow r₀ hr₀) (i + 1, j) ↔ IsCorner μ (i, j) := by
  rw [isCorner_def, isCorner_def, mem_consRow_succ_iff, mem_consRow_succ_iff,
    show (i + 1 + 1, j) = ((i + 1) + 1, j) from rfl, mem_consRow_succ_iff]

/-- Erasing a lower-row corner `(v.1 + 1, v.2)` from `μ.consRow r₀ hr₀` commutes with `consRow`. -/
theorem erase_consRow_succ {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) {v : ℕ × ℕ}
    (hv : IsCorner μ v) :
    (μ.consRow r₀ hr₀).erase (v.1 + 1, v.2) =
      (μ.erase v).consRow r₀ ((rowLen_le_of_le (erase_le μ v) 0).trans hr₀) := by
  have hc : IsCorner (μ.consRow r₀ hr₀) (v.1 + 1, v.2) :=
    (isCorner_consRow_succ_iff r₀ μ hr₀ v.1 v.2).mpr hv
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases i with _ | k
  · rw [hc.rowLen_erase, ite_eq_right (Nat.succ_ne_zero v.1), rowLen_consRow_zero,
      rowLen_consRow_zero]
  · rw [hc.rowLen_erase, rowLen_consRow_succ, rowLen_consRow_succ, hv.rowLen_erase]
    simp only [Nat.add_right_cancel_iff]

/-- When `μ.rowLen 0 < r₀`, the corners of `μ.consRow r₀ hlt.le` consist of `(0, r₀ - 1)` together
with the shifted corners `(v.1 + 1, v.2)` for `v ∈ μ.corners`. -/
theorem corners_consRow {r₀ : ℕ} {μ : YoungDiagram} (hlt : μ.rowLen 0 < r₀) :
    (μ.consRow r₀ hlt.le).corners =
      insert (0, r₀ - 1) (μ.corners.image fun v ↦ (v.1 + 1, v.2)) := by
  ext ⟨a, b⟩
  simp only [mem_corners, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
  rcases a with _ | i
  · rw [isCorner_consRow_zero_iff hlt.le b]
    simp [hlt]
  · simp only [isCorner_consRow_succ_iff, Nat.add_one_ne_zero, false_and, false_or,
      Nat.add_right_cancel_iff]
    exact ⟨fun hi ↦ ⟨(i, b), hi, rfl, rfl⟩, fun ⟨⟨_, _⟩, hi, rfl, rfl⟩ ↦ hi⟩

/-! ### Hook quotient formula and corner branching for `standardCount` -/

/-- Exact multiplicative hook-quotient identity in `ℕ` for `μ.consRow (n - μ.card) _` when
`μ.card + μ.rowLen 0 ≤ n`. -/
theorem standardCount_consRow_mul_eq (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    standardCount (μ.consRow (n - μ.card) (by omega)) *
        (μ.card.factorial *
          ∏ j ∈ Finset.range (μ.rowLen 0), (n - (μ.card + j - μ.colLen j))) =
      standardCount μ * ∏ i ∈ Finset.range (μ.card + μ.rowLen 0), (n - i) := by
  let ν := μ.consRow (n - μ.card) (by omega)
  have hfac_pos : 0 < (n - (μ.card + μ.rowLen 0)).factorial * ∏ c ∈ μ.cells, μ.hookLength c :=
    Nat.mul_pos (Nat.factorial_pos _) μ.prod_hookLength_pos
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have hhook_ν := standardCount_mul_prod_hookLength ν
  rw [card_consRow_sub_card hn] at hhook_ν
  have hhook_μ := standardCount_mul_prod_hookLength μ
  have hprod_ν := prod_hookLength_consRow (n - μ.card) μ (by omega)
  have hsub1 : n - μ.card - μ.rowLen 0 = n - (μ.card + μ.rowLen 0) := by omega
  have hprod_top :
      (∏ j ∈ Finset.range (μ.rowLen 0), (n - μ.card - j + μ.colLen j)) =
        ∏ j ∈ Finset.range (μ.rowLen 0), (n - (μ.card + j - μ.colLen j)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjlt : j < μ.rowLen 0 := Finset.mem_range.mp hj
      have hcol : μ.colLen j ≤ μ.card :=
        (μ.colLen_anti 0 j (Nat.zero_le j)).trans (colLen_zero_le_card μ)
      omega
  rw [hsub1, hprod_top] at hprod_ν
  calc
    standardCount ν *
        (μ.card.factorial *
          ∏ j ∈ Finset.range (μ.rowLen 0), (n - (μ.card + j - μ.colLen j))) *
        ((n - (μ.card + μ.rowLen 0)).factorial * ∏ c ∈ μ.cells, μ.hookLength c)
        = (standardCount ν * ∏ c ∈ ν.cells, ν.hookLength c) * μ.card.factorial := by
          rw [hprod_ν]; ring
    _ = n.factorial * (standardCount μ * ∏ c ∈ μ.cells, μ.hookLength c) := by
          rw [hhook_ν, hhook_μ]
    _ = standardCount μ *
          ((∏ i ∈ Finset.range (μ.card + μ.rowLen 0), (n - i)) *
            (n - (μ.card + μ.rowLen 0)).factorial) *
          ∏ c ∈ μ.cells, μ.hookLength c := by
          rw [prod_range_sub_mul_factorial hn]; ring
    _ = standardCount μ * (∏ i ∈ Finset.range (μ.card + μ.rowLen 0), (n - i)) *
          ((n - (μ.card + μ.rowLen 0)).factorial * ∏ c ∈ μ.cells, μ.hookLength c) := by ring

/-- When `μ.card + μ.rowLen 0 ≤ n`, the rational denominator
`(μ.card.factorial : ℚ) * ∏ j ∈ Finset.range (μ.rowLen 0), ((n : ℚ) - (μ.card + j - μ.colLen j))`
is strictly positive. -/
theorem prod_sub_rasalaDenom_pos (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (0 : ℚ) < (μ.card.factorial : ℚ) *
      ∏ j ∈ Finset.range (μ.rowLen 0), ((n : ℚ) - ((μ.card + j - μ.colLen j : ℕ) : ℚ)) := by
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Finset.prod_pos fun j hj ↦ ?_)
  have hjlt : j < μ.rowLen 0 := Finset.mem_range.mp hj
  have hcol : 1 ≤ μ.colLen j := one_le_colLen_of_lt_rowLen_zero hjlt
  exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))

/-- Rational quotient formula for `standardCount (μ.consRow (n - μ.card) _)` when
`μ.card + μ.rowLen 0 ≤ n`, with strictly positive denominator. -/
theorem cast_standardCount_consRow_eq_div (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) =
      ((standardCount μ : ℚ) *
          ∏ i ∈ Finset.range (μ.card + μ.rowLen 0), ((n : ℚ) - (i : ℚ))) /
        ((μ.card.factorial : ℚ) *
          ∏ j ∈ Finset.range (μ.rowLen 0),
            ((n : ℚ) - ((μ.card + j - μ.colLen j : ℕ) : ℚ))) := by
  rw [eq_div_iff (prod_sub_rasalaDenom_pos μ hn).ne']
  have hmul := congrArg (Nat.cast : ℕ → ℚ) (standardCount_consRow_mul_eq μ hn)
  push_cast at hmul
  have hnum :
      (∏ i ∈ Finset.range (μ.card + μ.rowLen 0), ((n - i : ℕ) : ℚ)) =
        ∏ i ∈ Finset.range (μ.card + μ.rowLen 0), ((n : ℚ) - (i : ℚ)) :=
    Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hn)
  have hden :
      (∏ j ∈ Finset.range (μ.rowLen 0), ((n - (μ.card + j - μ.colLen j) : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range (μ.rowLen 0),
          ((n : ℚ) - ((μ.card + j - μ.colLen j : ℕ) : ℚ)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjlt : j < μ.rowLen 0 := Finset.mem_range.mp hj
      have hcol : 1 ≤ μ.colLen j := one_le_colLen_of_lt_rowLen_zero hjlt
      exact Nat.cast_sub (by omega)
  rwa [hnum, hden] at hmul

/-- The corner branching recursion `standardCount μ = ∑ v ∈ μ.corners, standardCount (μ.erase v)`
holds if and only if `0 < μ.card`. -/
theorem standardCount_eq_sum_corners_iff (μ : YoungDiagram) :
    standardCount μ = ∑ v ∈ μ.corners, standardCount (μ.erase v) ↔ 0 < μ.card := by
  refine ⟨fun h ↦ ?_, standardCount_eq_sum_corners⟩
  by_contra h0
  have hcells : μ.cells = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have hcorners : μ.corners = ∅ := Finset.subset_empty.mp (hcells ▸ μ.corners_subset_cells)
  rw [hcorners, Finset.sum_empty] at h
  exact standardCount_ne_zero μ h

/-- Refutation of the unguarded corner branching rule over all Young diagrams: at the empty
diagram `⊥`, `standardCount ⊥ = 1` whereas `⊥.corners = ∅` gives sum `0`. -/
theorem not_forall_standardCount_eq_sum_corners :
    ¬ ∀ μ : YoungDiagram, standardCount μ = ∑ v ∈ μ.corners, standardCount (μ.erase v) := by
  intro hall
  have hbot : 0 < (⊥ : YoungDiagram).card := (standardCount_eq_sum_corners_iff ⊥).mp (hall ⊥)
  simp at hbot

/-- Corner branching for `standardCount (μ.consRow r₀ hlt.le)` when `μ.rowLen 0 < r₀`. -/
theorem standardCount_consRow_eq_add_sum_corners {r₀ : ℕ} {μ : YoungDiagram}
    (hlt : μ.rowLen 0 < r₀) :
    standardCount (μ.consRow r₀ hlt.le) =
      standardCount (μ.consRow (r₀ - 1) (by omega)) +
        ∑ v ∈ μ.corners,
          standardCount ((μ.erase v).consRow r₀
            ((rowLen_le_of_le (erase_le μ v) 0).trans hlt.le)) := by
  have hpos : 0 < (μ.consRow r₀ hlt.le).card := by rw [card_consRow]; omega
  rw [standardCount_eq_sum_corners hpos, corners_consRow hlt, Finset.sum_insert (by simp),
    erase_consRow_zero hlt]
  congr 1
  have hinj : ∀ u ∈ μ.corners, ∀ v ∈ μ.corners, (u.1 + 1, u.2) = (v.1 + 1, v.2) → u = v := by
    rintro ⟨u₁, u₂⟩ _ ⟨v₁, v₂⟩ _ h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [erase_consRow_succ hlt.le (mem_corners.mp hv)]

/-- Corner decomposition of `standardCount (μ.consRow (n - μ.card) _)` when
`μ.card + μ.rowLen 0 + 1 ≤ n`. -/
theorem standardCount_consRow_sub_card_eq_add_sum_corners (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 + 1 ≤ n) :
    standardCount (μ.consRow (n - μ.card) (by omega)) =
      standardCount (μ.consRow (n - 1 - μ.card) (by omega)) +
        ∑ v ∈ μ.corners,
          standardCount ((μ.erase v).consRow (n - 1 - (μ.card - 1)) (by
            have := rowLen_le_of_le (erase_le μ v) 0
            have : μ.rowLen 0 ≤ μ.card := by simpa using colLen_zero_le_card μ.transpose
            omega)) := by
  have hlt : μ.rowLen 0 < n - μ.card := by omega
  rw [standardCount_consRow_eq_add_sum_corners hlt]
  congr 1
  · exact congrArg standardCount (consRow_congr μ _ _ (by omega))
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hpos : 0 < μ.card := (mem_corners.mp hv).card_pos
    exact congrArg standardCount (consRow_congr (μ.erase v) _ _ (by omega))

/-! ### Rasala's polynomial `rasalaPoly` and its fundamental properties -/

/-- The map `j ↦ μ.card + j - μ.colLen j` is strictly monotone on all of `ℕ`. -/
theorem strictMono_card_add_sub_colLen (μ : YoungDiagram) :
    StrictMono fun j : ℕ ↦ μ.card + j - μ.colLen j := by
  intro j₁ j₂ hj
  have hanti : μ.colLen j₂ ≤ μ.colLen j₁ := μ.colLen_anti j₁ j₂ hj.le
  have hle : μ.colLen j₁ ≤ μ.card := colLen_le_card μ j₁
  dsimp only
  omega

/-- The set of `μ.rowLen 0` denominator roots `μ.card + j - μ.colLen j` (`0 ≤ j < μ.rowLen 0`)
canceled in Rasala's hook quotient. -/
def rasalaDenomRoots (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.rowLen 0)).image fun j ↦ μ.card + j - μ.colLen j

/-- Definitional unfolding of `rasalaDenomRoots`. -/
theorem rasalaDenomRoots_def (μ : YoungDiagram) :
    rasalaDenomRoots μ = (Finset.range (μ.rowLen 0)).image fun j ↦ μ.card + j - μ.colLen j := by
  rfl

/-- Membership characterization for `rasalaDenomRoots`. -/
@[scoped simp]
theorem mem_rasalaDenomRoots {μ : YoungDiagram} {x : ℕ} :
    x ∈ rasalaDenomRoots μ ↔ ∃ j < μ.rowLen 0, μ.card + j - μ.colLen j = x := by
  simp [rasalaDenomRoots]

/-- The empty diagram has no denominator roots. -/
@[simp, grind =]
theorem rasalaDenomRoots_bot : rasalaDenomRoots (⊥ : YoungDiagram) = ∅ := by
  simp [rasalaDenomRoots]

/-- `rasalaDenomRoots μ` has cardinality `μ.rowLen 0`. -/
@[scoped simp]
theorem card_rasalaDenomRoots (μ : YoungDiagram) :
    (rasalaDenomRoots μ).card = μ.rowLen 0 := by
  rw [rasalaDenomRoots,
    Finset.card_image_of_injective _ (strictMono_card_add_sub_colLen μ).injective,
    Finset.card_range]

/-- Every denominator root lies in the half-open interval
`Finset.Ico (μ.card - μ.colLen 0) (μ.card + μ.rowLen 0)`. -/
theorem rasalaDenomRoots_subset_Ico (μ : YoungDiagram) :
    rasalaDenomRoots μ ⊆ Finset.Ico (μ.card - μ.colLen 0) (μ.card + μ.rowLen 0) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_rasalaDenomRoots.mp hx
  rw [Finset.mem_Ico]
  have hcol0 : μ.colLen 0 ≤ μ.card := colLen_zero_le_card μ
  have hanti : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le j)
  have hpos : 1 ≤ μ.colLen j := one_le_colLen_of_lt_rowLen_zero hj
  omega

/-- Every denominator root is strictly smaller than `μ.card + μ.rowLen 0`. -/
theorem rasalaDenomRoots_subset_range (μ : YoungDiagram) :
    rasalaDenomRoots μ ⊆ Finset.range (μ.card + μ.rowLen 0) := fun _ hx ↦
  Finset.mem_range.mpr (Finset.mem_Ico.mp (rasalaDenomRoots_subset_Ico μ hx)).2

/-- The set of `μ.card` surviving linear-factor roots of Rasala's polynomial inside
`Finset.range (μ.card + μ.rowLen 0)`. -/
def rasalaNumerRoots (μ : YoungDiagram) : Finset ℕ :=
  Finset.range (μ.card + μ.rowLen 0) \ rasalaDenomRoots μ

/-- Definitional unfolding of `rasalaNumerRoots`. -/
theorem rasalaNumerRoots_def (μ : YoungDiagram) :
    rasalaNumerRoots μ = Finset.range (μ.card + μ.rowLen 0) \ rasalaDenomRoots μ := by
  rfl

/-- Membership characterization for `rasalaNumerRoots`. -/
@[scoped simp]
theorem mem_rasalaNumerRoots {μ : YoungDiagram} {i : ℕ} :
    i ∈ rasalaNumerRoots μ ↔ i < μ.card + μ.rowLen 0 ∧ i ∉ rasalaDenomRoots μ := by
  rw [rasalaNumerRoots, Finset.mem_sdiff, Finset.mem_range]

/-- The empty diagram has no numerator roots. -/
@[simp, grind =]
theorem rasalaNumerRoots_bot : rasalaNumerRoots (⊥ : YoungDiagram) = ∅ := by
  simp [rasalaNumerRoots]

/-- `rasalaNumerRoots μ` has cardinality `μ.card`. -/
@[scoped simp]
theorem card_rasalaNumerRoots (μ : YoungDiagram) :
    (rasalaNumerRoots μ).card = μ.card := by
  have hcard := Finset.card_sdiff_add_card_eq_card (rasalaDenomRoots_subset_range μ)
  rw [← rasalaNumerRoots_def, card_rasalaDenomRoots, Finset.card_range] at hcard
  omega

/-- All natural numbers `0 ≤ i < μ.card - μ.colLen 0` survive cancelation and belong to
`rasalaNumerRoots μ`. -/
theorem range_sub_colLen_subset_rasalaNumerRoots (μ : YoungDiagram) :
    Finset.range (μ.card - μ.colLen 0) ⊆ rasalaNumerRoots μ := by
  intro i hi
  have hilt : i < μ.card - μ.colLen 0 := Finset.mem_range.mp hi
  rw [mem_rasalaNumerRoots]
  refine ⟨by omega, fun hmem ↦ ?_⟩
  have hge := (Finset.mem_Ico.mp (rasalaDenomRoots_subset_Ico μ hmem)).1
  omega

/-- Rasala's rational polynomial associated with a Young diagram `μ`, taking the value
`TauCeti.standardCount (μ.consRow (n - μ.card) _)` at every natural number
`n ≥ μ.card + μ.rowLen 0`. -/
noncomputable def rasalaPoly (μ : YoungDiagram) : ℚ[X] :=
  Polynomial.C ((standardCount μ : ℚ) / (μ.card.factorial : ℚ)) *
    ∏ i ∈ rasalaNumerRoots μ, (Polynomial.X - Polynomial.C (i : ℚ))

/-- Definitional unfolding of `rasalaPoly`. -/
theorem rasalaPoly_def (μ : YoungDiagram) :
    rasalaPoly μ =
      Polynomial.C ((standardCount μ : ℚ) / (μ.card.factorial : ℚ)) *
        ∏ i ∈ rasalaNumerRoots μ, (Polynomial.X - Polynomial.C (i : ℚ)) := by
  rfl

/-- Rasala's polynomial of the empty diagram `⊥` is `1`. -/
@[simp, grind =]
theorem rasalaPoly_bot : rasalaPoly (⊥ : YoungDiagram) = 1 := by
  have hcard : (⊥ : YoungDiagram).card = 0 := by rw [← vertical_zero, card_vertical]
  rw [rasalaPoly_def, rasalaNumerRoots_bot, Finset.prod_empty, mul_one,
    standardCount_eq_one_of_colLen_le_one (by simp), hcard]
  simp

private lemma degree_prod_X_sub_C_nat (s : Finset ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (i : ℚ))).degree = (s.card : WithBot ℕ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Polynomial.degree_mul, Polynomial.degree_X_sub_C, ih, Finset.card_cons,
      Nat.cast_add, Nat.cast_one, add_comm]

/-- The polynomial `rasalaPoly μ` has degree `μ.card`. -/
@[scoped simp]
theorem degree_rasalaPoly (μ : YoungDiagram) :
    (rasalaPoly μ).degree = μ.card := by
  have hc_pos : (0 : ℚ) < (standardCount μ : ℚ) / (μ.card.factorial : ℚ) :=
    div_pos (Nat.cast_pos.mpr (standardCount_pos μ))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [rasalaPoly_def, Polynomial.degree_mul, Polynomial.degree_C hc_pos.ne', zero_add,
    degree_prod_X_sub_C_nat, card_rasalaNumerRoots]

/-- The polynomial `rasalaPoly μ` has natural degree `μ.card`. -/
@[scoped simp]
theorem natDegree_rasalaPoly (μ : YoungDiagram) :
    (rasalaPoly μ).natDegree = μ.card :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_rasalaPoly μ)

/-- The polynomial `rasalaPoly μ` is nonzero for every Young diagram `μ`. -/
theorem rasalaPoly_ne_zero (μ : YoungDiagram) : rasalaPoly μ ≠ 0 := by
  intro h0
  have hdeg := degree_rasalaPoly μ
  rw [h0, Polynomial.degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

/-- The leading coefficient of `rasalaPoly μ` equals `(standardCount μ : ℚ) / (μ.card ! : ℚ)`. -/
theorem leadingCoeff_rasalaPoly (μ : YoungDiagram) :
    (rasalaPoly μ).leadingCoeff = (standardCount μ : ℚ) / (μ.card.factorial : ℚ) := by
  rw [rasalaPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (Polynomial.monic_prod_X_sub_C (fun i : ℕ ↦ (i : ℚ)) (rasalaNumerRoots μ)).leadingCoeff,
    mul_one]

/-- The leading coefficient of `rasalaPoly μ` is strictly positive. -/
theorem leadingCoeff_rasalaPoly_pos (μ : YoungDiagram) :
    0 < (rasalaPoly μ).leadingCoeff := by
  rw [leadingCoeff_rasalaPoly]
  exact div_pos (Nat.cast_pos.mpr (standardCount_pos μ))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Evaluating `rasalaPoly μ` at any natural number `n ≥ μ.card + μ.rowLen 0` yields the standard
tableau count `TauCeti.standardCount (μ.consRow (n - μ.card) _)`. -/
theorem eval_natCast_rasalaPoly (μ : YoungDiagram) {n : ℕ}
    (hn : μ.card + μ.rowLen 0 ≤ n) :
    (rasalaPoly μ).eval (n : ℚ) =
      (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) := by
  rw [rasalaPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have heval :
      (∏ i ∈ rasalaNumerRoots μ,
          (Polynomial.X - Polynomial.C (i : ℚ)).eval (n : ℚ)) =
        ∏ i ∈ rasalaNumerRoots μ, ((n : ℚ) - (i : ℚ)) :=
    Finset.prod_congr rfl fun i _ ↦ by simp
  rw [heval, cast_standardCount_consRow_eq_div μ hn]
  have hsdiff :
      (∏ i ∈ rasalaNumerRoots μ, ((n : ℚ) - (i : ℚ))) *
        (∏ i ∈ rasalaDenomRoots μ, ((n : ℚ) - (i : ℚ))) =
      ∏ i ∈ Finset.range (μ.card + μ.rowLen 0), ((n : ℚ) - (i : ℚ)) := by
    rw [rasalaNumerRoots_def]
    exact Finset.prod_sdiff (rasalaDenomRoots_subset_range μ)
  have himg :
      (∏ i ∈ rasalaDenomRoots μ, ((n : ℚ) - (i : ℚ))) =
        ∏ j ∈ Finset.range (μ.rowLen 0),
          ((n : ℚ) - ((μ.card + j - μ.colLen j : ℕ) : ℚ)) := by
    rw [rasalaDenomRoots_def, Finset.prod_image fun j₁ _ j₂ _ h ↦
      (strictMono_card_add_sub_colLen μ).injective h]
  rw [himg] at hsdiff
  have hden_ne := (prod_sub_rasalaDenom_pos μ hn).ne'
  have hfac_ne : (μ.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hden_ne, ← hsdiff]
  field_simp [hfac_ne]

/-- Rasala's polynomial `rasalaPoly μ` is divisible by
`∏ i ∈ Finset.range (μ.card - μ.colLen 0), (X - C i)`. -/
theorem prod_X_sub_C_dvd_rasalaPoly (μ : YoungDiagram) :
    (∏ i ∈ Finset.range (μ.card - μ.colLen 0), (Polynomial.X - Polynomial.C (i : ℚ))) ∣
      rasalaPoly μ := by
  rw [rasalaPoly_def]
  exact dvd_mul_of_dvd_right
    (Finset.prod_dvd_prod_of_subset _ _ _ (range_sub_colLen_subset_rasalaNumerRoots μ)) _

/-- At every natural number `m` satisfying `m + μ.colLen 0 < μ.card`, `(rasalaPoly μ).eval (m : ℚ)`
vanishes. -/
theorem eval_natCast_rasalaPoly_eq_zero_of_lt {μ : YoungDiagram} {m : ℕ}
    (hm : m + μ.colLen 0 < μ.card) :
    (rasalaPoly μ).eval (m : ℚ) = 0 := by
  have hmem : m ∈ rasalaNumerRoots μ :=
    range_sub_colLen_subset_rasalaNumerRoots μ (Finset.mem_range.mpr (by omega))
  rw [rasalaPoly_def, Polynomial.eval_mul, Polynomial.eval_prod,
    Finset.prod_eq_zero hmem (by simp), mul_zero]

private lemma eq_of_forall_ge_eval_natCast_eq {p q : ℚ[X]} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hpq
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  let f : ℕ → ℚ := fun n ↦ ((N + n : ℕ) : ℚ)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have : N + a = N + b := Nat.cast_injective hab
    omega
  let s : Finset ℚ := (Finset.range ((p - q).natDegree + 1)).image f
  have hsub : s ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.IsRoot, Polynomial.eval_sub, h (N + n) (Nat.le_add_right N n), sub_self]
  have hcard : s.card ≤ (p - q).natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q)))
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_range] at hcard
  omega

/-- Any rational polynomial agreeing with `TauCeti.standardCount (μ.consRow (n - μ.card) _)` for
all sufficiently large `n` equals `rasalaPoly μ`. -/
theorem eq_rasalaPoly_of_exists_nat_forall_ge_eval_eq {μ : YoungDiagram} {p : ℚ[X]}
    (hp : ∃ N : ℕ, ∀ (n : ℕ) (hn : μ.card + μ.rowLen 0 ≤ n), N ≤ n →
      p.eval (n : ℚ) = (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ)) :
    p = rasalaPoly μ := by
  obtain ⟨N, hN⟩ := hp
  refine eq_of_forall_ge_eval_natCast_eq (N := max N (μ.card + μ.rowLen 0)) fun n hn ↦ ?_
  have hn1 : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : μ.card + μ.rowLen 0 ≤ n := (le_max_right _ _).trans hn
  rw [hN n hn2 hn1, eval_natCast_rasalaPoly μ hn2]

/-- There exists a unique rational polynomial `p : ℚ[X]` agreeing with
`TauCeti.standardCount (μ.consRow (n - μ.card) _)` for all sufficiently large `n : ℕ`, namely
`rasalaPoly μ`. -/
theorem existsUnique_rasalaPoly (μ : YoungDiagram) :
    ∃! p : ℚ[X], ∃ N : ℕ, ∀ (n : ℕ) (hn : μ.card + μ.rowLen 0 ≤ n), N ≤ n →
      p.eval (n : ℚ) = (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) :=
  ⟨rasalaPoly μ, ⟨μ.card + μ.rowLen 0, fun _ hn _ ↦ eval_natCast_rasalaPoly μ hn⟩,
    fun _ hp ↦ eq_rasalaPoly_of_exists_nat_forall_ge_eval_eq hp⟩

/-- Rasala's polynomial `rasalaPoly μ` is an integer-valued polynomial on `ℤ`. -/
theorem rasalaPoly_mem_intValued (μ : YoungDiagram) :
    rasalaPoly μ ∈ Polynomial.intValued ℤ ℚ := by
  refine mem_intValued_int_rat_of_exists_nat_forall_ge_eval_mem
    ⟨μ.card + μ.rowLen 0, fun n hn ↦ ?_⟩
  rw [eval_natCast_rasalaPoly μ hn]
  exact ⟨(standardCount (μ.consRow (n - μ.card) (by omega)) : ℤ), Int.cast_natCast _⟩

/-- Polynomial corner-branching identity: for every Young diagram `μ`, the unit forward difference
`(rasalaPoly μ).comp (X + 1) - rasalaPoly μ` equals `∑ v ∈ μ.corners, rasalaPoly (μ.erase v)`. -/
theorem comp_X_add_one_sub_rasalaPoly (μ : YoungDiagram) :
    (rasalaPoly μ).comp (Polynomial.X + 1) - rasalaPoly μ =
      ∑ v ∈ μ.corners, rasalaPoly (μ.erase v) := by
  refine eq_of_forall_ge_eval_natCast_eq (N := μ.card + μ.rowLen 0) fun m hm ↦ ?_
  have hn : μ.card + μ.rowLen 0 + 1 ≤ m + 1 := Nat.succ_le_succ hm
  have hdecom := congrArg (Nat.cast : ℕ → ℚ)
    (standardCount_consRow_sub_card_eq_add_sum_corners μ hn)
  push_cast at hdecom
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; rfl,
    eval_natCast_rasalaPoly μ (by omega : μ.card + μ.rowLen 0 ≤ m + 1),
    eval_natCast_rasalaPoly μ hm, Polynomial.eval_finsetSum]
  have hsum :
      (∑ v ∈ μ.corners, (rasalaPoly (μ.erase v)).eval (m : ℚ)) =
        ∑ v ∈ μ.corners,
          (standardCount ((μ.erase v).consRow (m - (μ.card - 1)) (by
            have := rowLen_le_of_le (erase_le μ v) 0
            have : μ.rowLen 0 ≤ μ.card := by simpa using colLen_zero_le_card μ.transpose
            omega)) : ℚ) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvc : IsCorner μ v := mem_corners.mp hv
    have hcard_erase : (μ.erase v).card = μ.card - 1 := by have := hvc.card_erase; omega
    have hrow_erase : (μ.erase v).rowLen 0 ≤ μ.rowLen 0 := rowLen_le_of_le (erase_le μ v) 0
    rw [eval_natCast_rasalaPoly (μ.erase v) (by omega)]
    exact congrArg Nat.cast (congrArg standardCount
      (consRow_congr (μ.erase v) _ _ (by omega)))
  rw [hsum]
  linarith

end Papers.arxiv_2410_16758
