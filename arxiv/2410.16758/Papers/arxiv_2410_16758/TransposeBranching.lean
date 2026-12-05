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

public import Papers.arxiv_2410_16758.RestrictedTableaux
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Transpose Decomposition, Self-Conjugate Parity, and Corner Branching

This module formalizes the $h = 2$ transpose complement bijection, self-conjugate parity, corner
branching recursion for restricted standard Young tableaux, and the $(3, 3, 2, 2)$ and $(3, 2, 1)$
benchmark shapes from Avichai Cohen and Shaul Zemel, *Polynomial Expressions for the Dimensions of
the Representations of Symmetric Groups and Restricted Standard Young Tableaux*
(`arXiv:2410.16758`), under standard Lean axioms.

All declarations live in `namespace Papers.«arxiv-2410.16758»`:

1. **The $h = 2$ transpose decomposition and self-conjugate parity**:
   `restrictedSYTTwoComplEquivTranspose` identifies the complement of
   $\mathrm{SYT}_{2, \alpha}(\mu)$ with $\mathrm{SYT}_{2, \alpha}(\mu^t)$ via transposition,
   giving $f_{2, \alpha}^\mu + f_{2, \alpha}^{\mu^t} = f^\mu$
   (`restrictedStandardCount_two_add_transpose`, `restrictedStandardCount_two_add_conjugate`).
   For $\mu^t = \mu$, `transposeSelf` defines the fixed-point-free involution (for $|\mu| \ge 2$)
   selecting a unique representative per transposed pair
   (`xor_mem_restrictedSYT_two_transposeSelf`,
   `standardCount_eq_two_mul_restrictedStandardCount_two`, `even_standardCount_of_transpose_eq`).
2. **Corner branching**: `restrictedCornerFiberEquiv` restricts corner deletion to
   $\mathrm{SYT}_{h, \alpha}(\mu)$ for $h + \alpha < |\mu|$, proving
   $f_{h, \alpha}^\mu = \sum_{c \in \mathrm{IC}(\mu)} f_{h, \alpha}^{\mu - c}$
   (`restrictedStandardCount_eq_sum_corners`) together with boundary sharpness at
   $h + \alpha = |\mu|$ (`restrictedStandardCount_vertical_two_ne_sum_corners`).
3. **Concrete benchmark shapes $(3, 3, 2, 2)$ and $(3, 2, 1)$**:
   `threeThreeTwoTwoDiagram` verifies the positive and negative examples at $(4, 5)$ and $(4, 0)$,
   and `threeTwoOneDiagram` proves $|(3, 2, 1)| = 6$, $(3, 2, 1)^t = (3, 2, 1)$,
   $f^{(3, 2, 1)} = 16$, and $f_{2, \alpha}^{(3, 2, 1)} = 8$ for all $\alpha \le 4$.

## Main declarations

* `Papers.«arxiv-2410.16758».restrictedSYTTwoComplEquivTranspose`,
  `Papers.«arxiv-2410.16758».restrictedStandardCount_two_add_transpose`,
  `Papers.«arxiv-2410.16758».restrictedStandardCount_two_add_conjugate`,
  `Papers.«arxiv-2410.16758».transposeSelf`, `Papers.«arxiv-2410.16758».transposeSelfEquiv`,
  `Papers.«arxiv-2410.16758».xor_mem_restrictedSYT_two_transposeSelf`,
  `Papers.«arxiv-2410.16758».standardCount_eq_two_mul_restrictedStandardCount_two`,
  `Papers.«arxiv-2410.16758».even_standardCount_of_transpose_eq`,
  `Papers.«arxiv-2410.16758».even_standardCount_of_conjugate_eq`:
  $h = 2$ transpose complement bijection and self-conjugate orbit selection.
* `Papers.«arxiv-2410.16758».restrictedCornerFiberEquiv`,
  `Papers.«arxiv-2410.16758».restrictedSYT_eq_biUnion_corners`,
  `Papers.«arxiv-2410.16758».restrictedStandardCount_eq_sum_corners`:
  restricted corner fiber bijection and branching recursion.
* `Papers.«arxiv-2410.16758».threeThreeTwoTwoDiagram`,
  `Papers.«arxiv-2410.16758».sytThreeThreeTwoTwoFourFive`,
  `Papers.«arxiv-2410.16758».sytThreeThreeTwoTwoFourZero`,
  `Papers.«arxiv-2410.16758».threeTwoOneDiagram`,
  `Papers.«arxiv-2410.16758».standardCount_threeTwoOneDiagram`,
  `Papers.«arxiv-2410.16758».restrictedStandardCount_threeTwoOneDiagram_two`:
  concrete benchmark examples and non-vacuity witnesses.

## Source correspondence

Source file: `main.tex` (`\label{ResTab}`, lines 311–356 and
510–516):

* Shape $\lambda = (3, 3, 2, 2) \vdash 10$ example (lines 311–314):
  `threeThreeTwoTwoDiagram`, `sytThreeThreeTwoTwoFourFive`, `sytThreeThreeTwoTwoFourZero`,
  `rowSuperstandard_notMem_restrictedSYT_threeThreeTwoTwoDiagram_four_five`,
  `sytThreeThreeTwoTwoFourFive_mem_restrictedSYT_four_five`,
  `rowSuperstandard_notMem_restrictedSYT_threeThreeTwoTwoDiagram_four_zero`,
  `sytThreeThreeTwoTwoFourZero_mem_restrictedSYT_four_zero`.
* `\label{SYT2}` (lines 317–329): `isRowIncreasing_two_transpose_iff`,
  `restrictedSYTTwoComplEquivTranspose`, `restrictedStandardCount_two_add_transpose`,
  `restrictedStandardCount_two_add_conjugate`.
* `\label{symev}` (lines 331–339): `transposeSelf`, `transposeSelf_ne_self`,
  `xor_mem_restrictedSYT_two_transposeSelf`, `disjoint_restrictedSYT_two_image_transposeSelf`,
  `restrictedSYT_two_union_image_transposeSelf`,
  `standardCount_eq_two_mul_restrictedStandardCount_two`,
  `even_standardCount_of_transpose_eq`, `even_standardCount_of_conjugate_eq`,
  `not_even_standardCount_vertical_one`.
* `\label{forBR}` and `\label{halphabr}` (lines 343–356, 380):
  `isRowIncreasing_restrict_iff`, `isRowIncreasing_extend_iff`, `restrictedCornerFiberEquiv`,
  `restrictedSYT_eq_biUnion_corners`, `restrictedStandardCount_eq_sum_corners`,
  `restrictedStandardCount_vertical_two_ne_sum_corners`.
* Shape $\lambda = (3, 2, 1) \vdash 6$ benchmark (lines 510–516): `threeTwoOneDiagram`,
  `card_threeTwoOneDiagram`, `transpose_threeTwoOneDiagram`, `standardCount_threeTwoOneDiagram`,
  `restrictedStandardCount_threeTwoOneDiagram_two`.
-/

public section

namespace Papers.arxiv_2410_16758

open TauCeti
open scoped BigOperators Nat

/-! ### The `h = 2` Transpose Decomposition and Self-Conjugate Parity -/

/-- For `2 + α ≤ μ.card`, transposing a standard Young tableau negates the $(2, \alpha)$-condition:
`T.transpose` satisfies `IsRowIncreasing 2 α` if and only if `T` does not. -/
theorem isRowIncreasing_two_transpose_iff {μ : YoungDiagram} {α : ℕ} (hα : 2 + α ≤ μ.card)
    (T : StandardYoungTableau μ) :
    IsRowIncreasing 2 α T.transpose ↔ ¬ IsRowIncreasing 2 α T := by
  have hα' : 2 + α ≤ μ.transpose.card := by simpa only [YoungDiagram.card_transpose] using hα
  rw [isRowIncreasing_two_iff hα', isRowIncreasing_two_iff hα, rowIndex_transpose,
    rowIndex_transpose]
  simp only [Fin.cast_mk, not_lt]
  exact (rowIndex_succ_le_iff_colIndex_lt T).symm

private def swapCellsEquiv {μ : YoungDiagram} (hsymm : μ.transpose = μ) :
    ↥μ.cells ≃ ↥μ.cells where
  toFun c := ⟨c.1.swap, hsymm.le (YoungDiagram.mem_transpose.mpr c.2)⟩
  invFun c := ⟨c.1.swap, hsymm.le (YoungDiagram.mem_transpose.mpr c.2)⟩
  left_inv c := Subtype.ext c.1.swap_swap
  right_inv c := Subtype.ext c.1.swap_swap

/-- **Self-conjugate tableau transposition.** When `μ.transpose = μ`, reflecting a standard Young
tableau across the main diagonal yields a standard Young tableau of the same shape `μ`. -/
def transposeSelf {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) : StandardYoungTableau μ where
  toTableau := (swapCellsEquiv hsymm).trans T.toTableau
  row_strict' h hcell := T.col_strict h (hsymm.le (YoungDiagram.mem_transpose.mpr hcell))
  col_strict' h hcell := T.row_strict h (hsymm.le (YoungDiagram.mem_transpose.mpr hcell))

/-- Cell evaluation of `transposeSelf`. -/
@[simp, grind =]
theorem transposeSelf_apply {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    transposeSelf hsymm T c = T ⟨c.1.swap, hsymm.le (YoungDiagram.mem_transpose.mpr c.2)⟩ := (rfl)

/-- `cellOf` under `transposeSelf` swaps coordinates. -/
@[simp, grind =]
theorem cellOf_transposeSelf {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) (m : Fin μ.card) :
    cellOf (transposeSelf hsymm T) m = (cellOf T m).swap := by
  rw [cellOf_def, cellOf_def]; rfl

/-- `rowIndex` under `transposeSelf` equals `colIndex`. -/
@[simp, grind =]
theorem rowIndex_transposeSelf {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) (m : Fin μ.card) :
    rowIndex (transposeSelf hsymm T) m = colIndex T m := by
  rw [← fst_cellOf, cellOf_transposeSelf, Prod.fst_swap, snd_cellOf]

/-- `colIndex` under `transposeSelf` equals `rowIndex`. -/
@[simp, grind =]
theorem colIndex_transposeSelf {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) (m : Fin μ.card) :
    colIndex (transposeSelf hsymm T) m = rowIndex T m := by
  rw [← snd_cellOf, cellOf_transposeSelf, Prod.snd_swap, fst_cellOf]

/-- Self-conjugate transposition is an involution. -/
@[simp, grind =]
theorem transposeSelf_transposeSelf {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) : transposeSelf hsymm (transposeSelf hsymm T) = T := by
  ext c; simp

/-- `transposeSelf` is involutive. -/
theorem transposeSelf_involutive {μ : YoungDiagram} (hsymm : μ.transpose = μ) :
    Function.Involutive (transposeSelf hsymm) := transposeSelf_transposeSelf hsymm

/-- `transposeSelf` is injective. -/
theorem transposeSelf_injective {μ : YoungDiagram} (hsymm : μ.transpose = μ) :
    Function.Injective (transposeSelf hsymm) := (transposeSelf_involutive hsymm).injective

/-- Self-conjugate transposition bundled as a self-equivalence of `StandardYoungTableau μ`. -/
def transposeSelfEquiv {μ : YoungDiagram} (hsymm : μ.transpose = μ) :
    StandardYoungTableau μ ≃ StandardYoungTableau μ :=
  (transposeSelf_involutive hsymm).toPerm

/-- Forward evaluation of `transposeSelfEquiv`. -/
@[simp, grind =]
theorem transposeSelfEquiv_apply {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) : transposeSelfEquiv hsymm T = transposeSelf hsymm T := (rfl)

/-- Inverse evaluation of `transposeSelfEquiv`. -/
@[scoped simp]
theorem transposeSelfEquiv_symm_apply {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (T : StandardYoungTableau μ) :
    (transposeSelfEquiv hsymm).symm T = transposeSelf hsymm T := (rfl)

/-- **Fixed-point-free action for $|\mu| \ge 2$.** On any self-conjugate diagram with at least two
cells, no standard Young tableau equals its own transpose, since label `0` sits at `(0, 0)` and
label `1` cannot lie on the main diagonal. -/
theorem transposeSelf_ne_self {μ : YoungDiagram} (hsymm : μ.transpose = μ) (hk : 2 ≤ μ.card)
    (T : StandardYoungTableau μ) : transposeSelf hsymm T ≠ T := by
  intro heq
  have hcol_eq_row : colIndex T ⟨1, by omega⟩ = rowIndex T ⟨1, by omega⟩ := by
    simpa only [rowIndex_transposeSelf] using
      congrArg (fun U : StandardYoungTableau μ ↦ rowIndex U ⟨1, by omega⟩) heq
  have hdich := rowIndex_lt_succ_iff_colIndex_le T (m := 0) (hm₀ := by omega) (hm₁ := by omega)
  change rowIndex T ⟨0, _⟩ < rowIndex T ⟨1, _⟩ ↔ colIndex T ⟨1, _⟩ ≤ colIndex T ⟨0, _⟩ at hdich
  rw [rowIndex_zero T (by omega), colIndex_zero T (by omega), hcol_eq_row] at hdich
  rcases Nat.eq_zero_or_pos (rowIndex T ⟨1, by omega⟩) with hr | hr
  · exact absurd (hdich.mpr (by omega)) (by omega)
  · exact absurd (hdich.mp hr) (by omega)

/-- On a self-conjugate shape, `transposeSelf hsymm T` satisfies `IsRowIncreasing 2 α` if and only
if `T` does not (for `2 + α ≤ μ.card`). -/
theorem isRowIncreasing_two_transposeSelf_iff {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    {α : ℕ} (hα : 2 + α ≤ μ.card) (T : StandardYoungTableau μ) :
    IsRowIncreasing 2 α (transposeSelf hsymm T) ↔ ¬ IsRowIncreasing 2 α T := by
  rw [isRowIncreasing_two_iff hα, isRowIncreasing_two_iff hα, rowIndex_transposeSelf,
    rowIndex_transposeSelf, not_lt, rowIndex_succ_le_iff_colIndex_lt T]

/-- Membership of `T.transpose` in `restrictedSYT μ.transpose 2 α` is equivalent to non-membership
of `T` in `restrictedSYT μ 2 α` whenever `2 + α ≤ μ.card`. -/
theorem mem_restrictedSYT_two_transpose_iff {μ : YoungDiagram} {α : ℕ} (hα : 2 + α ≤ μ.card)
    (T : StandardYoungTableau μ) :
    T.transpose ∈ restrictedSYT μ.transpose 2 α ↔ T ∉ restrictedSYT μ 2 α := by
  rw [mem_restrictedSYT, mem_restrictedSYT, isRowIncreasing_two_transpose_iff hα]

/-- **Complement-transpose equivalence for $h = 2$.** When `2 + α ≤ μ.card`, tableau transposition
gives a bijection from the complement $\mathrm{SYT}(\mu) \setminus \mathrm{SYT}_{2, \alpha}(\mu)$
onto $\mathrm{SYT}_{2, \alpha}(\mu^t)$. -/
def restrictedSYTTwoComplEquivTranspose {μ : YoungDiagram} {α : ℕ} (hα : 2 + α ≤ μ.card) :
    {T : StandardYoungTableau μ // T ∉ restrictedSYT μ 2 α} ≃
      {T : StandardYoungTableau μ.transpose // T ∈ restrictedSYT μ.transpose 2 α} :=
  Equiv.subtypeEquiv (StandardYoungTableau.transposeEquiv μ) fun T ↦ by
    rw [StandardYoungTableau.transposeEquiv_apply, mem_restrictedSYT_two_transpose_iff hα]

/-- Forward underlying tableau of `restrictedSYTTwoComplEquivTranspose`. -/
@[scoped simp]
theorem restrictedSYTTwoComplEquivTranspose_apply_coe {μ : YoungDiagram} {α : ℕ}
    (hα : 2 + α ≤ μ.card) (T : {T : StandardYoungTableau μ // T ∉ restrictedSYT μ 2 α}) :
    (restrictedSYTTwoComplEquivTranspose hα T : StandardYoungTableau μ.transpose) =
      T.1.transpose := by simp [restrictedSYTTwoComplEquivTranspose]

/-- Inverse underlying tableau of `restrictedSYTTwoComplEquivTranspose`. -/
@[scoped simp]
theorem restrictedSYTTwoComplEquivTranspose_symm_apply_coe {μ : YoungDiagram} {α : ℕ}
    (hα : 2 + α ≤ μ.card)
    (U : {T : StandardYoungTableau μ.transpose // T ∈ restrictedSYT μ.transpose 2 α}) :
    ((restrictedSYTTwoComplEquivTranspose hα).symm U : StandardYoungTableau μ) =
      (StandardYoungTableau.transposeEquiv μ).symm U.1 := (rfl)

/-- **Transpose sum identity for $h = 2$.** For every Young diagram `μ` and every `α` with
`2 + α ≤ μ.card`, $f_{2, \alpha}^\mu + f_{2, \alpha}^{\mu^t} = f^\mu$. -/
theorem restrictedStandardCount_two_add_transpose {μ : YoungDiagram} {α : ℕ}
    (hα : 2 + α ≤ μ.card) :
    restrictedStandardCount μ 2 α + restrictedStandardCount μ.transpose 2 α = standardCount μ := by
  classical
  have hcompl : ((restrictedSYT μ 2 α)ᶜ).card = restrictedStandardCount μ.transpose 2 α := by
    rw [restrictedStandardCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight fun T ↦ Finset.mem_compl).trans
      (restrictedSYTTwoComplEquivTranspose hα))
  rw [restrictedStandardCount_def, ← hcompl, Finset.card_add_card_compl, standardCount_def]

/-- Partition-indexed form of the $h = 2$ transpose sum identity: for every partition `ν ⊢ k` and
every `α` with `2 + α ≤ k`, $f_{2, \alpha}^\nu + f_{2, \alpha}^{\nu^t} = f^\nu$. -/
theorem restrictedStandardCount_two_add_conjugate {k : ℕ} (ν : k.Partition) {α : ℕ}
    (hα : 2 + α ≤ k) :
    restrictedStandardCount (YoungDiagram.ofPartition ν) 2 α +
      restrictedStandardCount (YoungDiagram.ofPartition ν.conjugate) 2 α =
      standardCount (YoungDiagram.ofPartition ν) := by
  rw [YoungDiagram.ofPartition_conjugate]
  exact restrictedStandardCount_two_add_transpose (by simpa using hα)

/-- On a self-conjugate shape `μ.transpose = μ` with `2 + α ≤ μ.card`, `transposeSelf hsymm T` lies
in `restrictedSYT μ 2 α` if and only if `T` does not. -/
theorem mem_restrictedSYT_two_transposeSelf_iff {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    {α : ℕ} (hα : 2 + α ≤ μ.card) (T : StandardYoungTableau μ) :
    transposeSelf hsymm T ∈ restrictedSYT μ 2 α ↔ T ∉ restrictedSYT μ 2 α := by
  rw [mem_restrictedSYT, mem_restrictedSYT, isRowIncreasing_two_transposeSelf_iff hsymm hα]

/-- **Orbit representative selection on self-conjugate shapes.** When `μ.transpose = μ` and
`2 + α ≤ μ.card`, every transposed pair `{T, transposeSelf hsymm T}` has a unique member lying in
`restrictedSYT μ 2 α`. -/
theorem xor_mem_restrictedSYT_two_transposeSelf {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    {α : ℕ} (hα : 2 + α ≤ μ.card) (T : StandardYoungTableau μ) :
    Xor (T ∈ restrictedSYT μ 2 α) (transposeSelf hsymm T ∈ restrictedSYT μ 2 α) := by
  rw [mem_restrictedSYT_two_transposeSelf_iff hsymm hα]
  by_cases h : T ∈ restrictedSYT μ 2 α <;> simp [Xor, h]

/-- On a self-conjugate diagram `μ.transpose = μ` with `2 + α ≤ μ.card`, `restrictedSYT μ 2 α` is
disjoint from its image under `transposeSelf hsymm`. -/
theorem disjoint_restrictedSYT_two_image_transposeSelf {μ : YoungDiagram}
    (hsymm : μ.transpose = μ) {α : ℕ} (hα : 2 + α ≤ μ.card) :
    Disjoint (restrictedSYT μ 2 α)
      ((restrictedSYT μ 2 α).image (transposeSelf hsymm)) := by
  classical
  refine Finset.disjoint_left.mpr fun T hT himg ↦ ?_
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp himg
  exact ((mem_restrictedSYT_two_transposeSelf_iff hsymm hα U).mp hT) hU

/-- **Disjoint-union decomposition of $\mathrm{SYT}(\mu)$ on self-conjugate shapes.** When
`μ.transpose = μ` and `2 + α ≤ μ.card`, the full set of standard Young tableaux of shape `μ` is
the union of `restrictedSYT μ 2 α` and its disjoint image under `transposeSelf hsymm`. -/
theorem restrictedSYT_two_union_image_transposeSelf {μ : YoungDiagram}
    (hsymm : μ.transpose = μ) {α : ℕ} (hα : 2 + α ≤ μ.card) :
    restrictedSYT μ 2 α ∪ (restrictedSYT μ 2 α).image (transposeSelf hsymm) = Finset.univ := by
  classical
  refine Finset.eq_univ_iff_forall.mpr fun T ↦ Finset.mem_union.mpr ?_
  by_cases hT : T ∈ restrictedSYT μ 2 α
  · exact Or.inl hT
  · refine Or.inr (Finset.mem_image.mpr ⟨transposeSelf hsymm T, ?_, ?_⟩)
    · exact (mem_restrictedSYT_two_transposeSelf_iff hsymm hα T).mpr hT
    · exact transposeSelf_transposeSelf hsymm T

/-- Disjoint-union (`Finset.disjUnion`) form of the decomposition of `Finset.univ` on a
self-conjugate shape `μ.transpose = μ` with `2 + α ≤ μ.card`. -/
theorem univ_eq_restrictedSYT_two_disjUnion_image_transposeSelf {μ : YoungDiagram}
    (hsymm : μ.transpose = μ) {α : ℕ} (hα : 2 + α ≤ μ.card) :
    (restrictedSYT μ 2 α).disjUnion
      ((restrictedSYT μ 2 α).image (transposeSelf hsymm))
      (disjoint_restrictedSYT_two_image_transposeSelf hsymm hα) = Finset.univ := by
  classical
  rw [Finset.disjUnion_eq_union]
  exact restrictedSYT_two_union_image_transposeSelf hsymm hα

/-- **Halving formula on self-conjugate shapes.** When `μ.transpose = μ` and `2 + α ≤ μ.card`,
$f^\mu = 2 f_{2, \alpha}^\mu$. -/
theorem standardCount_eq_two_mul_restrictedStandardCount_two {μ : YoungDiagram}
    (hsymm : μ.transpose = μ) {α : ℕ} (hα : 2 + α ≤ μ.card) :
    standardCount μ = 2 * restrictedStandardCount μ 2 α := by
  have hsum := restrictedStandardCount_two_add_transpose hα
  rw [hsymm, ← two_mul] at hsum; exact hsum.symm

/-- **Evenness of $f^\mu$ for self-conjugate shapes with $|\mu| \ge 2$.** Every self-conjugate
Young diagram with at least two cells has an even number of standard Young tableaux. -/
theorem even_standardCount_of_transpose_eq {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (hk : 2 ≤ μ.card) : Even (standardCount μ) := by
  rw [standardCount_eq_two_mul_restrictedStandardCount_two hsymm (α := 0) (by omega)]
  exact even_two_mul _

/-- Partition-indexed form: every self-conjugate partition `ν ⊢ k` with `2 ≤ k` has an even number
of standard Young tableaux. -/
theorem even_standardCount_of_conjugate_eq {k : ℕ} {ν : k.Partition} (hsymm : ν.conjugate = ν)
    (hk : 2 ≤ k) : Even (standardCount (YoungDiagram.ofPartition ν)) := by
  refine even_standardCount_of_transpose_eq ?_ (by simpa using hk)
  rw [← YoungDiagram.ofPartition_conjugate, hsymm]

/-! ### Corner Fiber Bijection and Branching Rule for `restrictedStandardCount` -/

/-- Deleting the corner carrying the largest label `μ.card - 1` preserves `IsRowIncreasing h α`
whenever `h + α < μ.card` (so the largest label does not participate in the condition). -/
@[simp, grind =]
theorem isRowIncreasing_restrict_iff {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ)
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) {h α : ℕ} (hα : h + α < μ.card) :
    IsRowIncreasing h α (StandardYoungTableau.restrict hc T hT) ↔ IsRowIncreasing h α T := by
  have herase : h + α ≤ (YoungDiagram.erase μ c).card := by have := hc.card_erase; omega
  rw [isRowIncreasing_iff_of_le herase, isRowIncreasing_iff_of_le hα.le]
  refine forall₂_congr fun i hi ↦ ?_
  rw [rowIndex_restrict, rowIndex_restrict]

/-- Extending a tableau of shape `μ.erase c` by placing the largest label at the corner `c`
preserves `IsRowIncreasing h α` whenever `h + α ≤ (μ.erase c).card`. -/
@[simp, grind =]
theorem isRowIncreasing_extend_iff {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    {h α : ℕ} (hα : h + α ≤ (YoungDiagram.erase μ c).card) :
    IsRowIncreasing h α (StandardYoungTableau.extend hc T) ↔ IsRowIncreasing h α T := by
  have hlt : h + α < μ.card := by have := hc.card_erase; omega
  rw [← isRowIncreasing_restrict_iff hc (StandardYoungTableau.extend hc T)
    (StandardYoungTableau.extend_apply_self hc T) hlt, StandardYoungTableau.restrict_extend]

/-- **Restricted corner fiber bijection.** When `c` is a corner of `μ` and `h + α < μ.card`,
deleting `c` and its largest label `μ.card - 1` restricts to a bijection between the tableaux in
`restrictedSYT μ h α` whose largest label sits at `c` and `restrictedSYT (μ.erase c) h α`. -/
noncomputable def restrictedCornerFiberEquiv {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) {h α : ℕ} (hα : h + α < μ.card) :
    {T : StandardYoungTableau μ //
      T ∈ restrictedSYT μ h α ∧ (T ⟨c, hc.mem⟩).val + 1 = μ.card} ≃
      {T : StandardYoungTableau (YoungDiagram.erase μ c) //
        T ∈ restrictedSYT (YoungDiagram.erase μ c) h α} where
  toFun T := ⟨StandardYoungTableau.restrict hc T.1 T.2.2,
    mem_restrictedSYT.mpr
      ((isRowIncreasing_restrict_iff hc T.1 T.2.2 hα).mpr (mem_restrictedSYT.mp T.2.1))⟩
  invFun U :=
    have herase : h + α ≤ (YoungDiagram.erase μ c).card := by have := hc.card_erase; omega
    ⟨StandardYoungTableau.extend hc U.1,
      ⟨mem_restrictedSYT.mpr
        ((isRowIncreasing_extend_iff hc U.1 herase).mpr (mem_restrictedSYT.mp U.2)),
       StandardYoungTableau.extend_apply_self hc U.1⟩⟩
  left_inv T := Subtype.ext (StandardYoungTableau.extend_restrict hc T.1 T.2.2)
  right_inv U := Subtype.ext (StandardYoungTableau.restrict_extend hc U.1)

/-- Forward underlying tableau of `restrictedCornerFiberEquiv`. -/
@[scoped simp]
theorem restrictedCornerFiberEquiv_apply_coe {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) {h α : ℕ} (hα : h + α < μ.card)
    (T : {T : StandardYoungTableau μ //
      T ∈ restrictedSYT μ h α ∧ (T ⟨c, hc.mem⟩).val + 1 = μ.card}) :
    (restrictedCornerFiberEquiv hc hα T : StandardYoungTableau (YoungDiagram.erase μ c)) =
      StandardYoungTableau.restrict hc T.1 T.2.2 := (rfl)

/-- Inverse underlying tableau of `restrictedCornerFiberEquiv`. -/
@[scoped simp]
theorem restrictedCornerFiberEquiv_symm_apply_coe {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) {h α : ℕ} (hα : h + α < μ.card)
    (U : {T : StandardYoungTableau (YoungDiagram.erase μ c) //
      T ∈ restrictedSYT (YoungDiagram.erase μ c) h α}) :
    ((restrictedCornerFiberEquiv hc hα).symm U : StandardYoungTableau μ) =
      StandardYoungTableau.extend hc U.1 := (rfl)

/-- **Corner fiber decomposition of $\mathrm{SYT}_{h, \alpha}(\mu)$.** For any nonempty shape `μ`,
`restrictedSYT μ h α` decomposes along `maxCell` as the union over inner corners `c ∈ μ.corners` of
the fibers $\mathrm{SYT}_{h, \alpha}^c(\mu) = \{T \in \mathrm{SYT}_{h, \alpha}(\mu) \mid
v_T(|\mu|) = c\}$. -/
theorem restrictedSYT_eq_biUnion_corners {μ : YoungDiagram} (hμ : 0 < μ.card) (h α : ℕ) :
    restrictedSYT μ h α =
      μ.corners.biUnion fun c ↦
        (restrictedSYT μ h α).filter fun T ↦ T.maxCell hμ = c := by
  classical
  ext T
  simp only [Finset.mem_biUnion, Finset.mem_filter, YoungDiagram.mem_corners]
  exact ⟨fun hT ↦ ⟨T.maxCell hμ, T.isCorner_maxCell hμ, hT, rfl⟩, fun ⟨_, _, hT, _⟩ ↦ hT⟩

private noncomputable def maxCornerRestricted {μ : YoungDiagram} (hμ : 0 < μ.card) {h α : ℕ}
    (T : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α}) :
    {c : ℕ × ℕ // c ∈ YoungDiagram.corners μ} :=
  ⟨T.1.maxCell hμ, YoungDiagram.mem_corners.mpr (T.1.isCorner_maxCell hμ)⟩

/-- **Branching rule for restricted standard Young tableaux.** Whenever `h + α < μ.card`,
$$f_{h, \alpha}^\mu = \sum_{c \in \mathrm{IC}(\mu)} f_{h, \alpha}^{\mu - c}.$$
Note that no upper bound `h ≤ μ.colLen 0` is required: when `μ.colLen 0 < h`, both sides vanish
automatically since `(μ.erase c).colLen 0 ≤ μ.colLen 0 < h`. -/
theorem restrictedStandardCount_eq_sum_corners {μ : YoungDiagram} {h α : ℕ}
    (hα : h + α < μ.card) :
    restrictedStandardCount μ h α =
      ∑ c ∈ YoungDiagram.corners μ, restrictedStandardCount (YoungDiagram.erase μ c) h α := by
  classical
  have hμ : 0 < μ.card := Nat.zero_lt_of_lt hα
  have key : ∀ c : {c : ℕ × ℕ // c ∈ YoungDiagram.corners μ},
      Fintype.card {T : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α} //
        maxCornerRestricted hμ T = c} =
        restrictedStandardCount (YoungDiagram.erase μ c.1) h α := by
    intro c
    have hc : YoungDiagram.IsCorner μ c.1 := YoungDiagram.mem_corners.mp c.2
    have e : {T : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α} //
        maxCornerRestricted hμ T = c} ≃
        {U : StandardYoungTableau (YoungDiagram.erase μ c.1) //
          U ∈ restrictedSYT (YoungDiagram.erase μ c.1) h α} :=
      ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun T : StandardYoungTableau μ ↦ T ∈ restrictedSYT μ h α)
          (fun T : StandardYoungTableau μ ↦
            (⟨T.maxCell hμ, YoungDiagram.mem_corners.mpr (T.isCorner_maxCell hμ)⟩ :
              {d : ℕ × ℕ // d ∈ YoungDiagram.corners μ}) = c)).trans
        (Equiv.subtypeEquivRight fun T ↦ and_congr_right fun _ ↦ by
          rw [Subtype.ext_iff]; exact T.maxCell_eq_iff hμ hc.mem)).trans
        (restrictedCornerFiberEquiv hc hα)
    rw [restrictedStandardCount_def, ← Fintype.card_coe, Fintype.card_congr e]
  rw [restrictedStandardCount_def, ← Fintype.card_coe,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv (maxCornerRestricted hμ (h := h) (α := α))),
    Fintype.card_sigma, ← Finset.sum_coe_sort (YoungDiagram.corners μ)]
  exact Finset.sum_congr rfl fun c _ ↦ key c

/-! ### Concrete Paper Examples: `(3, 3, 2, 2) ⊢ 10` and `(3, 2, 1) ⊢ 6` -/

section ConcreteExamples

/-- The benchmark Young diagram $\lambda = (3, 3, 2, 2) \vdash 10$. -/
def threeThreeTwoTwoDiagram : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 3, 2, 2] (by decide)

/-- Definitional formula for `threeThreeTwoTwoDiagram`. -/
theorem threeThreeTwoTwoDiagram_def :
    threeThreeTwoTwoDiagram = YoungDiagram.ofRowLens [3, 3, 2, 2] (by decide) := (rfl)

/-- The shape $(3, 3, 2, 2)$ has `10` cells. -/
@[scoped simp]
theorem card_threeThreeTwoTwoDiagram : threeThreeTwoTwoDiagram.card = 10 := by decide

private theorem threeThreeTwoTwo_bounds {i j : ℕ} (hcell : (i, j) ∈ threeThreeTwoTwoDiagram) :
    i < 4 ∧ j < 3 := by
  obtain ⟨hi, hj⟩ := YoungDiagram.mem_ofRowLens.mp hcell
  exact ⟨hi, hj.trans_le ((by decide : ∀ a : Fin 4, ([3, 3, 2, 2] : List ℕ)[a.1] ≤ 3) ⟨i, hi⟩)⟩

private def mkThreeThreeTwoTwoSYT (val : ℕ × ℕ → Fin 10) (cell : Fin 10 → ℕ × ℕ)
    (hmem : ∀ m : Fin 10, cell m ∈ threeThreeTwoTwoDiagram.cells)
    (hleft : ∀ a : Fin 4, ∀ b : Fin 3, (a.1, b.1) ∈ threeThreeTwoTwoDiagram →
      cell (val (a.1, b.1)) = (a.1, b.1))
    (hright : ∀ m : Fin 10, val (cell m) = m)
    (hrow : ∀ a : Fin 4, ∀ b₁ b₂ : Fin 3, b₁.1 < b₂.1 →
      (a.1, b₂.1) ∈ threeThreeTwoTwoDiagram → val (a.1, b₁.1) < val (a.1, b₂.1))
    (hcol : ∀ a₁ a₂ : Fin 4, ∀ b : Fin 3, a₁.1 < a₂.1 →
      (a₂.1, b.1) ∈ threeThreeTwoTwoDiagram → val (a₁.1, b.1) < val (a₂.1, b.1)) :
    StandardYoungTableau threeThreeTwoTwoDiagram where
  toTableau :=
    { toFun := fun c ↦ Fin.cast card_threeThreeTwoTwoDiagram.symm (val c.1)
      invFun := fun k ↦ ⟨cell (Fin.cast card_threeThreeTwoTwoDiagram k),
        hmem (Fin.cast card_threeThreeTwoTwoDiagram k)⟩
      left_inv := fun ⟨⟨i, j⟩, hc⟩ ↦ Subtype.ext <| by
        change cell (Fin.cast card_threeThreeTwoTwoDiagram
          (Fin.cast card_threeThreeTwoTwoDiagram.symm (val (i, j)))) = (i, j)
        rw [Fin.cast_cast, Fin.cast_eq_self]
        have hmem' : (i, j) ∈ threeThreeTwoTwoDiagram := (YoungDiagram.mem_cells (i, j)).mp hc
        obtain ⟨hi, hj⟩ := threeThreeTwoTwo_bounds hmem'
        exact hleft ⟨i, hi⟩ ⟨j, hj⟩ hmem'
      right_inv := fun k ↦ Fin.ext <| by
        change (val (cell (Fin.cast card_threeThreeTwoTwoDiagram k))).val = k.val
        rw [hright]; rfl }
  row_strict' := fun {i j₁ j₂} hj hcell ↦ by
    obtain ⟨hi, hj₂⟩ := threeThreeTwoTwo_bounds hcell
    exact hrow ⟨i, hi⟩ ⟨j₁, hj.trans hj₂⟩ ⟨j₂, hj₂⟩ hj hcell
  col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
    obtain ⟨hi₂, hj⟩ := threeThreeTwoTwo_bounds hcell
    exact hcol ⟨i₁, hi.trans hi₂⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ hi hcell

private def threeThreeTwoTwoFourFiveVal : ℕ × ℕ → Fin 10
  | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 5
  | (1, 0) => 2 | (1, 1) => 4 | (1, 2) => 6
  | (2, 0) => 3 | (2, 1) => 7
  | (3, 0) => 8 | (3, 1) => 9
  | _ => 0

private def threeThreeTwoTwoFourFiveCell : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (0, 1), (1, 0), (2, 0), (1, 1), (0, 2), (1, 2), (2, 1), (3, 0), (3, 1)]

/-- Explicit standard Young tableau of shape $(3, 3, 2, 2)$ with 1-indexed rows $(1, 2, 6)$,
$(3, 5, 7)$, $(4, 8)$, and $(9, 10)$, witnessing membership in $\mathrm{SYT}_{4, 5}(3, 3, 2, 2)$. -/
def sytThreeThreeTwoTwoFourFive : StandardYoungTableau threeThreeTwoTwoDiagram :=
  mkThreeThreeTwoTwoSYT threeThreeTwoTwoFourFiveVal threeThreeTwoTwoFourFiveCell
    (by decide) (by decide) (by decide) (by decide) (by decide)

private def threeThreeTwoTwoFourZeroVal : ℕ × ℕ → Fin 10
  | (0, 0) => 0 | (0, 1) => 4 | (0, 2) => 5
  | (1, 0) => 1 | (1, 1) => 6 | (1, 2) => 7
  | (2, 0) => 2 | (2, 1) => 8
  | (3, 0) => 3 | (3, 1) => 9
  | _ => 0

private def threeThreeTwoTwoFourZeroCell : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1)]

/-- Explicit standard Young tableau of shape $(3, 3, 2, 2)$ with 1-indexed rows $(1, 5, 6)$,
$(2, 7, 8)$, $(3, 9)$, and $(4, 10)$, witnessing membership in $\mathrm{SYT}_{4, 0}(3, 3, 2, 2)$. -/
def sytThreeThreeTwoTwoFourZero : StandardYoungTableau threeThreeTwoTwoDiagram :=
  mkThreeThreeTwoTwoSYT threeThreeTwoTwoFourZeroVal threeThreeTwoTwoFourZeroCell
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Negative benchmark at $(h, \alpha) = (4, 5)$: the reading-order tableau with 1-indexed rows
$(1, 2, 3)$, $(4, 5, 6)$, $(7, 8)$, $(9, 10)$ does not belong to
$\mathrm{SYT}_{4, 5}(3, 3, 2, 2)$, since 1-indexed entries $7$ and $8$ (0-indexed `6` and `7`)
share row `2`. -/
theorem rowSuperstandard_notMem_restrictedSYT_threeThreeTwoTwoDiagram_four_five :
    StandardYoungTableau.rowSuperstandard threeThreeTwoTwoDiagram ∉
      restrictedSYT threeThreeTwoTwoDiagram 4 5 := by
  rw [mem_restrictedSYT, isRowIncreasing_iff]; rintro ⟨_, hstep⟩
  let T := StandardYoungTableau.rowSuperstandard threeThreeTwoTwoDiagram
  have hrow0 : threeThreeTwoTwoDiagram.rowLen 0 = 3 :=
    YoungDiagram.rowLen_ofRowLens (w := [3, 3, 2, 2]) (hw := by decide) ⟨0, by decide⟩
  have hrow1 : threeThreeTwoTwoDiagram.rowLen 1 = 3 :=
    YoungDiagram.rowLen_ofRowLens (w := [3, 3, 2, 2]) (hw := by decide) ⟨1, by decide⟩
  have hc6 : T ⟨(2, 0), by decide⟩ = ⟨6, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ := by
    ext; simp [T, YoungDiagram.readingIndex_def, Finset.sum_range_succ, hrow0, hrow1]
  have hc7 : T ⟨(2, 1), by decide⟩ = ⟨7, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ := by
    ext; simp [T, YoungDiagram.readingIndex_def, Finset.sum_range_succ, hrow0, hrow1]
  have hlt := hstep 1 (by omega)
  have hr6 : rowIndex T ⟨5 + 1, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 2 := by
    simpa only [hc6] using rowIndex_apply T ⟨(2, 0), by decide⟩
  have hr7 : rowIndex T ⟨5 + 1 + 1, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 2 := by
    simpa only [hc7] using rowIndex_apply T ⟨(2, 1), by decide⟩
  change rowIndex T ⟨5 + 1, _⟩ < rowIndex T ⟨5 + 1 + 1, _⟩ at hlt
  rw [hr6, hr7] at hlt; exact lt_irrefl 2 hlt

/-- Positive benchmark at $(h, \alpha) = (4, 5)$: `sytThreeThreeTwoTwoFourFive` belongs to
$\mathrm{SYT}_{4, 5}(3, 3, 2, 2)$. -/
theorem sytThreeThreeTwoTwoFourFive_mem_restrictedSYT_four_five :
    sytThreeThreeTwoTwoFourFive ∈ restrictedSYT threeThreeTwoTwoDiagram 4 5 := by
  rw [mem_restrictedSYT, isRowIncreasing_iff]
  refine ⟨by rw [card_threeThreeTwoTwoDiagram]; omega, fun i hi ↦ ?_⟩
  have h5 : rowIndex sytThreeThreeTwoTwoFourFive
      ⟨5, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 0 :=
    rowIndex_apply sytThreeThreeTwoTwoFourFive ⟨(0, 2), by decide⟩
  have h6 : rowIndex sytThreeThreeTwoTwoFourFive
      ⟨6, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 1 :=
    rowIndex_apply sytThreeThreeTwoTwoFourFive ⟨(1, 2), by decide⟩
  have h7 : rowIndex sytThreeThreeTwoTwoFourFive
      ⟨7, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 2 :=
    rowIndex_apply sytThreeThreeTwoTwoFourFive ⟨(2, 1), by decide⟩
  have h8 : rowIndex sytThreeThreeTwoTwoFourFive
      ⟨8, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 3 :=
    rowIndex_apply sytThreeThreeTwoTwoFourFive ⟨(3, 0), by decide⟩
  rcases i with _ | _ | _ | i
  · simpa only [h5, h6] using Nat.zero_lt_one
  · simpa only [h6, h7] using Nat.lt_succ_self 1
  · simpa only [h7, h8] using Nat.lt_succ_self 2
  · omega

/-- Negative benchmark at $(h, \alpha) = (4, 0)$: the reading-order tableau with 1-indexed rows
$(1, 2, 3)$, $(4, 5, 6)$, $(7, 8)$, $(9, 10)$ does not belong to
$\mathrm{SYT}_{4, 0}(3, 3, 2, 2)$, since 1-indexed entries $1$ and $2$ (0-indexed `0` and `1`)
share row `0`. -/
theorem rowSuperstandard_notMem_restrictedSYT_threeThreeTwoTwoDiagram_four_zero :
    StandardYoungTableau.rowSuperstandard threeThreeTwoTwoDiagram ∉
      restrictedSYT threeThreeTwoTwoDiagram 4 0 := by
  rw [mem_restrictedSYT, isRowIncreasing_iff]; rintro ⟨_, hstep⟩
  let T := StandardYoungTableau.rowSuperstandard threeThreeTwoTwoDiagram
  have hc0 : T ⟨(0, 0), by decide⟩ = ⟨0, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ := by
    ext; simp [T]
  have hc1 : T ⟨(0, 1), by decide⟩ = ⟨1, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ := by
    ext; simp [T]
  have hlt := hstep 0 (by omega)
  have hr0 : rowIndex T ⟨0 + 0, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 0 := by
    simpa only [hc0] using rowIndex_apply T ⟨(0, 0), by decide⟩
  have hr1 : rowIndex T ⟨0 + 0 + 1, by rw [card_threeThreeTwoTwoDiagram]; omega⟩ = 0 := by
    simpa only [hc1] using rowIndex_apply T ⟨(0, 1), by decide⟩
  change rowIndex T ⟨0 + 0, _⟩ < rowIndex T ⟨0 + 0 + 1, _⟩ at hlt
  rw [hr0, hr1] at hlt; exact lt_irrefl 0 hlt

/-- Positive benchmark at $(h, \alpha) = (4, 0)$: `sytThreeThreeTwoTwoFourZero` belongs to
$\mathrm{SYT}_{4, 0}(3, 3, 2, 2)$. -/
theorem sytThreeThreeTwoTwoFourZero_mem_restrictedSYT_four_zero :
    sytThreeThreeTwoTwoFourZero ∈ restrictedSYT threeThreeTwoTwoDiagram 4 0 := by
  have hcol : 4 ≤ threeThreeTwoTwoDiagram.colLen 0 := by
    have hmem : (3, 0) ∈ threeThreeTwoTwoDiagram := by decide
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
  rw [mem_restrictedSYT_zero_iff_apply_first_col hcol]
  intro i hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

/-- The self-conjugate staircase Young diagram $\lambda = (3, 2, 1) \vdash 6$. -/
def threeTwoOneDiagram : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 2, 1] (by decide)

/-- Definitional formula for `threeTwoOneDiagram`. -/
theorem threeTwoOneDiagram_def :
    threeTwoOneDiagram = YoungDiagram.ofRowLens [3, 2, 1] (by decide) := (rfl)

/-- The staircase diagram $(3, 2, 1)$ has `6` cells. -/
@[scoped simp]
theorem card_threeTwoOneDiagram : threeTwoOneDiagram.card = 6 := by decide

/-- The staircase diagram $(3, 2, 1)$ is self-conjugate: $(3, 2, 1)^t = (3, 2, 1)$. -/
@[scoped simp]
theorem transpose_threeTwoOneDiagram : threeTwoOneDiagram.transpose = threeTwoOneDiagram := by
  apply YoungDiagram.ext; decide

private theorem rowLen_threeTwoOneDiagram_zero : threeTwoOneDiagram.rowLen 0 = 3 :=
  YoungDiagram.rowLen_ofRowLens (w := [3, 2, 1]) (hw := by decide) ⟨0, by decide⟩

private theorem rowLen_threeTwoOneDiagram_one : threeTwoOneDiagram.rowLen 1 = 2 :=
  YoungDiagram.rowLen_ofRowLens (w := [3, 2, 1]) (hw := by decide) ⟨1, by decide⟩

private theorem rowLen_threeTwoOneDiagram_two : threeTwoOneDiagram.rowLen 2 = 1 :=
  YoungDiagram.rowLen_ofRowLens (w := [3, 2, 1]) (hw := by decide) ⟨2, by decide⟩

private theorem colLen_eq_rowLen_threeTwoOneDiagram (j : ℕ) :
    threeTwoOneDiagram.colLen j = threeTwoOneDiagram.rowLen j := by
  rw [← YoungDiagram.rowLen_transpose, transpose_threeTwoOneDiagram]

private theorem prod_hookLength_threeTwoOneDiagram :
    ∏ c ∈ threeTwoOneDiagram.cells, threeTwoOneDiagram.hookLength c = 45 := by
  have hcells : threeTwoOneDiagram.cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by decide
  rw [hcells]
  simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    colLen_eq_rowLen_threeTwoOneDiagram, rowLen_threeTwoOneDiagram_zero,
    rowLen_threeTwoOneDiagram_one, rowLen_threeTwoOneDiagram_two]

/-- **Hook-length evaluation of $f^{(3, 2, 1)} = 16$.** By the multiplicative hook-length formula
$f^\lambda \cdot \prod_{c \in \lambda} h_c = 6! = 720$ and $\prod_{c \in (3, 2, 1)} h_c = 45$,
the staircase shape $(3, 2, 1)$ has exactly `16` standard Young tableaux. -/
@[scoped simp]
theorem standardCount_threeTwoOneDiagram : standardCount threeTwoOneDiagram = 16 := by
  have hmul := standardCount_mul_prod_hookLength threeTwoOneDiagram
  rw [prod_hookLength_threeTwoOneDiagram, card_threeTwoOneDiagram] at hmul
  have hfact : (6 : ℕ)! = 720 := by decide
  omega

/-- **Uniform count $f_{2, \alpha}^{(3, 2, 1)} = 8$ for all $\alpha \le 4$.** Combining
$f^{(3, 2, 1)} = 16$ and $(3, 2, 1)^t = (3, 2, 1)$ with the self-conjugate halving formula
$f^\mu = 2 f_{2, \alpha}^\mu$ yields `restrictedStandardCount threeTwoOneDiagram 2 α = 8` for
every `0 ≤ α ≤ 4`. -/
theorem restrictedStandardCount_threeTwoOneDiagram_two {α : ℕ} (hα : α ≤ 4) :
    restrictedStandardCount threeTwoOneDiagram 2 α = 8 := by
  have htwo := standardCount_eq_two_mul_restrictedStandardCount_two
    transpose_threeTwoOneDiagram (α := α) (by rw [card_threeTwoOneDiagram]; omega)
  rw [standardCount_threeTwoOneDiagram] at htwo; omega

/-- Sharpness of `2 ≤ μ.card` in `even_standardCount_of_transpose_eq`: the self-conjugate unit
diagram `vertical 1` of size `1` has odd standard count `1`. -/
theorem not_even_standardCount_vertical_one :
    (YoungDiagram.vertical 1).transpose = YoungDiagram.vertical 1 ∧
      ¬ Even (standardCount (YoungDiagram.vertical 1)) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
      YoungDiagram.mem_vertical]
    omega
  · have h1 : standardCount (YoungDiagram.vertical 1) = 1 := by
      have hr := restrictedStandardCount_vertical (k := 1) (h := 0) (α := 0) (by omega)
      rwa [restrictedStandardCount_zero (by simp)] at hr
    rw [h1]; decide

/-- Sharpness of `h + α < μ.card` in `restrictedStandardCount_eq_sum_corners`: at the boundary
`h + α = μ.card` on `vertical 2` (`h = 2`, `α = 0`), `restrictedStandardCount (vertical 2) 2 0 = 1`
whereas every corner-erased diagram has size `1 < 2` and hence count `0`. -/
theorem restrictedStandardCount_vertical_two_ne_sum_corners :
    restrictedStandardCount (YoungDiagram.vertical 2) 2 0 ≠
      ∑ c ∈ (YoungDiagram.vertical 2).corners,
        restrictedStandardCount ((YoungDiagram.vertical 2).erase c) 2 0 := by
  rw [restrictedStandardCount_vertical (by omega), Finset.sum_eq_zero]
  · exact Nat.one_ne_zero
  · intro c hc
    have hcard := (YoungDiagram.mem_corners.mp hc).card_erase
    rw [YoungDiagram.card_vertical] at hcard
    exact restrictedStandardCount_eq_zero_of_card_lt (by omega)

end ConcreteExamples

end Papers.arxiv_2410_16758
