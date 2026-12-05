module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Kravchuk, "One more proof about the
   spectrum of Transposition graph", arXiv:2407.14948 (v1), https://arxiv.org/abs/2407.14948v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.LatticeChain
public import PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition
public import TauCeti.Algebra.MonoidAlgebra.Basis
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Int.MulPred
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Preliminaries on Partitions, Young Tableaux, Cell Contents, and the Regular Representation

This module formalizes the representation-theoretic and combinatorial preliminaries of
Artem Kravchuk, *"One more proof about the spectrum of Transposition graph"* (`arXiv:2407.14948v1`),
under standard Lean axioms:

1. **Partitions, Young diagrams, and standard Young tableaux**:
   - Canonical bijection `sizedYoungDiagramEquivPartition` between Young diagrams of size `n` and
     integer partitions `n.Partition` (together with injectivity of `YoungDiagram.ofPartition`),
     explicit enumeration of all `5` partitions of `4` (`[4]`, `[3, 1]`, `[2, 2]`, `[2, 1, 1]`,
     `[1, 1, 1, 1]`), and standard Young tableau count `sytCount` ($f_\lambda$) with bridges to
     `TauCeti.standardCount` and the dimensions of rational and complex Specht modules.
   - Frame–Robinson–Thrall hook-length formula ($f_\lambda = n! / \prod_{(i, j)} h_{ij}^\lambda$)
     in multiplicative, exact divisibility, natural-number quotient, rational, and real forms,
     together with explicit evaluation $f_{(2, 2, 1)} = 5$ and complete enumeration
     `univ_syt_partition221` of all `5` standard Young tableaux (`firstSYT221`–`fifthSYT221`) of
     shape `(2, 2, 1)`.
2. **Ordinate-minus-abscissa cell content, total content sum $s_\lambda$, and conjugation**:
   - French-notation ordinate-minus-abscissa coordinate difference `ordinateMinusAbscissa`
     ($y - x = r - c = -\mathrm{cellContent}(r, c)$), standard-tableau entry content
     `tableauEntryContent` ($c_\lambda^t(i)$), and conjugate-tableau bijection `sytConjugateEquiv`
     converting standard cell content on $\lambda'$ into `tableauEntryContent` on $\lambda$.
   - Total content sum `contentSumS` ($s_\lambda$), tableau-independence of
     $\sum_{i=1}^n c_\lambda^t(i) = s_\lambda$, concrete evaluations $s_{(4)} = -6$ and
     $s_{(2, 2, 1)} = 2$ (noting that at `(2, 2, 1)` the cell `(2, 0)` has $y - x = 3 - 1 = 2$,
     giving sum $0 - 1 + 1 + 0 + 2 = 2$), closed row-length formula
     $s_\lambda = -\sum_{j=1}^k n_j(n_j - 2j + 1)/2$ over $\mathbb{Q}$, $\mathbb{R}$, and
     $\mathbb{Z}$, the $n = 6$ non-injectivity witness $s_{(3, 3)} = s_{(4, 1, 1)} = -3$, the
     conjugate part-counting formula $n'_j = \#\{i \mid n_i \ge j\}$, and negation under
     conjugation $s_\lambda = -s_{\lambda'}$.
3. **Regular representation of $\mathfrak{S}_n$ and Specht decomposition**:
   - Canonical permutation basis `permBasis` of $\mathbb{C}[\mathfrak{S}_n]$, left-regular action
     $\rho(g)(e_h) = e_{gh}$, dimension identity $\dim_{\mathbb{C}} V_\lambda = f_\lambda$, and
     explicit $\mathfrak{S}_n$-equivariant decompositions `leftRegularSpechtDecompEquiv`,
     `leftRegularSpechtDecompEquivSytCount`, and `leftRegularSpechtDecompEquivConjugate` of
     $\mathbb{C}[\mathfrak{S}_n]$ into $\bigoplus_{\lambda \vdash n} V_\lambda^{\oplus f_\lambda}$.

## Main declarations

- `Papers.arxiv_2407_14948.sizedYoungDiagramEquivPartition`,
  `Papers.arxiv_2407_14948.card_partition_four`, `Papers.arxiv_2407_14948.sytCount`,
  `Papers.arxiv_2407_14948.sytCount_mul_prod_hookLength`,
  `Papers.arxiv_2407_14948.sytCount_eq_factorial_div_prod_hookLength`,
  `Papers.arxiv_2407_14948.cast_rat_sytCount_eq_factorial_div_prod_hookLength`,
  `Papers.arxiv_2407_14948.cast_real_sytCount_eq_factorial_div_prod_hookLength`,
  `Papers.arxiv_2407_14948.partition221`, `Papers.arxiv_2407_14948.sytCount_partition221`,
  `Papers.arxiv_2407_14948.firstSYT221`, `Papers.arxiv_2407_14948.secondSYT221`,
  `Papers.arxiv_2407_14948.thirdSYT221`, `Papers.arxiv_2407_14948.fourthSYT221`,
  `Papers.arxiv_2407_14948.fifthSYT221`, `Papers.arxiv_2407_14948.univ_syt_partition221`.
- `Papers.arxiv_2407_14948.ordinateMinusAbscissa`,
  `Papers.arxiv_2407_14948.tableauEntryContent`,
  `Papers.arxiv_2407_14948.firstSYT221_entry_contents`,
  `Papers.arxiv_2407_14948.sytConjugateEquiv`,
  `Papers.arxiv_2407_14948.cellContent_sytConjugateEquiv`,
  `Papers.arxiv_2407_14948.contentSumS`,
  `Papers.arxiv_2407_14948.sum_tableauEntryContent_eq_contentSumS`,
  `Papers.arxiv_2407_14948.contentSumS_partition221`,
  `Papers.arxiv_2407_14948.firstSYT221_four_ne_one_and_contentSumS_partition221_ne_three`,
  `Papers.arxiv_2407_14948.cast_rat_contentSumS_eq_neg_sum_getD`,
  `Papers.arxiv_2407_14948.contentSumS_eq_neg_sum_fin_ediv`,
  `Papers.arxiv_2407_14948.partition33`, `Papers.arxiv_2407_14948.partition411`,
  `Papers.arxiv_2407_14948.partition33_ne_partition411_and_contentSumS_eq`,
  `Papers.arxiv_2407_14948.conjugate_parts_sort_getD_eq_card_filter`,
  `Papers.arxiv_2407_14948.contentSumS_eq_neg_contentSumS_conjugate`,
  `Papers.arxiv_2407_14948.contentSumS_conjugate`.
- `Papers.arxiv_2407_14948.permBasis`, `Papers.arxiv_2407_14948.leftRegular_apply_permBasis`,
  `Papers.arxiv_2407_14948.finrank_spechtModuleℂ_eq_sytCount`,
  `Papers.arxiv_2407_14948.leftRegularSpechtDecompEquiv`,
  `Papers.arxiv_2407_14948.leftRegularSpechtDecompEquivSytCount`,
  `Papers.arxiv_2407_14948.leftRegularSpechtDecompEquivConjugate`.

## Source correspondence

Source file: `main.tex`, Section 2 (`\label{sec2}`, lines 108–244):

- Subsection 2.1, lines 110–149:
  `sizedYoungDiagramEquivPartition`, `ofPartition_injective`, `partition4`, `partition31`,
  `partition22`, `partition211`, `partition1111`, `univ_partition_four`, `card_partition_four`.
- Subsection 2.1, lines 151–194:
  `sytCount`, `sytCount_def`, `sytCount_eq_standardCount`, `sytCount_eq_finrank_spechtModule`,
  `sytCount_eq_finrank_spechtModuleℂ`, `sytCount_pos`, `sytCount_conjugate`,
  `mem_hook_ofPartition_iff`, `card_hook_ofPartition`, `prod_hookLength_pos`,
  `prod_hookLength_dvd_factorial`, `sytCount_mul_prod_hookLength`,
  `sytCount_eq_factorial_div_prod_hookLength`,
  `cast_rat_sytCount_eq_factorial_div_prod_hookLength`,
  `cast_real_sytCount_eq_factorial_div_prod_hookLength`,
  `partition221`, `sytCount_partition221`, `firstSYT221`, `secondSYT221`, `thirdSYT221`,
  `fourthSYT221`, `fifthSYT221`, `firstSYT221_cells`, `secondSYT221_cells`, `thirdSYT221_cells`,
  `fourthSYT221_cells`, `fifthSYT221_cells`, `univ_syt_partition221`.
- Subsection 2.1, lines 196–226:
  `ordinateMinusAbscissa`, `tableauEntryContent`, `firstSYT221_entry_contents`,
  `sytConjugateEquiv`, `cellContent_sytConjugateEquiv`, `contentSumS`,
  `sum_tableauEntryContent_eq_contentSumS`, `contentSumS_indiscrete_four`,
  `contentSumS_partition221`, `firstSYT221_four_ne_one_and_contentSumS_partition221_ne_three`,
  `cast_rat_contentSumS_eq_neg_sum_getD`, `cast_rat_contentSumS_eq_neg_sum_fin`,
  `cast_real_contentSumS_eq_neg_sum_getD`, `cast_real_contentSumS_eq_neg_sum_fin`,
  `even_row_content_num`, `two_mul_contentSumS_eq_neg_sum_fin`, `contentSumS_eq_neg_sum_fin_ediv`,
  `partition33`, `partition411`, `partition33_ne_partition411_and_contentSumS_eq`,
  `conjugate_parts_sort_getD_eq_card_filter`, `conjugate_parts_sort_getD_eq_card_filter_range`,
  `contentSumS_eq_neg_contentSumS_conjugate`, `contentSumS_conjugate`.
- Subsection 2.2, lines 227–244:
  `permBasis`, `permBasis_apply`, `permBasis_repr_apply`, `leftRegular_apply_single`,
  `leftRegular_apply_permBasis`, `finrank_spechtModuleℂ_eq_sytCount`,
  `leftRegularSpechtDecompEquiv`, `leftRegularSpechtDecompEquivSytCount`,
  `leftRegularSpechtDecompEquivConjugate`.

## Formalization Notes

- In Subsection 2.1, lines 196 and 204 of `arXiv:2407.14948v1`, the worked example on the first
  standard Young tableau of shape $\lambda = (2, 2, 1)$ writes $c(5) = 3 - 1 = 1$ (for
  $3 - 1 = 2$) and states $s_{(2, 2, 1)} = 3$; evaluating both the cell-content sum
  $\sum_{i=1}^5 c_\lambda^t(i) = 0 + (-1) + 1 + 0 + 2 = 2$ and the row-length formula in Lemma 1
  gives $-\bigl(\frac{2(2 - 2 + 1)}{2} + \frac{2(2 - 4 + 1)}{2} + \frac{1(1 - 6 + 1)}{2}\bigr) =
  -(1 - 1 - 2) = 2$, formalized in `firstSYT221_entry_contents`, `contentSumS_partition221`, and
  `firstSYT221_four_ne_one_and_contentSumS_partition221_ne_three`.
-/

public section

open scoped BigOperators Nat DirectSum TensorProduct

namespace Papers.arxiv_2407_14948

/-! ### 1. Partitions, Young Diagrams, Standard Young Tableaux, and Hook-Length Formula -/

/-- Canonical equivalence between Young diagrams of size `n` and integer partitions of `n`,
re-exporting `YoungDiagram.sizedYoungDiagramEquivPartition`. -/
def sizedYoungDiagramEquivPartition (n : ℕ) :
    YoungDiagram.SizedYoungDiagram n ≃ n.Partition :=
  YoungDiagram.sizedYoungDiagramEquivPartition n

/-- Explicit unfolding of `sizedYoungDiagramEquivPartition`. -/
theorem sizedYoungDiagramEquivPartition_def (n : ℕ) :
    sizedYoungDiagramEquivPartition n = YoungDiagram.sizedYoungDiagramEquivPartition n :=
  (rfl)

/-- Applying `sizedYoungDiagramEquivPartition` converts a sized Young diagram to a partition via
`YoungDiagram.toPartition`. -/
@[simp, grind =]
theorem sizedYoungDiagramEquivPartition_apply {n : ℕ} (μ : YoungDiagram.SizedYoungDiagram n) :
    sizedYoungDiagramEquivPartition n μ = μ.1.toPartition μ.2 :=
  YoungDiagram.sizedYoungDiagramEquivPartition_apply μ

/-- Applying `(sizedYoungDiagramEquivPartition n).symm` sends a partition `lam` to
`⟨YoungDiagram.ofPartition lam, YoungDiagram.card_ofPartition lam⟩`. -/
@[simp, grind =]
theorem sizedYoungDiagramEquivPartition_symm_apply {n : ℕ} (lam : n.Partition) :
    (sizedYoungDiagramEquivPartition n).symm lam =
      ⟨YoungDiagram.ofPartition lam, YoungDiagram.card_ofPartition lam⟩ :=
  YoungDiagram.sizedYoungDiagramEquivPartition_symm_apply lam

/-- `YoungDiagram.ofPartition` is injective on integer partitions of `n`. -/
theorem ofPartition_injective (n : ℕ) :
    Function.Injective (YoungDiagram.ofPartition : n.Partition → YoungDiagram) :=
  YoungDiagram.ofPartition_injective

private def mkPartitionOfList (n : ℕ) (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n) :
    n.Partition where
  parts := l
  parts_pos ha := hpos _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hsum

private theorem sort_parts_mkPartitionOfList {n : ℕ} {l : List ℕ}
    (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n) (hsorted : l.Pairwise (· ≥ ·)) :
    (mkPartitionOfList n l hpos hsum).parts.sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) hsorted
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-- The partition `(4)` of `4`. -/
def partition4 : (4 : ℕ).Partition :=
  mkPartitionOfList 4 [4] (by decide) rfl

/-- The partition `(3, 1)` of `4`. -/
def partition31 : (4 : ℕ).Partition :=
  mkPartitionOfList 4 [3, 1] (by decide) rfl

/-- The partition `(2, 2)` of `4`. -/
def partition22 : (4 : ℕ).Partition :=
  mkPartitionOfList 4 [2, 2] (by decide) rfl

/-- The partition `(2, 1, 1)` of `4`. -/
def partition211 : (4 : ℕ).Partition :=
  mkPartitionOfList 4 [2, 1, 1] (by decide) rfl

/-- The partition `(1, 1, 1, 1)` of `4`. -/
def partition1111 : (4 : ℕ).Partition :=
  mkPartitionOfList 4 [1, 1, 1, 1] (by decide) rfl

/-- Sorted parts of `partition4` equal `[4]`. -/
@[simp, grind =]
theorem sort_parts_partition4 : partition4.parts.sort (· ≥ ·) = [4] :=
  sort_parts_mkPartitionOfList (n := 4) (l := [4]) (by decide) rfl (by decide)

/-- Sorted parts of `partition31` equal `[3, 1]`. -/
@[simp, grind =]
theorem sort_parts_partition31 : partition31.parts.sort (· ≥ ·) = [3, 1] :=
  sort_parts_mkPartitionOfList (n := 4) (l := [3, 1]) (by decide) rfl (by decide)

/-- Sorted parts of `partition22` equal `[2, 2]`. -/
@[simp, grind =]
theorem sort_parts_partition22 : partition22.parts.sort (· ≥ ·) = [2, 2] :=
  sort_parts_mkPartitionOfList (n := 4) (l := [2, 2]) (by decide) rfl (by decide)

/-- Sorted parts of `partition211` equal `[2, 1, 1]`. -/
@[simp, grind =]
theorem sort_parts_partition211 : partition211.parts.sort (· ≥ ·) = [2, 1, 1] :=
  sort_parts_mkPartitionOfList (n := 4) (l := [2, 1, 1]) (by decide) rfl (by decide)

/-- Sorted parts of `partition1111` equal `[1, 1, 1, 1]`. -/
@[simp, grind =]
theorem sort_parts_partition1111 : partition1111.parts.sort (· ≥ ·) = [1, 1, 1, 1] :=
  sort_parts_mkPartitionOfList (n := 4) (l := [1, 1, 1, 1]) (by decide) rfl (by decide)

/-- `partition4` agrees with `Nat.Partition.indiscrete 4`. -/
theorem partition4_eq_indiscrete : partition4 = Nat.Partition.indiscrete 4 := by
  apply Nat.Partition.sort_parts_injective
  dsimp only
  rw [sort_parts_partition4, Nat.Partition.indiscrete_parts (by decide : (4 : ℕ) ≠ 0)]
  exact (sort_parts_mkPartitionOfList (n := 4) (l := [4]) (by decide) rfl (by decide)).symm

private theorem sort_parts_four_classification (lam : (4 : ℕ).Partition) :
    lam.parts.sort (· ≥ ·) = [4] ∨
      lam.parts.sort (· ≥ ·) = [3, 1] ∨
      lam.parts.sort (· ≥ ·) = [2, 2] ∨
      lam.parts.sort (· ≥ ·) = [2, 1, 1] ∨
      lam.parts.sort (· ≥ ·) = [1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort lam.parts (· ≥ ·)
  have hp : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦
    lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hsum : (lam.parts.sort (· ≥ ·)).sum = 4 := Nat.Partition.sum_sort_parts lam
  generalize lam.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp_all <;> omega

/-- Complete classification of the `5` partitions of `4`: `(4)`, `(3, 1)`, `(2, 2)`, `(2, 1, 1)`,
and `(1, 1, 1, 1)`. -/
theorem univ_partition_four :
    (Finset.univ : Finset (4 : ℕ).Partition) =
      {partition4, partition31, partition22, partition211, partition1111} := by
  ext lam
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases sort_parts_four_classification lam with h | h | h | h | h
  · left; exact Nat.Partition.sort_parts_injective (h.trans sort_parts_partition4.symm)
  · right; left; exact Nat.Partition.sort_parts_injective (h.trans sort_parts_partition31.symm)
  · right; right; left
    exact Nat.Partition.sort_parts_injective (h.trans sort_parts_partition22.symm)
  · right; right; right; left
    exact Nat.Partition.sort_parts_injective (h.trans sort_parts_partition211.symm)
  · right; right; right; right
    exact Nat.Partition.sort_parts_injective (h.trans sort_parts_partition1111.symm)

/-- There are exactly `5` partitions of `4` (and hence `5` Young diagrams of size `4`). -/
theorem card_partition_four : Fintype.card (4 : ℕ).Partition = 5 := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 4)),
    univ_partition_four]
  simp only [Finset.image_insert, Finset.image_singleton, sort_parts_partition4,
    sort_parts_partition31, sort_parts_partition22, sort_parts_partition211,
    sort_parts_partition1111]
  decide

/-- There are exactly `5` Young diagrams of size `4`. -/
theorem card_sizedYoungDiagram_four : Fintype.card (YoungDiagram.SizedYoungDiagram 4) = 5 := by
  rw [Fintype.card_congr (sizedYoungDiagramEquivPartition 4), card_partition_four]

/-- The number $f_\lambda$ of standard Young tableaux of shape $\lambda \vdash n$. -/
noncomputable def sytCount {n : ℕ} (lam : n.Partition) : ℕ :=
  Fintype.card (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam))

/-- Explicit definition of `sytCount`. -/
theorem sytCount_def {n : ℕ} (lam : n.Partition) :
    sytCount lam = Fintype.card (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  (rfl)

/-- Bridge from `sytCount` to `TauCeti.standardCount`. -/
@[simp, grind =]
theorem sytCount_eq_standardCount {n : ℕ} (lam : n.Partition) :
    sytCount lam = TauCeti.standardCount (YoungDiagram.ofPartition lam) :=
  (TauCeti.standardCount_def (YoungDiagram.ofPartition lam)).symm

/-- `sytCount lam` equals the rational dimension of `TauCeti.spechtModule (R := ℚ) lam`. -/
theorem sytCount_eq_finrank_spechtModule {n : ℕ} (lam : n.Partition) :
    sytCount lam = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
  rw [sytCount_eq_standardCount, TauCeti.finrank_spechtModule]

/-- `Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam)` equals `sytCount lam`. -/
theorem finrank_spechtModule_eq_sytCount {n : ℕ} (lam : n.Partition) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) = sytCount lam :=
  (sytCount_eq_finrank_spechtModule lam).symm

/-- `Module.finrank ℂ (TauCeti.spechtModuleℂ lam)` equals `sytCount lam`. -/
theorem finrank_spechtModuleℂ_eq_sytCount {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ (TauCeti.spechtModuleℂ lam) = sytCount lam := by
  rw [TauCeti.finrank_spechtModuleℂ, finrank_spechtModule_eq_sytCount]

/-- Symmetric form identifying `sytCount lam` with
`Module.finrank ℂ (TauCeti.spechtModuleℂ lam)`. -/
theorem sytCount_eq_finrank_spechtModuleℂ {n : ℕ} (lam : n.Partition) :
    sytCount lam = Module.finrank ℂ (TauCeti.spechtModuleℂ lam) :=
  (finrank_spechtModuleℂ_eq_sytCount lam).symm

/-- Every partition $\lambda \vdash n$ admits at least one standard Young tableau
($f_\lambda > 0$). -/
theorem sytCount_pos {n : ℕ} (lam : n.Partition) : 0 < sytCount lam := by
  rw [sytCount_eq_standardCount]
  exact TauCeti.standardCount_pos (YoungDiagram.ofPartition lam)

/-- Conjugating a partition preserves the number of standard Young tableaux:
$f_{\lambda'} = f_\lambda$. -/
@[grind =]
theorem sytCount_conjugate {n : ℕ} (lam : n.Partition) :
    sytCount lam.conjugate = sytCount lam := by
  rw [sytCount_eq_standardCount, sytCount_eq_standardCount, YoungDiagram.ofPartition_conjugate,
    TauCeti.standardCount_transpose]

/-- The sum of squares $\sum_{\lambda \vdash n} f_\lambda^2$ equals $n!$. -/
theorem sum_sq_sytCount (n : ℕ) : ∑ lam : n.Partition, sytCount lam ^ 2 = n ! := by
  simpa only [sytCount_eq_standardCount] using TauCeti.sum_sq_standardCount n

/-- Explicit cell-membership characterization of the hook $H_{ij}^\lambda$ of a cell `c` in
`YoungDiagram.ofPartition lam`: a cell `d` belongs to `(YoungDiagram.ofPartition lam).hook c` if
and only if `d` lies in the diagram and shares either the row of `c` with `c.2 ≤ d.2` or the column
of `c` with `c.1 ≤ d.1`. -/
theorem mem_hook_ofPartition_iff {n : ℕ} (lam : n.Partition) {c d : ℕ × ℕ}
    (hc : c ∈ YoungDiagram.ofPartition lam) :
    d ∈ (YoungDiagram.ofPartition lam).hook c ↔
      d ∈ YoungDiagram.ofPartition lam ∧
        ((d.1 = c.1 ∧ c.2 ≤ d.2) ∨ (d.2 = c.2 ∧ c.1 ≤ d.1)) := by
  rw [YoungDiagram.mem_hook]
  constructor
  · rintro (rfl | ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩)
    · exact ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩
    · exact ⟨hd, Or.inl ⟨h1, h2.le⟩⟩
    · exact ⟨hd, Or.inr ⟨h1, h2.le⟩⟩
  · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases eq_or_lt_of_le h2 with h2eq | h2lt
      · exact Or.inl (Prod.ext h1 h2eq.symm)
      · exact Or.inr (Or.inl ⟨hd, h1, h2lt⟩)
    · rcases eq_or_lt_of_le h2 with h2eq | h2lt
      · exact Or.inl (Prod.ext h2eq.symm h1)
      · exact Or.inr (Or.inr ⟨hd, h1, h2lt⟩)

/-- The hook length $h_{ij}^\lambda$ of a cell `c` in `YoungDiagram.ofPartition lam` equals the
cardinality of its hook finset `(YoungDiagram.ofPartition lam).hook c`. -/
theorem card_hook_ofPartition {n : ℕ} (lam : n.Partition) (c : ℕ × ℕ) :
    ((YoungDiagram.ofPartition lam).hook c).card = (YoungDiagram.ofPartition lam).hookLength c :=
  (YoungDiagram.ofPartition lam).card_hook c

/-- The product of hook lengths across all cells of `YoungDiagram.ofPartition lam` is strictly
positive. -/
theorem prod_hookLength_pos {n : ℕ} (lam : n.Partition) :
    0 < ∏ c ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength c :=
  (YoungDiagram.ofPartition lam).prod_hookLength_pos

/-- The product of hook lengths across all cells of `YoungDiagram.ofPartition lam` divides $n!$. -/
theorem prod_hookLength_dvd_factorial {n : ℕ} (lam : n.Partition) :
    (∏ c ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength c) ∣
      n ! := by
  simpa only [YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition lam).prod_hookLength_dvd_factorial

/-- **Frame–Robinson–Thrall hook-length formula (multiplicative form)**:
$f_\lambda \cdot \prod_{c \in D(\lambda)} h^\lambda_c = n!$. -/
theorem sytCount_mul_prod_hookLength {n : ℕ} (lam : n.Partition) :
    sytCount lam *
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength c =
      n ! := by
  rw [sytCount_eq_standardCount, TauCeti.standardCount_mul_prod_hookLength,
    YoungDiagram.card_ofPartition]

/-- **Frame–Robinson–Thrall hook-length formula (exact $\mathbb{N}$-quotient form)**:
$f_\lambda = n! / \prod_{c \in D(\lambda)} h^\lambda_c$. -/
theorem sytCount_eq_factorial_div_prod_hookLength {n : ℕ} (lam : n.Partition) :
    sytCount lam =
      n ! /
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          (YoungDiagram.ofPartition lam).hookLength c := by
  rw [sytCount_eq_standardCount, TauCeti.standardCount_eq_factorial_div_prod_hookLength,
    YoungDiagram.card_ofPartition]

/-- **Frame–Robinson–Thrall hook-length formula over $\mathbb{Q}$**:
$(f_\lambda : \mathbb{Q}) = n! / \prod_{c \in D(\lambda)} h^\lambda_c$. -/
theorem cast_rat_sytCount_eq_factorial_div_prod_hookLength {n : ℕ} (lam : n.Partition) :
    (sytCount lam : ℚ) =
      (n ! : ℚ) /
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          ((YoungDiagram.ofPartition lam).hookLength c : ℚ) := by
  rw [sytCount_eq_standardCount, TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength,
    YoungDiagram.card_ofPartition]

/-- **Frame–Robinson–Thrall hook-length formula over $\mathbb{R}$**:
$(f_\lambda : \mathbb{R}) = n! / \prod_{c \in D(\lambda)} h^\lambda_c$. -/
theorem cast_real_sytCount_eq_factorial_div_prod_hookLength {n : ℕ} (lam : n.Partition) :
    (sytCount lam : ℝ) =
      (n ! : ℝ) /
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          ((YoungDiagram.ofPartition lam).hookLength c : ℝ) := by
  rw [sytCount_eq_standardCount, TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength,
    YoungDiagram.card_ofPartition]

/-- The concrete partition $\lambda = (2, 2, 1) \vdash 5$. -/
def partition221 : (5 : ℕ).Partition :=
  mkPartitionOfList 5 [2, 2, 1] (by decide) rfl

/-- Sorted parts of `partition221` equal `[2, 2, 1]`. -/
@[simp, grind =]
theorem sort_parts_partition221 : partition221.parts.sort (· ≥ ·) = [2, 2, 1] :=
  sort_parts_mkPartitionOfList (n := 5) (l := [2, 2, 1]) (by decide) rfl (by decide)

private theorem ofPartition_eq_ofRowLensFin_two {n : ℕ} (lam : n.Partition) (a b : ℕ)
    (hab : b ≤ a) (hsort : lam.parts.sort (· ≥ ·) = [a, b]) :
    YoungDiagram.ofPartition lam =
      YoungDiagram.ofRowLensFin ![a, b]
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) := by
  have hanti : Antitone (![a, b] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | ⟨_ | i⟩
  · simpa using (YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 0).symm
  · simpa using (YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 1).symm
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![a, b] hanti (by omega)]; rfl

private theorem ofPartition_eq_ofRowLensFin_three {n : ℕ} (lam : n.Partition) (a b c : ℕ)
    (hbc : c ≤ b) (hab : b ≤ a) (hsort : lam.parts.sort (· ≥ ·) = [a, b, c]) :
    YoungDiagram.ofPartition lam =
      YoungDiagram.ofRowLensFin ![a, b, c]
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; omega) := by
  have hanti : Antitone (![a, b, c] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; omega
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | ⟨_ | ⟨_ | i⟩⟩
  · simpa using (YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hanti 0).symm
  · simpa using (YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hanti 1).symm
  · simpa using (YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hanti 2).symm
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![a, b, c] hanti (by omega)]; rfl

private theorem sytCount_mul_of_sort_two {n : ℕ} (lam : n.Partition) (a b : ℕ)
    (hab : b ≤ a) (hsum : a + b = n) (hsort : lam.parts.sort (· ≥ ·) = [a, b]) :
    sytCount lam * ((a + 1)! * b !) = n ! * (a + 1 - b) := by
  have hanti : Antitone (![a, b] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  let μ := YoungDiagram.ofRowLensFin ![a, b] hanti
  have hcard : μ.card = n := by rw [YoungDiagram.card_ofRowLensFin]; simp [hsum]
  have hb0 : μ.betaNumber 2 0 = a + 1 := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 0
  have hb1 : μ.betaNumber 2 1 = b := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 1
  have h := TauCeti.standardCount_mul_prod_factorial_betaNumber μ
    (YoungDiagram.colLen_zero_ofRowLensFin_le ![a, b] hanti)
  rw [hcard] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Finset.Ico_self,
    Finset.prod_empty, mul_one, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
    hb0, hb1] at h
  rw [sytCount_eq_standardCount, ofPartition_eq_ofRowLensFin_two lam a b hab hsort]
  exact h

private theorem sytCount_mul_of_sort_three {n : ℕ} (lam : n.Partition) (a b c : ℕ)
    (hbc : c ≤ b) (hab : b ≤ a) (hsum : a + b + c = n)
    (hsort : lam.parts.sort (· ≥ ·) = [a, b, c]) :
    sytCount lam * ((a + 2)! * (b + 1)! * c !) =
      n ! * ((a + 2 - (b + 1)) * (a + 2 - c) * (b + 1 - c)) := by
  have hanti : Antitone (![a, b, c] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; omega
  let μ := YoungDiagram.ofRowLensFin ![a, b, c] hanti
  have hcard : μ.card = n := by
    rw [YoungDiagram.card_ofRowLensFin]; simp [Fin.sum_univ_three, hsum]
  have hb0 : μ.betaNumber 3 0 = a + 2 := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hanti 0
  have hb1 : μ.betaNumber 3 1 = b + 1 := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hanti 1
  have hb2 : μ.betaNumber 3 2 = c := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hanti 2
  have h := TauCeti.standardCount_mul_prod_factorial_betaNumber μ
    (YoungDiagram.colLen_zero_ofRowLensFin_le ![a, b, c] hanti)
  rw [hcard] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Finset.Ico_self,
    Finset.prod_empty, mul_one, show Finset.Ico 1 3 = {1, 2} by decide,
    show Finset.Ico 2 3 = {2} by decide,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
    hb0, hb1, hb2] at h
  rw [sytCount_eq_standardCount, ofPartition_eq_ofRowLensFin_three lam a b c hbc hab hsort]
  linarith

/-- There are exactly $f_{(2, 2, 1)} = 5$ standard Young tableaux of shape `(2, 2, 1)`. -/
theorem sytCount_partition221 : sytCount partition221 = 5 := by
  have h := sytCount_mul_of_sort_three partition221 2 2 1 (by decide) (by decide) rfl
    sort_parts_partition221
  have hval : ((2 + 2)! * (2 + 1)! * 1!) = 144 ∧
      5! * ((2 + 2 - (2 + 1)) * (2 + 2 - 1) * (2 + 1 - 1)) = 720 := by decide
  rw [hval.1, hval.2] at h
  omega

/-- Cell-set characterization for `YoungDiagram.ofPartition partition221`. -/
theorem cells_ofPartition_partition221 :
    (YoungDiagram.ofPartition partition221).cells = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} := by
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
    sort_parts_partition221]
  rcases r with _ | ⟨_ | ⟨_ | r⟩⟩ <;> simp [List.getD] <;> omega

private def cells221 : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}

private theorem mem_cells221 {u : ℕ × ℕ} (hu : u ∈ YoungDiagram.ofPartition partition221) :
    u ∈ cells221 := by
  change u ∈ ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ))
  rwa [← cells_ofPartition_partition221, YoungDiagram.mem_cells]

private def mkSYT221 (f : ℕ × ℕ → Fin 5) (g : Fin 5 → ℕ × ℕ)
    (hg : ∀ m : Fin 5, g m ∈ cells221) (hfg : ∀ m : Fin 5, f (g m) = m)
    (hgf : ∀ u ∈ cells221, g (f u) = u)
    (hrow : ∀ u ∈ cells221, ∀ v ∈ cells221, u.1 = v.1 → u.2 < v.2 → f u < f v)
    (hcol : ∀ u ∈ cells221, ∀ v ∈ cells221, u.2 = v.2 → u.1 < v.1 → f u < f v) :
    TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) where
  toTableau :=
    { toFun := fun c ↦ Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f c.1)
      invFun := fun k ↦
        ⟨g (Fin.cast (YoungDiagram.card_ofPartition partition221) k), by
          rw [cells_ofPartition_partition221]
          exact hg (Fin.cast (YoungDiagram.card_ofPartition partition221) k)⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        change g (Fin.cast (YoungDiagram.card_ofPartition partition221)
          (Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f u))) = u
        have hcast : Fin.cast (YoungDiagram.card_ofPartition partition221)
            (Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f u)) = f u := by
          apply Fin.ext; simp
        rw [hcast]
        exact hgf u (mem_cells221 ((YoungDiagram.mem_cells _).mp hu))
      right_inv := fun k ↦ by
        apply Fin.ext
        change (f (g (Fin.cast (YoungDiagram.card_ofPartition partition221) k))).val = k.val
        rw [hfg]; simp }
  row_strict' := fun {i j₁ j₂} hj hcell ↦ by
    have hu := mem_cells221
      ((YoungDiagram.ofPartition partition221).up_left_mem le_rfl hj.le hcell)
    change Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f (i, j₁)) <
      Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f (i, j₂))
    rw [Fin.cast_lt_cast]
    exact hrow (i, j₁) hu (i, j₂) (mem_cells221 hcell) rfl hj
  col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
    have hu := mem_cells221
      ((YoungDiagram.ofPartition partition221).up_left_mem hi.le le_rfl hcell)
    change Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f (i₁, j)) <
      Fin.cast (YoungDiagram.card_ofPartition partition221).symm (f (i₂, j))
    rw [Fin.cast_lt_cast]
    exact hcol (i₁, j) hu (i₂, j) (mem_cells221 hcell) rfl hi

private theorem mkSYT221_symm_cell (f : ℕ × ℕ → Fin 5) (g : Fin 5 → ℕ × ℕ)
    {hg : ∀ m : Fin 5, g m ∈ cells221} {hfg : ∀ m : Fin 5, f (g m) = m}
    {hgf : ∀ u ∈ cells221, g (f u) = u}
    {hrow : ∀ u ∈ cells221, ∀ v ∈ cells221, u.1 = v.1 → u.2 < v.2 → f u < f v}
    {hcol : ∀ u ∈ cells221, ∀ v ∈ cells221, u.2 = v.2 → u.1 < v.1 → f u < f v} (i : Fin 5) :
    (((mkSYT221 f g hg hfg hgf hrow hcol).toTableau.symm
      (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1) = g i := by
  change g (Fin.cast (YoungDiagram.card_ofPartition partition221)
    (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)) = g i
  exact congrArg g (by apply Fin.ext; simp)

private theorem ofFn_mkSYT221_symm_cell (f : ℕ × ℕ → Fin 5) (g : Fin 5 → ℕ × ℕ)
    {hg : ∀ m : Fin 5, g m ∈ cells221} {hfg : ∀ m : Fin 5, f (g m) = m}
    {hgf : ∀ u ∈ cells221, g (f u) = u}
    {hrow : ∀ u ∈ cells221, ∀ v ∈ cells221, u.1 = v.1 → u.2 < v.2 → f u < f v}
    {hcol : ∀ u ∈ cells221, ∀ v ∈ cells221, u.2 = v.2 → u.1 < v.1 → f u < f v} :
    (List.ofFn fun i : Fin 5 ↦
      (((mkSYT221 f g hg hfg hgf hrow hcol).toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1)) =
      List.ofFn g :=
  congrArg List.ofFn (funext (mkSYT221_symm_cell f g))

private def f221_1 : ℕ × ℕ → Fin 5
  | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3 | _ => 4
private def g221_1 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (2, 0)

private def f221_2 : ℕ × ℕ → Fin 5
  | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 4 | _ => 3
private def g221_2 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (2, 0) | 4 => (1, 1)

private def f221_3 : ℕ × ℕ → Fin 5
  | (0, 0) => 0 | (0, 1) => 2 | (1, 0) => 1 | (1, 1) => 3 | _ => 4
private def g221_3 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1) | 4 => (2, 0)

private def f221_4 : ℕ × ℕ → Fin 5
  | (0, 0) => 0 | (0, 1) => 2 | (1, 0) => 1 | (1, 1) => 4 | _ => 3
private def g221_4 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (2, 0) | 4 => (1, 1)

private def f221_5 : ℕ × ℕ → Fin 5
  | (0, 0) => 0 | (0, 1) => 3 | (1, 0) => 1 | (1, 1) => 4 | _ => 2
private def g221_5 : Fin 5 → ℕ × ℕ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (0, 1) | 4 => (1, 1)

/-- Standard Young tableau `5 / 3 4 / 1 2` of shape `(2, 2, 1)` in French notation, placing `1, 2`
in row `0`, `3, 4` in row `1`, and `5` in row `2` (represented by `0`-indexed labels `0..4`). -/
def firstSYT221 : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) :=
  mkSYT221 f221_1 g221_1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Standard Young tableau `4 / 3 5 / 1 2` of shape `(2, 2, 1)` in French notation, placing `1, 2`
in row `0`, `3, 5` in row `1`, and `4` in row `2` (represented by `0`-indexed labels `0..4`). -/
def secondSYT221 : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) :=
  mkSYT221 f221_2 g221_2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Standard Young tableau `5 / 2 4 / 1 3` of shape `(2, 2, 1)` in French notation, placing `1, 3`
in row `0`, `2, 4` in row `1`, and `5` in row `2` (represented by `0`-indexed labels `0..4`). -/
def thirdSYT221 : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) :=
  mkSYT221 f221_3 g221_3 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Standard Young tableau `4 / 2 5 / 1 3` of shape `(2, 2, 1)` in French notation, placing `1, 3`
in row `0`, `2, 5` in row `1`, and `4` in row `2` (represented by `0`-indexed labels `0..4`). -/
def fourthSYT221 : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) :=
  mkSYT221 f221_4 g221_4 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Standard Young tableau `3 / 2 5 / 1 4` of shape `(2, 2, 1)` in French notation, placing `1, 4`
in row `0`, `2, 5` in row `1`, and `3` in row `2` (represented by `0`-indexed labels `0..4`). -/
def fifthSYT221 : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) :=
  mkSYT221 f221_5 g221_5 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem firstSYT221_symm_cell (i : Fin 5) :
    ((firstSYT221.toTableau.symm
      (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1) = g221_1 i :=
  mkSYT221_symm_cell f221_1 g221_1 i

/-- Cell coordinates of labels `0..4` in `firstSYT221`:
`[(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)]`. -/
theorem firstSYT221_cells :
    (List.ofFn fun i : Fin 5 ↦
      (firstSYT221.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1)
        = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)] :=
  (ofFn_mkSYT221_symm_cell f221_1 g221_1).trans (by decide)

/-- Cell coordinates of labels `0..4` in `secondSYT221`:
`[(0, 0), (0, 1), (1, 0), (2, 0), (1, 1)]`. -/
theorem secondSYT221_cells :
    (List.ofFn fun i : Fin 5 ↦
      (secondSYT221.toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1)
        = [(0, 0), (0, 1), (1, 0), (2, 0), (1, 1)] :=
  (ofFn_mkSYT221_symm_cell f221_2 g221_2).trans (by decide)

/-- Cell coordinates of labels `0..4` in `thirdSYT221`:
`[(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]`. -/
theorem thirdSYT221_cells :
    (List.ofFn fun i : Fin 5 ↦
      (thirdSYT221.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1)
        = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)] :=
  (ofFn_mkSYT221_symm_cell f221_3 g221_3).trans (by decide)

/-- Cell coordinates of labels `0..4` in `fourthSYT221`:
`[(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)]`. -/
theorem fourthSYT221_cells :
    (List.ofFn fun i : Fin 5 ↦
      (fourthSYT221.toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1)
        = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)] :=
  (ofFn_mkSYT221_symm_cell f221_4 g221_4).trans (by decide)

/-- Cell coordinates of labels `0..4` in `fifthSYT221`:
`[(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)]`. -/
theorem fifthSYT221_cells :
    (List.ofFn fun i : Fin 5 ↦
      (fifthSYT221.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1)
        = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)] :=
  (ofFn_mkSYT221_symm_cell f221_5 g221_5).trans (by decide)

/-- Complete enumeration of all `5` standard Young tableaux of shape `(2, 2, 1)`. -/
theorem univ_syt_partition221 :
    (Finset.univ :
        Finset (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221))) =
      {firstSYT221, secondSYT221, thirdSYT221, fourthSYT221, fifthSYT221} := by
  let s : Finset (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221)) :=
    {firstSYT221, secondSYT221, thirdSYT221, fourthSYT221, fifthSYT221}
  symm
  refine Finset.eq_univ_of_card s ?_
  let cellList :
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221) → List (ℕ × ℕ) :=
    fun t ↦ List.ofFn fun i : Fin 5 ↦
      (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition partition221).symm i)).1
  have himg : (s.image cellList).card = 5 := by
    simp only [s, cellList, Finset.image_insert, Finset.image_singleton, firstSYT221_cells,
      secondSYT221_cells, thirdSYT221_cells, fourthSYT221_cells, fifthSYT221_cells]
    decide
  have hle1 : (s.image cellList).card ≤ s.card := Finset.card_image_le
  have hle2 : s.card ≤ Fintype.card
      (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221)) :=
    Finset.card_le_univ s
  have hcard5 : Fintype.card
      (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition partition221)) = 5 :=
    sytCount_partition221
  omega


/-! ### 2. Ordinate-Minus-Abscissa Cell Content, Sum $s_\lambda$, and Conjugation -/

/-- French-notation **ordinate minus abscissa** $y - x = r - c \in \mathbb{Z}$ of a $0$-indexed
cell `u = (r, c)` (where $1$-indexed abscissa is $x = c + 1$ and $1$-indexed ordinate is
$y = r + 1$). -/
def ordinateMinusAbscissa (u : ℕ × ℕ) : ℤ :=
  (u.1 : ℤ) - (u.2 : ℤ)

/-- Explicit coordinate formula for `ordinateMinusAbscissa`. -/
theorem ordinateMinusAbscissa_def (u : ℕ × ℕ) :
    ordinateMinusAbscissa u = (u.1 : ℤ) - (u.2 : ℤ) :=
  (rfl)

/-- Evaluation of `ordinateMinusAbscissa` on a pair `(r, c)`. -/
@[grind =]
theorem ordinateMinusAbscissa_mk (r c : ℕ) :
    ordinateMinusAbscissa (r, c) = (r : ℤ) - (c : ℤ) :=
  (rfl)

/-- `ordinateMinusAbscissa` is the negation of `YoungDiagram.cellContent` ($c - r$). -/
@[simp, grind =]
theorem ordinateMinusAbscissa_eq_neg_cellContent (u : ℕ × ℕ) :
    ordinateMinusAbscissa u = -YoungDiagram.cellContent u := by
  rw [ordinateMinusAbscissa_def, YoungDiagram.cellContent_def]
  ring

/-- Swapping coordinates negates `ordinateMinusAbscissa`. -/
@[grind =]
theorem ordinateMinusAbscissa_swap (u : ℕ × ℕ) :
    ordinateMinusAbscissa u.swap = -ordinateMinusAbscissa u := by
  rw [ordinateMinusAbscissa_def, ordinateMinusAbscissa_def, Prod.fst_swap, Prod.snd_swap]
  ring

/-- **Entry content** $c_\lambda^t(i) = y - x \in \mathbb{Z}$ of label `i : Fin n` in a standard
Young tableau `t` of shape $\lambda \vdash n$. -/
def tableauEntryContent {n : ℕ} {lam : n.Partition}
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) : ℤ :=
  ordinateMinusAbscissa
    (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1

/-- Explicit definition of `tableauEntryContent`. -/
theorem tableauEntryContent_def {n : ℕ} {lam : n.Partition}
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    tableauEntryContent t i =
      ordinateMinusAbscissa
        (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1 :=
  (rfl)

/-- `tableauEntryContent` equals the negated `YoungDiagram.cellContent` of the cell of `t` carrying
label `i`. -/
@[simp, grind =]
theorem tableauEntryContent_eq_neg_cellContent {n : ℕ} {lam : n.Partition}
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    tableauEntryContent t i =
      -YoungDiagram.cellContent
        (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1 := by
  rw [tableauEntryContent_def, ordinateMinusAbscissa_eq_neg_cellContent]

/-- Evaluating `tableauEntryContent` on `firstSYT221` (shape `(2, 2, 1)`):
$c(1) = 0$, $c(2) = -1$, $c(3) = 1$, $c(4) = 0$, and $c(5) = 3 - 1 = 2$. -/
theorem firstSYT221_entry_contents :
    tableauEntryContent firstSYT221 0 = 0 ∧
      tableauEntryContent firstSYT221 1 = -1 ∧
      tableauEntryContent firstSYT221 2 = 1 ∧
      tableauEntryContent firstSYT221 3 = 0 ∧
      tableauEntryContent firstSYT221 4 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [tableauEntryContent_def, firstSYT221_symm_cell]; decide

private def sytCongr {μ ν : YoungDiagram} (h : μ = ν) :
    TauCeti.StandardYoungTableau μ ≃ TauCeti.StandardYoungTableau ν where
  toFun t :=
    { toTableau :=
        (Equiv.subtypeEquivRight (by intro c; rw [h])).symm.trans
          (t.toTableau.trans (finCongr (congrArg YoungDiagram.card h)))
      row_strict' := by subst h; exact fun hj hc ↦ t.row_strict hj hc
      col_strict' := by subst h; exact fun hi hc ↦ t.col_strict hi hc }
  invFun t :=
    { toTableau :=
        (Equiv.subtypeEquivRight (by intro c; rw [h])).trans
          (t.toTableau.trans (finCongr (congrArg YoungDiagram.card h).symm))
      row_strict' := by subst h; exact fun hj hc ↦ t.row_strict hj hc
      col_strict' := by subst h; exact fun hi hc ↦ t.col_strict hi hc }
  left_inv t := by subst h; ext c; rfl
  right_inv t := by subst h; ext c; rfl

private theorem sytCongr_symm_cell {μ ν : YoungDiagram} (h : μ = ν)
    (t : TauCeti.StandardYoungTableau μ) (k : Fin ν.card) :
    (((sytCongr h t).toTableau.symm k) : ℕ × ℕ) =
      ((t.toTableau.symm (Fin.cast (congrArg YoungDiagram.card h).symm k)) : ℕ × ℕ) := by
  subst h
  rfl

/-- Canonical transposition bijection between standard Young tableaux of shape $\lambda$ and
standard Young tableaux of the conjugate shape $\lambda'$. -/
def sytConjugateEquiv {n : ℕ} (lam : n.Partition) :
    TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam) ≃
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam.conjugate) :=
  (TauCeti.StandardYoungTableau.transposeEquiv (YoungDiagram.ofPartition lam)).trans
    (sytCongr (YoungDiagram.ofPartition_conjugate lam).symm)

/-- Under `sytConjugateEquiv`, the cell occupied by `i : Fin n` in `sytConjugateEquiv lam t` is the
coordinate swap of the cell occupied by `i` in `t`. -/
@[simp, grind =]
theorem cell_sytConjugateEquiv {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    (((sytConjugateEquiv lam t).toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition lam.conjugate).symm i)).1) =
      ((t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1).swap := by
  dsimp only [sytConjugateEquiv, Equiv.trans_apply]
  rw [sytCongr_symm_cell]
  simp only [TauCeti.StandardYoungTableau.transposeEquiv_apply,
    TauCeti.StandardYoungTableau.transpose_toTableau,
    TauCeti.YoungTableau.transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply]
  exact congrArg (fun k ↦ (t.toTableau.symm k).1.swap) (by apply Fin.ext; simp)

/-- Standard `YoungDiagram.cellContent` ($c - r$) on the conjugate tableau `sytConjugateEquiv lam t`
equals Kravchuk's ordinate-minus-abscissa content `tableauEntryContent t i` ($r - c$) on `t`. -/
@[grind =]
theorem cellContent_sytConjugateEquiv {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    YoungDiagram.cellContent
        (((sytConjugateEquiv lam t).toTableau.symm
          (Fin.cast (YoungDiagram.card_ofPartition lam.conjugate).symm i)).1) =
      tableauEntryContent t i := by
  rw [cell_sytConjugateEquiv, YoungDiagram.cellContent_swap, tableauEntryContent_eq_neg_cellContent]

/-- `tableauEntryContent` on `sytConjugateEquiv lam t` negates `tableauEntryContent` on `t`. -/
@[grind =]
theorem tableauEntryContent_sytConjugateEquiv {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    tableauEntryContent (sytConjugateEquiv lam t) i = -tableauEntryContent t i := by
  rw [tableauEntryContent_def, cell_sytConjugateEquiv, ordinateMinusAbscissa_swap,
    ← tableauEntryContent_def]

/-- Total ordinate-minus-abscissa content sum
$s_\lambda = \sum_{u \in D(\lambda)} (y - x) \in \mathbb{Z}$ of a partition $\lambda \vdash n$. -/
def contentSumS {n : ℕ} (lam : n.Partition) : ℤ :=
  ∑ u ∈ (YoungDiagram.ofPartition lam).cells, ordinateMinusAbscissa u

/-- Explicit cell-sum definition of `contentSumS`. -/
theorem contentSumS_def {n : ℕ} (lam : n.Partition) :
    contentSumS lam = ∑ u ∈ (YoungDiagram.ofPartition lam).cells, ordinateMinusAbscissa u :=
  (rfl)

/-- `contentSumS lam` equals the negation of `lam.totalContent`
(`= -(YoungDiagram.ofPartition lam).contentSum`). -/
@[simp, grind =]
theorem contentSumS_eq_neg_totalContent {n : ℕ} (lam : n.Partition) :
    contentSumS lam = -lam.totalContent := by
  rw [contentSumS_def, Nat.Partition.totalContent_def, YoungDiagram.contentSum_def]
  simp only [ordinateMinusAbscissa_eq_neg_cellContent, Finset.sum_neg_distrib]

/-- **Tableau-independence of the entry-content sum**: for every standard Young tableau `t` of
shape $\lambda \vdash n$, $\sum_{i \in \mathrm{Fin}\,n} c_\lambda^t(i) = s_\lambda$. -/
@[grind =]
theorem sum_tableauEntryContent_eq_contentSumS {n : ℕ} {lam : n.Partition}
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ∑ i : Fin n, tableauEntryContent t i = contentSumS lam := by
  rw [contentSumS_def, ← Finset.sum_attach (YoungDiagram.ofPartition lam).cells]
  let e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells :=
    (finCongr (YoungDiagram.card_ofPartition lam).symm).trans t.toTableau.symm
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Any two standard Young tableaux `t₁, t₂` of shape $\lambda \vdash n$ have identical
entry-content sums. -/
theorem sum_tableauEntryContent_eq_sum_tableauEntryContent {n : ℕ} {lam : n.Partition}
    (t₁ t₂ : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ∑ i : Fin n, tableauEntryContent t₁ i = ∑ i : Fin n, tableauEntryContent t₂ i := by
  rw [sum_tableauEntryContent_eq_contentSumS, sum_tableauEntryContent_eq_contentSumS]

/-- For the single-row partition $(4) \vdash 4$, $s_{(4)} = -6$. -/
theorem contentSumS_indiscrete_four : contentSumS (Nat.Partition.indiscrete 4) = -6 := by
  rw [contentSumS_eq_neg_totalContent, Nat.Partition.totalContent_indiscrete]
  decide

/-- Equivalent statement on `partition4`: $s_{(4)} = -6$. -/
theorem contentSumS_partition4 : contentSumS partition4 = -6 := by
  rw [partition4_eq_indiscrete, contentSumS_indiscrete_four]

/-- For the partition $(2, 2, 1) \vdash 5$, $s_{(2, 2, 1)} = 2$
($0 + (-1) + 1 + 0 + 2 = 2$). -/
theorem contentSumS_partition221 : contentSumS partition221 = 2 := by
  rw [contentSumS_def, cells_ofPartition_partition221]
  decide

/-- For `firstSYT221` of shape `(2, 2, 1)`, the fifth entry (`0`-indexed `4`, at cell `(2, 0)`) has
ordinate-minus-abscissa content $c(5) = 2 \ne 1$, and the total content sum satisfies
$s_{(2, 2, 1)} = 2 \ne 3$. -/
theorem firstSYT221_four_ne_one_and_contentSumS_partition221_ne_three :
    tableauEntryContent firstSYT221 4 ≠ 1 ∧ contentSumS partition221 ≠ 3 := by
  rw [firstSYT221_entry_contents.2.2.2.2, contentSumS_partition221]
  decide

/-- Every row summand $n_r (n_r - 2(r + 1) + 1)$ is an even integer. -/
theorem even_row_content_num (m r : ℕ) :
    (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1) := by
  have heq : (m : ℤ) * ((m : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1) =
      ((m : ℤ) ^ 2 - (m : ℤ)) - 2 * ((m : ℤ) * (r : ℤ)) := by push_cast; ring
  rw [heq]
  exact dvd_sub (Int.two_dvd_sq_sub_self (m : ℤ)) ⟨_, rfl⟩

/-- Doubled integer form of the row-length formula for $s_\lambda$:
$2 s_\lambda = -\sum_{r < k} n_r (n_r - 2(r + 1) + 1)$, where $(n_0, \dots, n_{k-1})$ is the
nonincreasingly sorted part list `lam.parts.sort (· ≥ ·)`. -/
theorem two_mul_contentSumS_eq_neg_sum_fin {n : ℕ} (lam : n.Partition) :
    2 * contentSumS lam =
      -∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℤ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℤ) - 2 * ((r.val + 1 : ℕ) : ℤ) + 1)) := by
  have h2 := (YoungDiagram.ofPartition lam).two_mul_contentSum_eq_sum_range le_rfl
  have hlen : (YoungDiagram.ofPartition lam).colLen 0 = (lam.parts.sort (· ≥ ·)).length := by
    rw [YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort]
  rw [contentSumS_eq_neg_totalContent, Nat.Partition.totalContent_def, mul_neg, h2, hlen,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrow : (YoungDiagram.ofPartition lam).rowLen r.val = (lam.parts.sort (· ≥ ·))[r] := by
    rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ r.isLt]
    rfl
  rw [hrow]
  push_cast
  ring

/-- Doubled `Finset.range` form of the row-length formula for $s_\lambda$. -/
theorem two_mul_contentSumS_eq_neg_sum_range {n : ℕ} (lam : n.Partition) :
    2 * contentSumS lam =
      -∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℤ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1)) := by
  rw [two_mul_contentSumS_eq_neg_sum_fin, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [List.getD_eq_getElem _ _ r.isLt]
  rfl

/-- **Row-length formula for $s_\lambda$ over $\mathbb{Z}$**:
$s_\lambda = -\sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$ with exact integer division on each row
summand. -/
theorem contentSumS_eq_neg_sum_fin_ediv {n : ℕ} (lam : n.Partition) :
    contentSumS lam =
      -∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℤ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℤ) - 2 * ((r.val + 1 : ℕ) : ℤ) + 1)) / 2 := by
  have hmul : (2 : ℤ) * contentSumS lam =
      (2 : ℤ) * (-∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℤ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℤ) - 2 * ((r.val + 1 : ℕ) : ℤ) + 1)) / 2) := by
    rw [mul_neg, Finset.mul_sum, two_mul_contentSumS_eq_neg_sum_fin]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (Int.mul_ediv_cancel' (even_row_content_num (lam.parts.sort (· ≥ ·))[r] r.val)).symm
  omega

/-- **Row-length formula for $s_\lambda$ over $\mathbb{Q}$ (`Fin`-indexed)**:
$(s_\lambda : \mathbb{Q}) = -\sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$. -/
theorem cast_rat_contentSumS_eq_neg_sum_fin {n : ℕ} (lam : n.Partition) :
    (contentSumS lam : ℚ) =
      -∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℚ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℚ) - 2 * ((r.val + 1 : ℕ) : ℚ) + 1)) / 2 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (two_mul_contentSumS_eq_neg_sum_fin lam)
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_sum] at h
  have hsum :
      (∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        ((((lam.parts.sort (· ≥ ·))[r] : ℤ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℤ) - 2 * ((r.val + 1 : ℕ) : ℤ) + 1) : ℤ) : ℚ)) =
      2 * ∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℚ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℚ) - 2 * ((r.val + 1 : ℕ) : ℚ) + 1)) / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one]
    ring
  linarith

/-- **Row-length formula for $s_\lambda$ over $\mathbb{Q}$ (`Finset.range` + `getD` form)**:
$(s_\lambda : \mathbb{Q}) = -\sum_{r=0}^{k-1} \frac{n_r (n_r - 2(r + 1) + 1)}{2}$. -/
theorem cast_rat_contentSumS_eq_neg_sum_getD {n : ℕ} (lam : n.Partition) :
    (contentSumS lam : ℚ) =
      -∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℚ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℚ) - 2 * ((r + 1 : ℕ) : ℚ) + 1)) / 2 := by
  rw [cast_rat_contentSumS_eq_neg_sum_fin, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [List.getD_eq_getElem _ _ r.isLt]
  rfl

/-- **Row-length formula for $s_\lambda$ over $\mathbb{R}$ (`Fin`-indexed)**:
$(s_\lambda : \mathbb{R}) = -\sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$. -/
theorem cast_real_contentSumS_eq_neg_sum_fin {n : ℕ} (lam : n.Partition) :
    (contentSumS lam : ℝ) =
      -∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℝ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℝ) - 2 * ((r.val + 1 : ℕ) : ℝ) + 1)) / 2 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (cast_rat_contentSumS_eq_neg_sum_fin lam)
  rw [Rat.cast_intCast, Rat.cast_neg, Rat.cast_sum] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

/-- **Row-length formula for $s_\lambda$ over $\mathbb{R}$ (`Finset.range` + `getD` form)**:
$(s_\lambda : \mathbb{R}) = -\sum_{r=0}^{k-1} \frac{n_r (n_r - 2(r + 1) + 1)}{2}$. -/
theorem cast_real_contentSumS_eq_neg_sum_getD {n : ℕ} (lam : n.Partition) :
    (contentSumS lam : ℝ) =
      -∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℝ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + 1)) / 2 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (cast_rat_contentSumS_eq_neg_sum_getD lam)
  rw [Rat.cast_intCast, Rat.cast_neg, Rat.cast_sum] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

/-- The partition $(3, 3) \vdash 6$. -/
def partition33 : (6 : ℕ).Partition :=
  mkPartitionOfList 6 [3, 3] (by decide) rfl

/-- The partition $(4, 1, 1) \vdash 6$. -/
def partition411 : (6 : ℕ).Partition :=
  mkPartitionOfList 6 [4, 1, 1] (by decide) rfl

/-- Sorted parts of `partition33` equal `[3, 3]`. -/
@[simp, grind =]
theorem sort_parts_partition33 : partition33.parts.sort (· ≥ ·) = [3, 3] :=
  sort_parts_mkPartitionOfList (n := 6) (l := [3, 3]) (by decide) rfl (by decide)

/-- Sorted parts of `partition411` equal `[4, 1, 1]`. -/
@[simp, grind =]
theorem sort_parts_partition411 : partition411.parts.sort (· ≥ ·) = [4, 1, 1] :=
  sort_parts_mkPartitionOfList (n := 6) (l := [4, 1, 1]) (by decide) rfl (by decide)

/-- `partition33` has $s_{(3, 3)} = -3$. -/
theorem contentSumS_partition33 : contentSumS partition33 = -3 := by
  have h := two_mul_contentSumS_eq_neg_sum_range partition33
  rw [sort_parts_partition33] at h
  have hrhs : (-∑ r ∈ Finset.range ([3, 3] : List ℕ).length,
      ((([3, 3] : List ℕ).getD r 0 : ℤ) *
        ((([3, 3] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = -6 := by decide
  rw [hrhs] at h
  omega

/-- `partition411` has $s_{(4, 1, 1)} = -3$. -/
theorem contentSumS_partition411 : contentSumS partition411 = -3 := by
  have h := two_mul_contentSumS_eq_neg_sum_range partition411
  rw [sort_parts_partition411] at h
  have hrhs : (-∑ r ∈ Finset.range ([4, 1, 1] : List ℕ).length,
      ((([4, 1, 1] : List ℕ).getD r 0 : ℤ) *
        ((([4, 1, 1] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = -6 := by decide
  rw [hrhs] at h
  omega

/-- **Non-injectivity witness for $s_\lambda$ at $n = 6$**: $(3, 3) \ne (4, 1, 1)$, yet
$s_{(3, 3)} = s_{(4, 1, 1)} = -3$. -/
theorem partition33_ne_partition411_and_contentSumS_eq :
    partition33 ≠ partition411 ∧
      contentSumS partition33 = -3 ∧
      contentSumS partition411 = -3 := by
  refine ⟨fun h ↦ ?_, contentSumS_partition33, contentSumS_partition411⟩
  have hs : partition33.parts.sort (· ≥ ·) = partition411.parts.sort (· ≥ ·) :=
    congrArg (fun p : (6 : ℕ).Partition ↦ p.parts.sort (· ≥ ·)) h
  rw [sort_parts_partition33, sort_parts_partition411] at hs
  simp at hs

/-- Standard Young tableau count $f_{(3, 3)} = 5$. -/
theorem sytCount_partition33 : sytCount partition33 = 5 := by
  have h := sytCount_mul_of_sort_two partition33 3 3 (by decide) rfl sort_parts_partition33
  have hfac6 : (6 : ℕ)! = 720 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  have hfac4 : ((3 + 1 : ℕ)! * (3 : ℕ)!) = 144 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  rw [hfac4, hfac6] at h
  omega

/-- Standard Young tableau count $f_{(4, 1, 1)} = 10$. -/
theorem sytCount_partition411 : sytCount partition411 = 10 := by
  have h := sytCount_mul_of_sort_three partition411 4 1 1 (by decide) (by decide) rfl
    sort_parts_partition411
  have hfac6 : (6 : ℕ)! = 720 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  have hfacL : ((4 + 2 : ℕ)! * (1 + 1 : ℕ)! * (1 : ℕ)!) = 1440 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  have hrhs : (720 : ℕ) * ((4 + 2 - (1 + 1)) * (4 + 2 - 1) * (1 + 1 - 1)) = 10 * 1440 := by
    decide
  rw [hfacL, hfac6, hrhs] at h
  exact Nat.mul_right_cancel (by decide : 0 < 1440) h

/-- **Conjugate partition part-counting formula** ($n'_{j+1} = \sum_{i : n_i \ge j + 1} 1$): the
$0$-indexed $j$-th sorted part of $\lambda'$ equals the number of parts of $\lambda$ that are at
least $j + 1$. -/
theorem conjugate_parts_sort_getD_eq_card_filter {n : ℕ} (lam : n.Partition) (j : ℕ) :
    (lam.conjugate.parts.sort (· ≥ ·)).getD j 0 = (lam.parts.filter (j + 1 ≤ ·)).card := by
  rw [← YoungDiagram.rowLen_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]
  congr 1

/-- Indexed-sum form of the conjugate part-counting formula over `lam.parts.sort (· ≥ ·)`. -/
theorem conjugate_parts_sort_getD_eq_card_filter_range {n : ℕ} (lam : n.Partition) (j : ℕ) :
    (lam.conjugate.parts.sort (· ≥ ·)).getD j 0 =
      ((Finset.range (lam.parts.sort (· ≥ ·)).length).filter fun i ↦
        j + 1 ≤ (lam.parts.sort (· ≥ ·)).getD i 0).card := by
  have h1 : (lam.parts.filter (j + 1 ≤ ·)).card =
      (((YoungDiagram.ofPartition lam).rowLens : Multiset ℕ).filter (j + 1 ≤ ·)).card := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hlen : (YoungDiagram.ofPartition lam).colLen 0 = (lam.parts.sort (· ≥ ·)).length := by
    rw [YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort]
  rw [conjugate_parts_sort_getD_eq_card_filter, h1, YoungDiagram.card_filter_coe_rowLens, hlen]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [YoungDiagram.rowLen_ofPartition]

/-- **Conjugate negation of $s_\lambda$**: $s_{\lambda'} = -s_\lambda$. -/
@[grind =]
theorem contentSumS_conjugate {n : ℕ} (lam : n.Partition) :
    contentSumS lam.conjugate = -contentSumS lam := by
  rw [contentSumS_eq_neg_totalContent, Nat.Partition.totalContent_conjugate,
    contentSumS_eq_neg_totalContent, neg_neg]

/-- **Negation identity $s_\lambda = -s_{\lambda'}$** under partition conjugation. -/
theorem contentSumS_eq_neg_contentSumS_conjugate {n : ℕ} (lam : n.Partition) :
    contentSumS lam = -contentSumS lam.conjugate := by
  rw [contentSumS_conjugate, neg_neg]

/-! ### 3. Regular Representation of $\mathfrak{S}_n$ and Irreducible Specht Decomposition -/

/-- The canonical permutation basis $\{e_\sigma\}_{\sigma \in \mathfrak{S}_n}$ of the complex group
algebra $\mathbb{C}[\mathfrak{S}_n]$. -/
noncomputable def permBasis (n : ℕ) :
    Module.Basis (Equiv.Perm (Fin n)) ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
  MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ

/-- Explicit definition of `permBasis`. -/
theorem permBasis_def (n : ℕ) :
    permBasis n = MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ :=
  (rfl)

/-- Basis vector `permBasis n σ` is `MonoidAlgebra.single σ 1`. -/
@[simp, grind =]
theorem permBasis_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permBasis n σ = MonoidAlgebra.single σ 1 := by
  rw [permBasis_def, MonoidAlgebra.basis_apply]

/-- Coordinates in `permBasis n` read off the group-algebra coefficients `x.coeff σ`. -/
@[simp, grind =]
theorem permBasis_repr_apply {n : ℕ} (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    (permBasis n).repr x σ = x.coeff σ := by
  rw [permBasis_def, MonoidAlgebra.basis_repr]

/-- General left-regular action formula $\rho(g)(e_h) = e_{gh}$ on group-algebra basis elements over
any commutative semiring `k` and group `G`. -/
@[grind =]
theorem leftRegular_apply_single {k G : Type*} [CommSemiring k] [Group G] (g h : G) :
    Representation.leftRegular k G g (MonoidAlgebra.single h 1) = MonoidAlgebra.single (g * h) 1 :=
  Representation.ofMulAction_single g h 1

/-- Left-regular representation action $\rho(g)(e_h) = e_{gh}$ on `permBasis n` for
$g, h \in \mathfrak{S}_n$. -/
@[grind =]
theorem leftRegular_apply_permBasis {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    Representation.leftRegular ℂ (Equiv.Perm (Fin n)) g (permBasis n h) = permBasis n (g * h) := by
  rw [permBasis_apply, leftRegular_apply_single, permBasis_apply]

private theorem character_leftRegular {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    (Representation.leftRegular k G).character g = if g = 1 then (Fintype.card G : k) else 0 := by
  have hmul :
      Representation.leftRegular k G g = LinearMap.mulLeft k (MonoidAlgebra.single g 1) := by
    ext h
    simp [LinearMap.mulLeft_apply]
  rw [Representation.character, hmul, MonoidAlgebra.trace_mulLeft, Nat.card_eq_fintype_card,
    MonoidAlgebra.coeff_single]
  split_ifs with hg
  · subst hg; simp
  · have hne : (1 : G) ≠ g := Ne.symm hg
    simp [Finsupp.single_eq_of_ne hne]

private theorem character_leftRegular_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).character σ =
      if σ = 1 then (n ! : ℂ) else 0 := by
  classical
  rw [character_leftRegular σ, Fintype.card_perm, Fintype.card_fin]

private noncomputable def directSumCurriedEquiv {k G ι : Type*} [Semiring k] [Monoid G]
    {κ : ι → Type*} {V : ∀ i, κ i → Type*}
    [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module k (V i j)]
    (ρ : ∀ i j, Representation k G (V i j)) :
    (Representation.directSum fun p : Σ i, κ i ↦ ρ p.1 p.2).Equiv
      (Representation.directSum fun i ↦ Representation.directSum fun j ↦ ρ i j) := by
  classical
  refine Representation.Equiv.mk (DirectSum.sigmaLcurryEquiv k) fun g ↦ ?_
  refine DirectSum.linearMap_ext k fun p ↦ LinearMap.ext fun v ↦ ?_
  have hcurry : ∀ (x : Σ i, κ i) (w : V x.1 x.2),
      DirectSum.sigmaLcurryEquiv k (δ := V)
        (DirectSum.lof k (Σ i, κ i) (fun z ↦ V z.1 z.2) x w) =
      DirectSum.lof k ι _ x.1 (DirectSum.lof k (κ x.1) (fun j ↦ V x.1 j) x.2 w) :=
    fun x w ↦ DirectSum.sigmaCurry_of (δ := V) x w
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Representation.directSum_apply, DirectSum.lmap_lof, hcurry]

private noncomputable def directSumCongrIndexEquiv {k G ι κ : Type*} [Semiring k] [Monoid G]
    {W : Type*} [AddCommMonoid W] [Module k W] (e : ι ≃ κ) (ρ : Representation k G W) :
    (Representation.directSum fun _ : ι ↦ ρ).Equiv
      (Representation.directSum fun _ : κ ↦ ρ) := by
  classical
  refine Representation.Equiv.mk (DirectSum.lequivCongrLeft k e) fun g ↦ ?_
  refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun w ↦ ?_
  have hlof : ∀ v : W,
      DirectSum.lequivCongrLeft k e (DirectSum.lof k ι (fun _ ↦ W) i v) =
        DirectSum.lof k κ (fun _ ↦ W) (e i) v := fun v ↦
    DirectSum.lequivCongrLeft_lof k (M := fun _ ↦ W) (e.symm_apply_apply i).symm v v rfl
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Representation.directSum_apply, DirectSum.lmap_lof, hlof]

/-- **Irreducible Specht decomposition of the regular representation $\mathbb{C}[\mathfrak{S}_n]$**:
explicit $\mathfrak{S}_n$-equivariant isomorphism
$$\mathbb{C}[\mathfrak{S}_n] \simeq \bigoplus_{\lambda \vdash n}
  \bigoplus_{j \in \mathrm{Fin}(\dim_{\mathbb{C}} V_\lambda)} V_\lambda.$$ -/
noncomputable def leftRegularSpechtDecompEquiv (n : ℕ) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).Equiv
      (Representation.directSum fun lam : n.Partition ↦
        Representation.directSum fun _ : Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ lam)) ↦
          (TauCeti.spechtModuleℂ lam).ρ) := by
  classical
  have hchar :
      (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).character =
        (Representation.directSum fun p :
            Σ lam : n.Partition, Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ lam)) ↦
          (TauCeti.spechtModuleℂ p.1).ρ).character := by
    funext σ
    rw [character_leftRegular_perm, Representation.char_directSum, Fintype.sum_sigma]
    have hcol := congrArg (Int.cast : ℤ → ℂ) (TauCeti.sum_finrank_spechtModule_mul_spechtChar σ)
    rw [Int.cast_sum, apply_ite (Int.cast : ℤ → ℂ), Int.cast_natCast, Int.cast_zero] at hcol
    rw [← hcol]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hsum :
        (∑ y : Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ lam)),
          Representation.character
            (TauCeti.spechtModuleℂ
              (Sigma.mk (β := fun μ ↦ Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ μ)))
                lam y).1).ρ σ) =
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) *
          Representation.character (TauCeti.spechtModuleℂ lam).ρ σ := by
      simpa only [nsmul_eq_mul] using
        Fin.sum_const (Module.finrank ℂ (TauCeti.spechtModuleℂ lam))
          (Representation.character (TauCeti.spechtModuleℂ lam).ρ σ)
    rw [hsum, FDRep.character_ρ, Int.cast_mul, Int.cast_natCast, TauCeti.finrank_spechtModuleℂ,
      TauCeti.character_spechtModuleℂ_intCast]
  have hne : Nonempty
      ((Representation.leftRegular ℂ (Equiv.Perm (Fin n))).Equiv
        (Representation.directSum fun p :
            Σ lam : n.Partition, Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ lam)) ↦
          (TauCeti.spechtModuleℂ p.1).ρ)) :=
    Representation.nonempty_equiv_of_character_eq _ _ hchar
  exact hne.some.trans
    (directSumCurriedEquiv fun lam (_ : Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ lam))) ↦
      (TauCeti.spechtModuleℂ lam).ρ)

/-- Companion `sytCount`-indexed Specht decomposition of the regular representation:
$$\mathbb{C}[\mathfrak{S}_n] \simeq \bigoplus_{\lambda \vdash n}
  \bigoplus_{j \in \mathrm{Fin}(f_\lambda)} V_\lambda.$$ -/
noncomputable def leftRegularSpechtDecompEquivSytCount (n : ℕ) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).Equiv
      (Representation.directSum fun lam : n.Partition ↦
        Representation.directSum fun _ : Fin (sytCount lam) ↦
          (TauCeti.spechtModuleℂ lam).ρ) := by
  refine (leftRegularSpechtDecompEquiv n).trans ?_
  classical
  let eLam (lam : n.Partition) :=
    directSumCongrIndexEquiv (finCongr (finrank_spechtModuleℂ_eq_sytCount lam))
      (TauCeti.spechtModuleℂ lam).ρ
  refine Representation.Equiv.mk (DirectSum.congrLinearEquiv fun lam ↦ (eLam lam).toLinearEquiv)
    fun g ↦ ?_
  refine DirectSum.linearMap_ext ℂ fun lam ↦ LinearMap.ext fun x ↦ ?_
  have hint := LinearMap.congr_fun ((eLam lam).isIntertwining' g) x
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Representation.directSum_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    using congrArg
      (DirectSum.lof ℂ n.Partition
        (fun i ↦ ⨁ _ : Fin (sytCount i), (TauCeti.spechtModuleℂ i).V) lam) hint

/-- Conjugate-partition reindexed Specht decomposition of the regular representation:
$$\mathbb{C}[\mathfrak{S}_n] \simeq \bigoplus_{\lambda \vdash n}
  \bigoplus_{j \in \mathrm{Fin}(f_\lambda)} V_{\lambda'},$$
realizing each partition's summands via the conjugate Specht module $V_{\lambda'}$ (whose dimension
is $f_{\lambda'} = f_\lambda$). -/
noncomputable def leftRegularSpechtDecompEquivConjugate (n : ℕ) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).Equiv
      (Representation.directSum fun lam : n.Partition ↦
        Representation.directSum fun _ : Fin (sytCount lam) ↦
          (TauCeti.spechtModuleℂ lam.conjugate).ρ) := by
  classical
  have hchar :
      (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).character =
        (Representation.directSum fun p : Σ lam : n.Partition, Fin (sytCount lam) ↦
          (TauCeti.spechtModuleℂ p.1.conjugate).ρ).character := by
    funext σ
    rw [character_leftRegular_perm, Representation.char_directSum, Fintype.sum_sigma]
    have hcol := congrArg (Int.cast : ℤ → ℂ) (TauCeti.sum_finrank_spechtModule_mul_spechtChar σ)
    rw [Int.cast_sum, apply_ite (Int.cast : ℤ → ℂ), Int.cast_natCast, Int.cast_zero] at hcol
    rw [← hcol]
    let ec : n.Partition ≃ n.Partition :=
      { toFun := Nat.Partition.conjugate
        invFun := Nat.Partition.conjugate
        left_inv := Nat.Partition.conjugate_conjugate
        right_inv := Nat.Partition.conjugate_conjugate }
    refine Fintype.sum_equiv ec _ _ fun μ ↦ ?_
    have hec : ec μ = μ.conjugate := rfl
    have hsum :
        (∑ y : Fin (sytCount (ec μ)),
          Representation.character
            (TauCeti.spechtModuleℂ
              (Sigma.mk (β := fun ν ↦ Fin (sytCount ν)) (ec μ) y).1.conjugate).ρ σ) =
        (sytCount (ec μ) : ℂ) *
          Representation.character (TauCeti.spechtModuleℂ (ec μ).conjugate).ρ σ := by
      simpa only [nsmul_eq_mul] using
        Fin.sum_const (sytCount (ec μ))
          (Representation.character (TauCeti.spechtModuleℂ (ec μ).conjugate).ρ σ)
    rw [hsum, FDRep.character_ρ, hec, Nat.Partition.conjugate_conjugate, sytCount_conjugate,
      Int.cast_mul, Int.cast_natCast, ← finrank_spechtModule_eq_sytCount,
      TauCeti.character_spechtModuleℂ_intCast]
  have hne : Nonempty
      ((Representation.leftRegular ℂ (Equiv.Perm (Fin n))).Equiv
        (Representation.directSum fun p : Σ lam : n.Partition, Fin (sytCount lam) ↦
          (TauCeti.spechtModuleℂ p.1.conjugate).ρ)) :=
    Representation.nonempty_equiv_of_character_eq _ _ hchar
  exact hne.some.trans
    (directSumCurriedEquiv fun lam (_ : Fin (sytCount lam)) ↦
      (TauCeti.spechtModuleℂ lam.conjugate).ρ)

end Papers.arxiv_2407_14948
