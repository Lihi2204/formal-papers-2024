module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Kravchuk, "Constructing segments of
   quadratic length in $Spec(T_n)$ through segments of linear length", arXiv:2404.00410,
   https://arxiv.org/abs/2404.00410v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition
import PaperLib.Combinatorics.Young.Abacus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Eigenvalues and Block Identities for Transposition Graphs

This module develops the partition-level eigenvalue machinery for the transposition graph
$T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$ on top of
`PaperLib.Combinatorics.SpectralGraph.CayleySpectrum` and
`PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition`:

1. **First part and sorted-list partition constructors**: `firstPart` extracts the largest part
   $\lambda_1$ of a partition $\lambda \vdash n$ (with `firstPart pi.conjugate = pi.parts.card`
   and `firstPart pi ≤ B ↔ ∀ x ∈ pi.parts, x ≤ B`), while `partitionOfList` and
   `partitionOfListCast` construct `Nat.Partition` instances from decreasingly sorted lists of
   positive integers.
2. **Closed eigenvalue formula and conjugation anti-symmetry**: `doubleEigenFrom` and `listEigen`
   evaluate $\lambda(p) = \frac{1}{2}\sum_{j=1}^k n_j(n_j - 2j + 1)$ directly on part lists,
   matching `Nat.Partition.totalContent` (`two_mul_totalContent_eq_doubleEigenFrom`,
   `transp_eigen_eq`, `totalContent_eq_listEigen`) and negating under conjugation
   (`conj_eigen_eq`).
3. **Top-row prepending and $(2 \times t_2, 1 \times t_1)$ block formulas**: `consPart` prepends a
   largest part $n_1$ (`listEigen_cons`, `totalContent_consPart`, `mem_spectrum_of_consPart`), and
   appending repeated $2$-blocks and $1$-blocks satisfies exact polynomial identities
   (`listEigen_append_replicate_two_one`, `totalContent_append_replicate_two_one`,
   `listEigen_append_replicate_one`, `totalContent_append_replicate_one`), packaged into the
   bounded-part partition existence helpers `exists_partition_of_blocks` and
   `exists_partition_of_append_one`.

## Main declarations

- `Papers.arxiv_2404_00410.firstPart`, `Papers.arxiv_2404_00410.firstPart_def`,
  `Papers.arxiv_2404_00410.firstPart_conjugate`,
  `Papers.arxiv_2404_00410.firstPart_le_iff_forall_mem`: largest part of a partition and its
  conjugate dual.
- `Papers.arxiv_2404_00410.doubleEigenFrom`, `Papers.arxiv_2404_00410.listEigen`: recursive
  integer doubled eigenvalue sum and rational eigenvalue evaluation on lists.
- `Papers.arxiv_2404_00410.partitionOfList`, `Papers.arxiv_2404_00410.partitionOfListCast`,
  `Papers.arxiv_2404_00410.parts_partitionOfListCast`,
  `Papers.arxiv_2404_00410.sort_parts_partitionOfListCast`,
  `Papers.arxiv_2404_00410.firstPart_partitionOfListCast_cons`,
  `Papers.arxiv_2404_00410.firstPart_conjugate_partitionOfListCast`: partition constructors from
  decreasingly sorted positive lists.
- `Papers.arxiv_2404_00410.two_mul_totalContent_eq_doubleEigenFrom`,
  `Papers.arxiv_2404_00410.transp_eigen_eq`,
  `Papers.arxiv_2404_00410.totalContent_eq_listEigen`,
  `Papers.arxiv_2404_00410.totalContent_partitionOfListCast`,
  `Papers.arxiv_2404_00410.totalContent_partitionOfListCast_mem_spectrum`,
  `Papers.arxiv_2404_00410.conj_eigen_eq`: closed transposition eigenvalue formula, spectral
  membership, and conjugation anti-symmetry.
- `Papers.arxiv_2404_00410.consPart`, `Papers.arxiv_2404_00410.listEigen_cons`,
  `Papers.arxiv_2404_00410.totalContent_consPart`,
  `Papers.arxiv_2404_00410.mem_spectrum_of_consPart`: top-row prepending and eigenvalue
  recurrence.
- `Papers.arxiv_2404_00410.listEigen_append_replicate_two_one`,
  `Papers.arxiv_2404_00410.totalContent_append_replicate_two_one`,
  `Papers.arxiv_2404_00410.listEigen_append_replicate_one`,
  `Papers.arxiv_2404_00410.totalContent_append_replicate_one`,
  `Papers.arxiv_2404_00410.sortedGE_append_replicate_two_one`,
  `Papers.arxiv_2404_00410.exists_partition_of_blocks`,
  `Papers.arxiv_2404_00410.exists_partition_of_append_one`: block eigenvalue identities and
  bounded-part partition existence criteria.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.00410v1`):
- Equation `(\ref{transp_eigen})` (Section 1): `two_mul_totalContent_eq_doubleEigenFrom`,
  `transp_eigen_eq`, `totalContent_eq_listEigen`, `totalContent_partitionOfListCast`,
  `totalContent_partitionOfListCast_mem_spectrum`.
- Equation `(\ref{conj_eigen})` (Section 1): `conj_eigen_eq`.
- Lemma  (Section 3): `consPart`, `listEigen_cons`,
  `totalContent_consPart`, `mem_spectrum_of_consPart`.
- Lemma  (Section 4): `listEigen_append_replicate_two_one`,
  `totalContent_append_replicate_two_one`.
- Corollary  (Section 4): `listEigen_append_replicate_one`,
  `totalContent_append_replicate_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00410

open scoped BigOperators

/-! ### First part of an integer partition -/

/-- The largest part (first row length) of an integer partition `pi` of `n` (with `0` for `n = 0`).
-/
def firstPart {n : ℕ} (pi : Nat.Partition n) : ℕ :=
  (YoungDiagram.ofPartition pi).rowLen 0

/-- Definitional formula for `firstPart`. -/
theorem firstPart_def {n : ℕ} (pi : Nat.Partition n) :
    firstPart pi = (YoungDiagram.ofPartition pi).rowLen 0 := rfl

/-- The largest part of the conjugate partition `pi.conjugate` equals the number of parts of `pi`.
-/
@[simp, grind =]
theorem firstPart_conjugate {n : ℕ} (pi : Nat.Partition n) :
    firstPart pi.conjugate = pi.parts.card := by
  rw [firstPart_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_zero_ofPartition]

/-- `firstPart pi ≤ B` holds if and only if every part `x ∈ pi.parts` satisfies `x ≤ B`. -/
theorem firstPart_le_iff_forall_mem {n : ℕ} (pi : Nat.Partition n) (B : ℕ) :
    firstPart pi ≤ B ↔ ∀ x ∈ pi.parts, x ≤ B := by
  rw [firstPart_def, YoungDiagram.rowLen_ofPartition]
  constructor
  · intro h x hx
    have hx' : x ∈ pi.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx'
    have hpair : (pi.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      Multiset.pairwise_sort pi.parts (· ≥ ·)
    have hget0 : (pi.parts.sort (· ≥ ·)).getD 0 0 = (pi.parts.sort (· ≥ ·))[0] :=
      List.getD_eq_getElem _ _ (by omega)
    rw [hget0] at h
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact h
    · exact (List.pairwise_iff_getElem.mp hpair 0 i (by omega) hi hipos).trans h
  · intro h
    rcases Nat.eq_zero_or_pos (pi.parts.sort (· ≥ ·)).length with hlen | hlen
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le B
    · rw [List.getD_eq_getElem _ _ hlen]
      exact h _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen))

/-! ### Recursive doubled eigenvalue sum and list eigenvalue -/

/-- Twice the shifted transposition eigenvalue sum starting at 0-based row index `k` for a list of
part sizes: $\sum_{i \ge 0} a_i (a_i - 2(k + i) - 1)$. -/
def doubleEigenFrom : ℕ → List ℕ → ℤ
  | _, [] => 0
  | k, a :: t => (a : ℤ) * ((a : ℤ) - 2 * (k : ℤ) - 1) + doubleEigenFrom (k + 1) t

/-- Unfolding `doubleEigenFrom` on the empty list. -/
@[simp, grind =]
theorem doubleEigenFrom_nil (k : ℕ) : doubleEigenFrom k [] = 0 := rfl

/-- Unfolding `doubleEigenFrom` on a cons list `a :: t`. -/
@[simp, grind =]
theorem doubleEigenFrom_cons (k a : ℕ) (t : List ℕ) :
    doubleEigenFrom k (a :: t) =
      (a : ℤ) * ((a : ℤ) - 2 * (k : ℤ) - 1) + doubleEigenFrom (k + 1) t := rfl

/-- The transposition graph eigenvalue formula evaluated on a list `l` of part sizes:
$\frac{1}{2} \sum_{j=0}^{|l|-1} l_j (l_j - 2j - 1)$. -/
def listEigen (l : List ℕ) : ℚ :=
  (doubleEigenFrom 0 l : ℚ) / 2

/-- Definitional formula for `listEigen`. -/
@[simp, grind =]
theorem listEigen_def (l : List ℕ) : listEigen l = (doubleEigenFrom 0 l : ℚ) / 2 := rfl

/-- Evaluation of `listEigen` on the empty list. -/
theorem listEigen_nil : listEigen [] = 0 := by
  simp

/-! ### Constructing integer partitions from decreasingly sorted positive lists -/

/-- Construct a partition of `l.sum` from a decreasingly sorted list `l` of positive integers. -/
def partitionOfList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) :
    Nat.Partition l.sum :=
  Nat.Partition.ofSums l.sum
    (((l.mergeSort (· ≥ ·) : List ℕ) : Multiset ℕ).filter (· ≠ 0))
    (by
      rw [List.mergeSort_eq_self _ hsort.pairwise,
        Multiset.filter_eq_self.mpr (fun x hx ↦ (hpos x hx).ne'), Multiset.sum_coe])

/-- The multiset of parts of `partitionOfList l hpos hsort` is `l`. -/
@[simp, grind =]
theorem parts_partitionOfList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) :
    (partitionOfList l hpos hsort).parts = (l : Multiset ℕ) := by
  have hfilt : (l : Multiset ℕ).filter (· ≠ 0) = (l : Multiset ℕ) :=
    Multiset.filter_eq_self.mpr fun x hx ↦ (hpos x hx).ne'
  rw [partitionOfList, Nat.Partition.ofSums_parts, List.mergeSort_eq_self _ hsort.pairwise,
    hfilt, hfilt]

/-- Construct a partition of `n` from a decreasingly sorted list `l` of positive integers whose sum
equals `n`. -/
def partitionOfListCast (l : List ℕ) {n : ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE)
    (hsum : l.sum = n) : Nat.Partition n :=
  Nat.Partition.ofSums n
    (((l.mergeSort (· ≥ ·) : List ℕ) : Multiset ℕ).filter (· ≠ 0))
    (by
      rw [List.mergeSort_eq_self _ hsort.pairwise,
        Multiset.filter_eq_self.mpr (fun x hx ↦ (hpos x hx).ne'), Multiset.sum_coe, hsum])

/-- The multiset of parts of `partitionOfListCast l hpos hsort hsum` is `l`. -/
@[simp, grind =]
theorem parts_partitionOfListCast (l : List ℕ) {n : ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = n) :
    (partitionOfListCast l hpos hsort hsum).parts = (l : Multiset ℕ) := by
  have hfilt : (l : Multiset ℕ).filter (· ≠ 0) = (l : Multiset ℕ) :=
    Multiset.filter_eq_self.mpr fun x hx ↦ (hpos x hx).ne'
  rw [partitionOfListCast, Nat.Partition.ofSums_parts, List.mergeSort_eq_self _ hsort.pairwise,
    hfilt, hfilt]

/-- Sorting the parts of `partitionOfListCast l hpos hsort hsum` in descending order recovers `l`.
-/
@[grind =]
theorem sort_parts_partitionOfListCast (l : List ℕ) {n : ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = n) :
    (partitionOfListCast l hpos hsort hsum).parts.sort (· ≥ ·) = l := by
  rw [parts_partitionOfListCast, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hsort.pairwise

/-- The first part of `partitionOfListCast l hpos hsort hsum` is `l.headD 0`. -/
theorem firstPart_partitionOfListCast (l : List ℕ) {n : ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = n) :
    firstPart (partitionOfListCast l hpos hsort hsum) = l.headD 0 := by
  rw [firstPart_def, YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfListCast]
  rcases l with _ | ⟨a, t⟩ <;> rfl

/-- The first part of `partitionOfListCast (a :: t) hpos hsort hsum` is `a`. -/
@[simp, grind =]
theorem firstPart_partitionOfListCast_cons (a : ℕ) (t : List ℕ) {n : ℕ}
    (hpos : ∀ x ∈ a :: t, 0 < x) (hsort : (a :: t).SortedGE) (hsum : (a :: t).sum = n) :
    firstPart (partitionOfListCast (a :: t) hpos hsort hsum) = a :=
  firstPart_partitionOfListCast (a :: t) hpos hsort hsum

/-- The first part of the conjugate of `partitionOfListCast l hpos hsort hsum` equals `l.length`.
-/
@[grind =]
theorem firstPart_conjugate_partitionOfListCast (l : List ℕ) {n : ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) (hsum : l.sum = n) :
    firstPart (partitionOfListCast l hpos hsort hsum).conjugate = l.length := by
  rw [firstPart_conjugate, parts_partitionOfListCast, Multiset.coe_card]

/-! ### Closed transposition eigenvalue formula and conjugation anti-symmetry -/

private lemma doubleEigenFrom_eq_sum_fin :
    ∀ (k : ℕ) (l : List ℕ),
      doubleEigenFrom k l =
        ∑ i : Fin l.length,
          (l[i.1] : ℤ) * ((l[i.1] : ℤ) - 2 * ((k + i.1 : ℕ) : ℤ) - 1)
  | _, [] => by simp
  | k, a :: t => by
    have hsucc := Fin.sum_univ_succ fun i : Fin (t.length + 1) ↦
      ((a :: t)[i.1] : ℤ) * (((a :: t)[i.1] : ℤ) - 2 * ((k + i.1 : ℕ) : ℤ) - 1)
    change _ = ∑ i : Fin (t.length + 1),
      ((a :: t)[i.1] : ℤ) * (((a :: t)[i.1] : ℤ) - 2 * ((k + i.1 : ℕ) : ℤ) - 1)
    rw [doubleEigenFrom_cons, doubleEigenFrom_eq_sum_fin (k + 1) t, hsucc]
    simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Twice the total cell content of `pi : Nat.Partition n` equals `doubleEigenFrom 0` evaluated on
its descendingly sorted parts. -/
theorem two_mul_totalContent_eq_doubleEigenFrom {n : ℕ} (pi : Nat.Partition n) :
    2 * pi.totalContent = doubleEigenFrom 0 (pi.parts.sort (· ≥ ·)) := by
  rw [Nat.Partition.totalContent_def]
  set μ := YoungDiagram.ofPartition pi
  set l := pi.parts.sort (· ≥ ·)
  have hN : μ.colLen 0 ≤ l.length := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    exact (Multiset.length_sort _).symm.le
  rw [YoungDiagram.two_mul_contentSum_eq_sum_range hN,
    ← Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℤ))) l.length,
    doubleEigenFrom_eq_sum_fin 0 l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : μ.rowLen j = l[j.1] := by
    rw [YoungDiagram.rowLen_ofPartition pi j, List.getD_eq_getElem _ _ j.isLt]
  rw [hrow, Nat.zero_add]
  ring

/-- The rational total content `(pi.totalContent : ℚ)` equals `listEigen` evaluated on the
descendingly sorted parts of `pi`. -/
theorem totalContent_eq_listEigen {n : ℕ} (pi : Nat.Partition n) :
    (pi.totalContent : ℚ) = listEigen (pi.parts.sort (· ≥ ·)) := by
  rw [listEigen_def]
  have h2 : (2 : ℚ) * (pi.totalContent : ℚ) =
      (doubleEigenFrom 0 (pi.parts.sort (· ≥ ·)) : ℚ) := by
    exact_mod_cast two_mul_totalContent_eq_doubleEigenFrom pi
  linarith

/-- Closed transposition eigenvalue formula for a partition `pi` of `n` with descendingly sorted
parts $(n_1, \dots, n_k)$:
$$\lambda(p) = \sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}.$$ -/
theorem transp_eigen_eq {n : ℕ} (pi : Nat.Partition n) :
    (pi.totalContent : ℚ) =
      ∑ j : Fin (pi.parts.sort (· ≥ ·)).length,
        ((pi.parts.sort (· ≥ ·))[j] : ℚ) *
          (((pi.parts.sort (· ≥ ·))[j] : ℚ) - 2 * ((j : ℕ) + 1 : ℚ) + 1) / 2 := by
  rw [totalContent_eq_listEigen, listEigen_def, doubleEigenFrom_eq_sum_fin]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.getElem_fin]
  ring

/-- The rational total content of `partitionOfListCast l hpos hsort hsum` equals `listEigen l`. -/
theorem totalContent_partitionOfListCast (l : List ℕ) {n : ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = n) :
    ((partitionOfListCast l hpos hsort hsum).totalContent : ℚ) = listEigen l := by
  rw [totalContent_eq_listEigen, sort_parts_partitionOfListCast]

/-- For any decreasingly sorted list `l` of positive integers summing to `n`, `(listEigen l : ℝ)`
belongs to the adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem totalContent_partitionOfListCast_mem_spectrum (l : List ℕ) {n : ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) (hsum : l.sum = n) :
    (listEigen l : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  have hmem := SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n
    (partitionOfListCast l hpos hsort hsum)
  have hcast : ((partitionOfListCast l hpos hsort hsum).totalContent : ℝ) = (listEigen l : ℝ) := by
    rw [← totalContent_partitionOfListCast l hpos hsort hsum, Rat.cast_intCast]
  rwa [hcast] at hmem

/-- Conjugating a partition negates its transposition eigenvalue:
$\lambda(p') = -\lambda(p)$. -/
theorem conj_eigen_eq {n : ℕ} (pi : Nat.Partition n) :
    pi.conjugate.totalContent = -pi.totalContent :=
  pi.totalContent_conjugate

/-! ### Top-row prepending and eigenvalue recurrence -/

/-- Prepend a largest part `n₁` (`0 < n₁`, `firstPart pi₁ ≤ n₁`) to a partition `pi₁` of `m` to
obtain a partition of `n₁ + m`. -/
def consPart {m : ℕ} (n₁ : ℕ) (hn₁ : 0 < n₁) (pi₁ : Nat.Partition m)
    (hle : firstPart pi₁ ≤ n₁) : Nat.Partition (n₁ + m) :=
  partitionOfListCast (n₁ :: pi₁.parts.sort (· ≥ ·))
    (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hn₁
      · exact pi₁.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
    (List.sortedGE_cons.mpr
      ⟨fun b hb ↦ (firstPart_le_iff_forall_mem pi₁ n₁).mp hle b
        ((Multiset.mem_sort (· ≥ ·)).mp hb),
       (Multiset.pairwise_sort pi₁.parts (· ≥ ·)).sortedGE⟩)
    (by rw [List.sum_cons, Nat.Partition.sum_sort_parts])

/-- The descendingly sorted parts of `consPart n₁ hn₁ pi₁ hle` equal
`n₁ :: pi₁.parts.sort (· ≥ ·)`. -/
@[simp, grind =]
theorem sort_parts_consPart {m : ℕ} (n₁ : ℕ) (hn₁ : 0 < n₁) (pi₁ : Nat.Partition m)
    (hle : firstPart pi₁ ≤ n₁) :
    (consPart n₁ hn₁ pi₁ hle).parts.sort (· ≥ ·) = n₁ :: pi₁.parts.sort (· ≥ ·) :=
  sort_parts_partitionOfListCast _ _ _ _

/-- The first part of `consPart n₁ hn₁ pi₁ hle` equals `n₁`. -/
@[simp, grind =]
theorem firstPart_consPart {m : ℕ} (n₁ : ℕ) (hn₁ : 0 < n₁) (pi₁ : Nat.Partition m)
    (hle : firstPart pi₁ ≤ n₁) :
    firstPart (consPart n₁ hn₁ pi₁ hle) = n₁ :=
  firstPart_partitionOfListCast_cons _ _ _ _ _

/-- The first part of the conjugate of `consPart n₁ hn₁ pi₁ hle` equals `pi₁.parts.card + 1`. -/
@[grind =]
theorem firstPart_conjugate_consPart {m : ℕ} (n₁ : ℕ) (hn₁ : 0 < n₁) (pi₁ : Nat.Partition m)
    (hle : firstPart pi₁ ≤ n₁) :
    firstPart (consPart n₁ hn₁ pi₁ hle).conjugate = pi₁.parts.card + 1 := by
  rw [consPart, firstPart_conjugate_partitionOfListCast, List.length_cons, Multiset.length_sort]

private lemma doubleEigenFrom_succ :
    ∀ (k : ℕ) (p : List ℕ),
      doubleEigenFrom (k + 1) p = doubleEigenFrom k p - 2 * (p.sum : ℤ)
  | _, [] => by simp
  | k, a :: t => by
    rw [doubleEigenFrom_cons, doubleEigenFrom_succ (k + 1) t, doubleEigenFrom_cons, List.sum_cons]
    push_cast
    ring

/-- List eigenvalue recurrence for prepending a part `n₁` to a list `p₁`:
$$\lambda(n_1, p_1) = \binom{n_1}{2} + \lambda(p_1) - \sum_{x \in p_1} x.$$ -/
theorem listEigen_cons (n₁ : ℕ) (p₁ : List ℕ) :
    listEigen (n₁ :: p₁) = (n₁.choose 2 : ℚ) + listEigen p₁ - (p₁.sum : ℚ) := by
  rw [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_succ 0 p₁, listEigen_def,
    Nat.cast_choose_two]
  push_cast
  simp only [List.map_map, Function.comp_def, Int.cast_natCast]
  ring

/-- Total content recurrence for prepending a largest part `n₁` to a partition `pi₁` of `m`:
$$\kappa(n_1, \pi_1) = \binom{n_1}{2} + \kappa(\pi_1) - m.$$ -/
theorem totalContent_consPart {m : ℕ} (n₁ : ℕ) (hn₁ : 0 < n₁) (pi₁ : Nat.Partition m)
    (hle : firstPart pi₁ ≤ n₁) :
    (consPart n₁ hn₁ pi₁ hle).totalContent = (n₁.choose 2 : ℤ) + pi₁.totalContent - (m : ℤ) := by
  refine Int.cast_injective (α := ℚ) ?_
  have hpi₁ : (pi₁.totalContent : ℚ) = listEigen (pi₁.parts.sort (· ≥ ·)) :=
    totalContent_eq_listEigen pi₁
  rw [totalContent_eq_listEigen, sort_parts_consPart, listEigen_cons,
    Nat.Partition.sum_sort_parts, ← hpi₁]
  push_cast
  ring

/-- Spectral membership for `consPart`: when `n₁ + m = n` and `firstPart pi₁ ≤ n₁`, the integer
$\binom{n_1}{2} + \kappa(\pi_1) - m$ lies in the spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem mem_spectrum_of_consPart {m n : ℕ} (n₁ : ℕ) (hn₁ : 0 < n₁) (pi₁ : Nat.Partition m)
    (hle : firstPart pi₁ ≤ n₁) (hsum : n₁ + m = n) :
    (((n₁.choose 2 : ℤ) + pi₁.totalContent - (m : ℤ) : ℤ) : ℝ) ∈
      (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  subst hsum
  rw [← totalContent_consPart n₁ hn₁ pi₁ hle]
  exact SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph (n₁ + m)
    (consPart n₁ hn₁ pi₁ hle)

/-! ### Block identities for appended 2-parts and 1-parts -/

private lemma doubleEigenFrom_append (k : ℕ) :
    ∀ (l₁ l₂ : List ℕ),
      doubleEigenFrom k (l₁ ++ l₂) =
        doubleEigenFrom k l₁ + doubleEigenFrom (k + l₁.length) l₂
  | [], l₂ => by simp
  | a :: t, l₂ => by
    rw [List.cons_append, doubleEigenFrom_cons, doubleEigenFrom_append (k + 1) t l₂,
      doubleEigenFrom_cons, List.length_cons]
    ring_nf

private lemma doubleEigenFrom_replicate_two (k t : ℕ) :
    doubleEigenFrom k (List.replicate t 2) =
      4 * (t : ℤ) - 4 * (k : ℤ) * (t : ℤ) - 2 * (t : ℤ) ^ 2 := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, doubleEigenFrom_cons, ih (k + 1)]
    push_cast
    ring

private lemma doubleEigenFrom_replicate_one (k t : ℕ) :
    doubleEigenFrom k (List.replicate t 1) =
      -2 * (k : ℤ) * (t : ℤ) - (t : ℤ) ^ 2 + (t : ℤ) := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, doubleEigenFrom_cons, ih (k + 1)]
    push_cast
    ring

/-- Closed eigenvalue formula for appending `t₂` copies of `2` and `t₁` copies of `1` to a prefix
list `p_l`:
$$\lambda(p_l, 2 \times t_2, 1 \times t_1) =
\lambda(p_l) - (t_2 - 1)^2 - \frac{1}{2}(t_1 - \tfrac{1}{2})^2 - t_1 t_2
  - |p_l|(2t_2 + t_1) + \frac{9}{8}.$$ -/
theorem listEigen_append_replicate_two_one (p_l : List ℕ) (t₂ t₁ : ℕ) :
    listEigen (p_l ++ List.replicate t₂ 2 ++ List.replicate t₁ 1) =
      listEigen p_l - ((t₂ : ℚ) - 1) ^ 2 - (1 / 2 : ℚ) * ((t₁ : ℚ) - 1 / 2) ^ 2 -
        (t₁ : ℚ) * (t₂ : ℚ) - (p_l.length : ℚ) * (2 * (t₂ : ℚ) + (t₁ : ℚ)) + 9 / 8 := by
  rw [listEigen_def, doubleEigenFrom_append 0 (p_l ++ List.replicate t₂ 2) (List.replicate t₁ 1),
    doubleEigenFrom_append 0 p_l (List.replicate t₂ 2), List.length_append, List.length_replicate,
    Nat.zero_add, Nat.zero_add, doubleEigenFrom_replicate_two, doubleEigenFrom_replicate_one,
    listEigen_def]
  push_cast
  ring

/-- Partition total content formula when the descendingly sorted parts have the block form
`p_l ++ List.replicate t₂ 2 ++ List.replicate t₁ 1`. -/
theorem totalContent_append_replicate_two_one {n : ℕ} (pi : Nat.Partition n)
    (p_l : List ℕ) (t₂ t₁ : ℕ)
    (hparts : pi.parts.sort (· ≥ ·) = p_l ++ List.replicate t₂ 2 ++ List.replicate t₁ 1) :
    (pi.totalContent : ℚ) =
      listEigen p_l - ((t₂ : ℚ) - 1) ^ 2 - (1 / 2 : ℚ) * ((t₁ : ℚ) - 1 / 2) ^ 2 -
        (t₁ : ℚ) * (t₂ : ℚ) - (p_l.length : ℚ) * (2 * (t₂ : ℚ) + (t₁ : ℚ)) + 9 / 8 := by
  rw [totalContent_eq_listEigen, hparts, listEigen_append_replicate_two_one]

/-- Closed eigenvalue formula for appending `t₁` copies of `1` to a prefix list `p_l`:
$$\lambda(p_l, 1 \times t_1) = \lambda(p_l) - t_1 \left(\frac{t_1 - 1}{2} + |p_l|\right).$$ -/
theorem listEigen_append_replicate_one (p_l : List ℕ) (t₁ : ℕ) :
    listEigen (p_l ++ List.replicate t₁ 1) =
      listEigen p_l - (t₁ : ℚ) * (((t₁ : ℚ) - 1) / 2 + (p_l.length : ℚ)) := by
  have h := listEigen_append_replicate_two_one p_l 0 t₁
  rw [List.replicate_zero, List.append_nil] at h
  rw [h]
  push_cast
  ring

/-- Partition total content formula when the descendingly sorted parts have the block form
`p_l ++ List.replicate t₁ 1`. -/
theorem totalContent_append_replicate_one {n : ℕ} (pi : Nat.Partition n)
    (p_l : List ℕ) (t₁ : ℕ)
    (hparts : pi.parts.sort (· ≥ ·) = p_l ++ List.replicate t₁ 1) :
    (pi.totalContent : ℚ) =
      listEigen p_l - (t₁ : ℚ) * (((t₁ : ℚ) - 1) / 2 + (p_l.length : ℚ)) := by
  rw [totalContent_eq_listEigen, hparts, listEigen_append_replicate_one]

/-! ### Reusable block-partition construction helpers -/

private lemma sortedGE_replicate (t a : ℕ) : (List.replicate t a).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl))

/-- Appending `t₂` copies of `2` and `t₁` copies of `1` to a decreasingly sorted list `p_l` whose
entries are all at least `2` preserves `List.SortedGE`. -/
theorem sortedGE_append_replicate_two_one {p_l : List ℕ} (hsort : p_l.SortedGE)
    (hge2 : ∀ x ∈ p_l, 2 ≤ x) (t₂ t₁ : ℕ) :
    (p_l ++ List.replicate t₂ 2 ++ List.replicate t₁ 1).SortedGE := by
  have h12 : (p_l ++ List.replicate t₂ 2).SortedGE := by
    rw [List.sortedGE_append]
    refine ⟨hsort, sortedGE_replicate t₂ 2, fun a ha b hb ↦ ?_⟩
    rw [(List.mem_replicate.mp hb).2]
    exact hge2 a ha
  rw [List.sortedGE_append]
  refine ⟨h12, sortedGE_replicate t₁ 1, fun a ha b hb ↦ ?_⟩
  rw [(List.mem_replicate.mp hb).2]
  rcases List.mem_append.mp ha with ha | ha
  · exact le_trans (by decide) (hge2 a ha)
  · rw [(List.mem_replicate.mp ha).2]
    decide

/-- Appending `t₁` copies of `1` to a decreasingly sorted list `p_l` of positive integers preserves
`List.SortedGE`. -/
theorem sortedGE_append_replicate_one {p_l : List ℕ} (hsort : p_l.SortedGE)
    (hpos : ∀ x ∈ p_l, 0 < x) (t₁ : ℕ) :
    (p_l ++ List.replicate t₁ 1).SortedGE := by
  rw [List.sortedGE_append]
  refine ⟨hsort, sortedGE_replicate t₁ 1, fun a ha b hb ↦ ?_⟩
  rw [(List.mem_replicate.mp hb).2]
  exact hpos a ha

/-- Existence of a partition `pi : Nat.Partition n` realizing eigenvalue `m` with `firstPart pi ≤ B`
and `firstPart pi.conjugate ≤ B` from a valid `(p_l, 2 × t₂, 1 × t₁)` block decomposition. -/
theorem exists_partition_of_blocks {n : ℕ} (p_l : List ℕ) (t₂ t₁ : ℕ)
    (hne : p_l ≠ []) (hsort : p_l.SortedGE) (hge2 : ∀ x ∈ p_l, 2 ≤ x)
    (hsum : p_l.sum + 2 * t₂ + t₁ = n) (m : ℤ)
    (heig : listEigen p_l - ((t₂ : ℚ) - 1) ^ 2 - (1 / 2 : ℚ) * ((t₁ : ℚ) - 1 / 2) ^ 2 -
      (t₁ : ℚ) * (t₂ : ℚ) - (p_l.length : ℚ) * (2 * (t₂ : ℚ) + (t₁ : ℚ)) + 9 / 8 = (m : ℚ))
    (B : ℕ) (hhead : p_l.headD 0 ≤ B) (hlen : p_l.length + t₂ + t₁ ≤ B) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  let L : List ℕ := p_l ++ List.replicate t₂ 2 ++ List.replicate t₁ 1
  have hLpos : ∀ x ∈ L, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact lt_of_lt_of_le (by decide) (hge2 x hx)
      · rw [(List.mem_replicate.mp hx).2]
        decide
    · rw [(List.mem_replicate.mp hx).2]
      decide
  have hLsort : L.SortedGE := sortedGE_append_replicate_two_one hsort hge2 t₂ t₁
  have hLsum : L.sum = n := by
    simp only [L, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  refine ⟨partitionOfListCast L hLpos hLsort hLsum, ?_, ?_, ?_⟩
  · refine Int.cast_injective (α := ℚ) ?_
    rw [totalContent_partitionOfListCast L hLpos hLsort hLsum,
      listEigen_append_replicate_two_one, heig]
  · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hLcons : L = a :: (t ++ List.replicate t₂ 2 ++ List.replicate t₁ 1) := by
      simp [L]
    have hfirst : firstPart (partitionOfListCast L hLpos hLsort hLsum) = a := by
      rw [firstPart_partitionOfListCast, hLcons]
      rfl
    simpa [hfirst] using hhead
  · rw [firstPart_conjugate_partitionOfListCast]
    simpa [L, List.length_append, List.length_replicate, Nat.add_assoc] using hlen

/-- Existence of a partition `pi : Nat.Partition n` realizing eigenvalue `m` with `firstPart pi ≤ B`
and `firstPart pi.conjugate ≤ B` from a valid `(p_l, 1 × t₁)` block decomposition. -/
theorem exists_partition_of_append_one {n : ℕ} (p_l : List ℕ) (t₁ : ℕ)
    (hne : p_l ≠ []) (hsort : p_l.SortedGE) (hpos : ∀ x ∈ p_l, 0 < x)
    (hsum : p_l.sum + t₁ = n) (m : ℤ)
    (heig : listEigen p_l - (t₁ : ℚ) * (((t₁ : ℚ) - 1) / 2 + (p_l.length : ℚ)) = (m : ℚ))
    (B : ℕ) (hhead : p_l.headD 0 ≤ B) (hlen : p_l.length + t₁ ≤ B) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  let L : List ℕ := p_l ++ List.replicate t₁ 1
  have hLpos : ∀ x ∈ L, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpos x hx
    · rw [(List.mem_replicate.mp hx).2]
      decide
  have hLsort : L.SortedGE := sortedGE_append_replicate_one hsort hpos t₁
  have hLsum : L.sum = n := by
    simp only [L, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    exact hsum
  refine ⟨partitionOfListCast L hLpos hLsort hLsum, ?_, ?_, ?_⟩
  · refine Int.cast_injective (α := ℚ) ?_
    rw [totalContent_partitionOfListCast L hLpos hLsort hLsum,
      listEigen_append_replicate_one, heig]
  · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hLcons : L = a :: (t ++ List.replicate t₁ 1) := by
      simp [L]
    have hfirst : firstPart (partitionOfListCast L hLpos hLsort hLsum) = a := by
      rw [firstPart_partitionOfListCast, hLcons]
      rfl
    simpa [hfirst] using hhead
  · rw [firstPart_conjugate_partitionOfListCast]
    simpa [L, List.length_append, List.length_replicate] using hlen

end Papers.arxiv_2404_00410
