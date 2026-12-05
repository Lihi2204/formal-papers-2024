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

public import Papers.arxiv_2404_00410.Partitions
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segment S₁ and Linear-Length Spectral Theorems

This module formalizes membership in the initial subsegment $S_1 \subseteq [0, n]$, the explicit
partition families covering $S_1$ with largest part and conjugate largest part bounded by
$\lfloor (n + 1)/2 \rfloor$, and the linear-length spectral interval theorems for the transposition
graph $T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$:

1. **Initial subsegment $S_1$**: `inS1 n m` characterizes $0 \le m \le (n - 1)/2$ for odd $n$ and
   $0 \le m \le (n - 4)/2$ for even $n$ (`inS1_def`, `inS1_iff`).
2. **Bounded-part partition families for $S_1$**: using `exists_partition_of_blocks` and
   `exists_partition_of_append_one` from `Partitions`, explicit partition families realize every
   integer $m \in S_1$ for all $n \ge 19$ with both `firstPart pi` and `firstPart pi.conjugate`
   at most $(n + 1)/2$ (`lemma_1_s1_with_bounds`, `corollary_2_s1`), yielding
   $S_1 \subseteq \mathrm{Spec}(T_n)$ (`lemma_1_s1`).
3. **Linear-length spectral intervals**: combining $S_1$ coverage with small-$m$ families and
   bipartite spectral symmetry establishes $[0, k] \subseteq \mathrm{Spec}(T_n)$ for all
   $n \ge 10k + 4$ (`theorem_1_kk22_explicit`, `theorem_1_kk22`) and
   $[-(n - 4)/2, (n - 4)/2] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$ for all $n \ge 19$
   (`theorem_2_kk23_int`, `theorem_2_kk23`).

## Main declarations

- `Papers.arxiv_2404_00410.inS1`, `Papers.arxiv_2404_00410.inS1_def`,
  `Papers.arxiv_2404_00410.inS1_iff`: membership predicate and characterization for $S_1$.
- `Papers.arxiv_2404_00410.lemma_1_s1_with_bounds`,
  `Papers.arxiv_2404_00410.lemma_1_s1`, `Papers.arxiv_2404_00410.corollary_2_s1`:
  coverage of $S_1$ in $\mathrm{Spec}(T_n)$ for $n \ge 19$ with part and conjugate bounds
  $\le (n + 1)/2$.
- `Papers.arxiv_2404_00410.theorem_1_kk22`,
  `Papers.arxiv_2404_00410.theorem_1_kk22_explicit`: coverage of $[0, k]$ in $\mathrm{Spec}(T_n)$
  for $n \ge 10k + 4$.
- `Papers.arxiv_2404_00410.theorem_2_kk23`,
  `Papers.arxiv_2404_00410.theorem_2_kk23_int`: coverage of $[-(n - 4)/2, (n - 4)/2]$ in
  $\mathrm{Spec}(T_n)$ for $n \ge 19$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.00410v1`) and
`table_kk23.tex`:
- Table `\ref{split-0n}` (Section 2): `inS1`, `inS1_def`, `inS1_iff`.
- Table `\ref{kk23-table}` (`table_kk23.tex`): private partition family lemmas for Rows 1--10.
- Lemma  and Corollary  (Section 2):
  `lemma_1_s1_with_bounds`, `lemma_1_s1`, `corollary_2_s1`.
- Theorem  and explicit threshold $n(k) = 10k + 4$ (Section 1):
  `theorem_1_kk22`, `theorem_1_kk22_explicit`.
- Theorem  (Section 1): `theorem_2_kk23`, `theorem_2_kk23_int`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00410

/-! ### Segment S₁ membership -/

/-- Membership of an integer `m` in the initial linear-length subsegment $S_1 \subseteq [0, n]$:
$0 \le m \le (n - 1)/2$ when $n$ is odd, and $0 \le m \le (n - 4)/2$ when $n$ is even. -/
def inS1 (n : ℕ) (m : ℤ) : Prop :=
  0 ≤ m ∧ m ≤ if Odd n then (((n : ℤ) - 1) / 2) else (((n : ℤ) - 4) / 2)

/-- Definitional formula for `inS1`. -/
theorem inS1_def (n : ℕ) (m : ℤ) :
    inS1 n m = (0 ≤ m ∧ m ≤ if Odd n then (((n : ℤ) - 1) / 2) else (((n : ℤ) - 4) / 2)) :=
  rfl

/-- Characterization of membership in $S_1$. -/
@[simp, grind =]
theorem inS1_iff (n : ℕ) (m : ℤ) :
    inS1 n m ↔ 0 ≤ m ∧ m ≤ if Odd n then (((n : ℤ) - 1) / 2) else (((n : ℤ) - 4) / 2) :=
  Iff.rfl

/-! ### Explicit partition families for Segment S₁ -/

/-- Row 1 (odd): for odd $n \ge 1$, $((n + 1)/2, 1^{(n - 1)/2})$ realizes eigenvalue $0$ with
first part and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row1_odd {n : ℕ} (hn_odd : Odd n) (_ : 1 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = 0 ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_odd with ⟨q, rfl⟩
  have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  rw [h1]
  refine exists_partition_of_append_one [q + 1] q
    (by simp) (by simp [List.sortedGE_iff_pairwise]) (by simp)
    (by simp; omega) 0 ?_ (q + 1) (by simp) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  ring

/-- Row 1 (even): for even $n \ge 4$, $(n/2, 2, 1^{(n - 4)/2})$ realizes eigenvalue $0$ with
first part and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row1_even {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = 0 ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_even with ⟨q, rfl⟩
  have hq : 2 ≤ q := by omega
  have h1 : (q + q + 1) / 2 = q := by omega
  rw [h1]
  refine exists_partition_of_blocks [q] 1 (q - 2)
    (by simp) (by simp [List.sortedGE_iff_pairwise]) (by simp; omega)
    (by simp; omega) 0 ?_ q (by simp) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub hq]
  push_cast
  ring

/-- Row 2 (odd): for odd $n \ge 7$ and $1 \le l \le (n - 3)/4$,
$((n - 2l + 1)/2, l + 2, 2^{l - 1}, 1^{(n - 4l - 1)/2})$ realizes eigenvalue $l$ with first part
and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row2_odd {n l : ℕ} (hn_odd : Odd n) (_ : 7 ≤ n)
    (hl1 : 1 ≤ l) (hl2 : 4 * l + 3 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (l : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_odd with ⟨q, rfl⟩
  have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  rw [h1]
  refine exists_partition_of_blocks [q + 1 - l, l + 2] (l - 1) (q - 2 * l)
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (l : ℤ) ?_ (q + 1) (by simp) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : l ≤ q + 1), Nat.cast_sub hl1,
    Nat.cast_sub (by omega : 2 * l ≤ q)]
  push_cast
  ring

/-- Row 3 (even): for even $n \ge 14$, $((n - 6)/2, 4, 4, 2, 1^{(n - 14)/2})$ realizes eigenvalue
$1$ with first part and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row3_even {n : ℕ} (hn_even : Even n) (hn : 14 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = 1 ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_even with ⟨q, rfl⟩
  have hq : 7 ≤ q := by omega
  have h1 : (q + q + 1) / 2 = q := by omega
  rw [h1]
  refine exists_partition_of_blocks [q - 3, 4, 4] 1 (q - 7)
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) 1 ?_ q (by simp) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 3 ≤ q), Nat.cast_sub hq]
  push_cast
  ring

/-- Row 4 (even): for even $n \ge 12$ and $2 \le l \le (n - 4)/4$,
$((n - 2l)/2, l + 2, 3, 2^{l - 2}, 1^{(n - 4l - 2)/2})$ realizes eigenvalue $l$ with first part and
conjugate first part at most $(n + 1)/2$. -/
private lemma table_row4_even {n l : ℕ} (hn_even : Even n) (_ : 12 ≤ n)
    (hl1 : 2 ≤ l) (hl2 : 4 * l + 4 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (l : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_even with ⟨q, rfl⟩
  have h1 : (q + q + 1) / 2 = q := by omega
  rw [h1]
  refine exists_partition_of_blocks [q - l, l + 2, 3] (l - 2) (q - 2 * l - 1)
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (l : ℤ) ?_ q (by simp) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : l ≤ q), Nat.cast_sub hl1,
    Nat.cast_sub (by omega : 1 ≤ q - 2 * l), Nat.cast_sub (by omega : 2 * l ≤ q)]
  push_cast
  ring

/-- Row 5 (odd): for odd $n \ge 5$ and $(n + 3)/4 \le l \le (n - 1)/2$,
$(l + 1, (n + 3 - 2l)/2, 2^{(n - 1)/2 - l}, 1^{(4l - n - 3)/2})$ realizes eigenvalue $l$ with first
part and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row5_odd {n l : ℕ} (hn_odd : Odd n) (_ : 5 ≤ n)
    (hl1 : n + 3 ≤ 4 * l) (hl2 : 2 * l + 1 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (l : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_odd with ⟨q, rfl⟩
  have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  rw [h1]
  refine exists_partition_of_blocks [l + 1, q + 2 - l] (q - l) (2 * l - q - 2)
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (l : ℤ) ?_ (q + 1) (by simp; omega) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : l ≤ q + 2), Nat.cast_sub (by omega : l ≤ q),
    Nat.cast_sub (by omega : 2 ≤ 2 * l - q), Nat.cast_sub (by omega : q ≤ 2 * l)]
  push_cast
  ring

/-- Row 6 (even): for even $n \ge 10$ and $(n + 2)/4 \le l \le (n - 4)/2$,
$(l + 1, (n + 2 - 2l)/2, 3, 2^{(n - 4)/2 - l}, 1^{(4l - n - 2)/2})$ realizes eigenvalue $l$ with
first part and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row6_even {n l : ℕ} (hn_even : Even n) (_ : 10 ≤ n)
    (hl1 : n + 2 ≤ 4 * l) (hl2 : 2 * l + 4 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (l : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rcases hn_even with ⟨q, rfl⟩
  have h1 : (q + q + 1) / 2 = q := by omega
  rw [h1]
  refine exists_partition_of_blocks [l + 1, q + 1 - l, 3] (q - 2 - l) (2 * l - q - 1)
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (l : ℤ) ?_ q (by simp; omega) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : l ≤ q + 1), Nat.cast_sub (by omega : l ≤ q - 2),
    Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ 2 * l - q),
    Nat.cast_sub (by omega : q ≤ 2 * l)]
  push_cast
  ring

/-- Row 7 ($n \equiv 0 \pmod 4$, $n \ge 20$): realizes eigenvalue $(n - 3)/4 + 1$ with first part
and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row7_mod0 {n : ℕ} (hmod : n % 4 = 0) (hn : 20 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (((n - 3) / 4 + 1 : ℕ) : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
  have hl : (4 * k - 3) / 4 + 1 = k := by omega
  have h3 : (4 * k + 1) / 2 = 2 * k := by omega
  rw [hl, h3]
  refine exists_partition_of_blocks [k, k, 5, 4] (k - 5) 1
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (k : ℤ) ?_ (2 * k) (by simp; omega) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 5 ≤ k)]
  push_cast
  ring

/-- Row 8 ($n \equiv 1 \pmod 4$, $n \ge 13$): realizes eigenvalue $(n - 3)/4 + 1$ with first part
and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row8_mod1 {n : ℕ} (hmod : n % 4 = 1) (hn : 13 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (((n - 3) / 4 + 1 : ℕ) : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hl : (4 * k + 1 - 3) / 4 + 1 = k := by omega
  have h3 : (4 * k + 1 + 1) / 2 = 2 * k + 1 := by omega
  rw [hl, h3]
  refine exists_partition_of_blocks [k + 1, k + 1, 4] (k - 3) 1
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (k : ℤ) ?_ (2 * k + 1) (by simp; omega) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 3 ≤ k)]
  push_cast
  ring

/-- Row 9 ($n \equiv 2 \pmod 4$, $n \ge 22$): realizes eigenvalue $(n - 3)/4 + 1$ with first part
and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row9_mod2 {n : ℕ} (hmod : n % 4 = 2) (hn : 22 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (((n - 3) / 4 + 1 : ℕ) : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hl : (4 * k + 2 - 3) / 4 + 1 = k := by omega
  have h4 : (4 * k + 2 + 1) / 2 = 2 * k + 1 := by omega
  rw [hl, h4]
  refine exists_partition_of_blocks [k + 1, k, 5, 4] (k - 5) 2
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) (k : ℤ) ?_ (2 * k + 1) (by simp; omega) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 5 ≤ k)]
  push_cast
  ring

/-- Row 10 ($n \equiv 3 \pmod 4$, $n \ge 19$): realizes eigenvalue $(n - 3)/4 + 1$ with first part
and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row10_mod3 {n : ℕ} (hmod : n % 4 = 3) (hn : 19 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (((n - 3) / 4 + 1 : ℕ) : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
  have hl : (4 * k + 3 - 3) / 4 + 1 = k + 1 := by omega
  have h3 : (4 * k + 3 + 1) / 2 = 2 * k + 2 := by omega
  rw [hl, h3]
  refine exists_partition_of_blocks [k + 1, k + 1, 5, 3] (k - 4) 1
    (by simp) (by simp [List.sortedGE_iff_pairwise]; omega) (by simp; omega)
    (by simp; omega) ((k + 1 : ℕ) : ℤ) ?_ (2 * k + 2) (by simp; omega) (by simp; omega)
  simp only [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_nil, List.length_cons,
    List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 4 ≤ k)]
  push_cast
  ring

/-- Rows 7--10 combined: for every $n \ge 19$, eigenvalue $(n - 3)/4 + 1$ is realized by a
partition with first part and conjugate first part at most $(n + 1)/2$. -/
private lemma table_row7_to_10 {n : ℕ} (hn : 19 ≤ n) :
    ∃ pi : Nat.Partition n, pi.totalContent = (((n - 3) / 4 + 1 : ℕ) : ℤ) ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · exact table_row7_mod0 h (by omega)
  · exact table_row8_mod1 h (by omega)
  · exact table_row9_mod2 h (by omega)
  · exact table_row10_mod3 h hn

/-! ### Main theorems for Segment S₁ and linear-length spectral segments -/

/-- Constructive bounded-part coverage of $S_1$: for any $n \ge 19$ and $m \in S_1$, there exists
a partition `pi` of `n` with total content `m` and both `firstPart pi` and `firstPart pi.conjugate`
at most `(n + 1) / 2`. -/
theorem lemma_1_s1_with_bounds {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : inS1 n m) :
    ∃ pi : Nat.Partition n, pi.totalContent = m ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 := by
  rw [inS1_iff] at hm
  lift m to ℕ using hm.1
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hn_even
    simp only [hnot, ↓reduceIte] at hm
    rcases hn_even with ⟨q, rfl⟩
    have hm_le : m ≤ q - 2 := by omega
    have hcases : m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ 4 * m + 4 ≤ q + q) ∨
        m = (q + q - 3) / 4 + 1 ∨ (q + q + 2 ≤ 4 * m ∧ 2 * m + 4 ≤ q + q) := by omega
    rcases hcases with rfl | rfl | ⟨hm2, hm4⟩ | rfl | ⟨hm1, hm2⟩
    · simpa using table_row1_even ⟨q, rfl⟩ (by omega)
    · simpa using table_row3_even ⟨q, rfl⟩ (by omega)
    · exact table_row4_even ⟨q, rfl⟩ (by omega) hm2 hm4
    · exact table_row7_to_10 hn
    · exact table_row6_even ⟨q, rfl⟩ (by omega) hm1 hm2
  · simp only [hn_odd, ↓reduceIte] at hm
    rcases hn_odd with ⟨q, rfl⟩
    have hm_le : m ≤ q := by omega
    have hcases : m = 0 ∨ (1 ≤ m ∧ 4 * m + 3 ≤ 2 * q + 1) ∨
        m = (2 * q + 1 - 3) / 4 + 1 ∨
        (2 * q + 1 + 3 ≤ 4 * m ∧ 2 * m + 1 ≤ 2 * q + 1) := by omega
    rcases hcases with rfl | ⟨hm1, hm3⟩ | rfl | ⟨hm1, hm2⟩
    · simpa using table_row1_odd ⟨q, rfl⟩ (by omega)
    · exact table_row2_odd ⟨q, rfl⟩ (by omega) hm1 hm3
    · exact table_row7_to_10 hn
    · exact table_row5_odd ⟨q, rfl⟩ (by omega) hm1 hm2

/-- Spectral coverage of $S_1$: for any $n \ge 19$ and $m \in S_1$, `(m : ℝ)` belongs to the
adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem lemma_1_s1 {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : inS1 n m) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  obtain ⟨pi, rfl, -, -⟩ := lemma_1_s1_with_bounds hn hm
  exact SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi

/-- Part and conjugate bound for $S_1$: for any $n \ge 19$ and $m \in S_1$, there exists a partition
`pi` of `n` with total content `m` and both `firstPart pi` and `firstPart pi.conjugate` at most
`(n + 1) / 2`. -/
theorem corollary_2_s1 {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : inS1 n m) :
    ∃ pi : Nat.Partition n, pi.totalContent = m ∧
      firstPart pi ≤ (n + 1) / 2 ∧ firstPart pi.conjugate ≤ (n + 1) / 2 :=
  lemma_1_s1_with_bounds hn hm

/-- Explicit linear threshold $n(k) = 10k + 4$: for every $k \in \mathbb{N}$, $n \ge 10k + 4$,
and $0 \le m \le k$, `(m : ℝ)` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem theorem_1_kk22_explicit (k : ℕ) :
    ∀ n ≥ 10 * k + 4, ∀ m : ℕ, m ≤ k →
      ((m : ℤ) : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  intro n hn m hmk
  rcases m with _ | _ | m'
  · rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨pi, hpi, -, -⟩ := table_row1_even hn_even (by omega)
      simpa [hpi] using SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi
    · obtain ⟨pi, hpi, -, -⟩ := table_row1_odd hn_odd (by omega)
      simpa [hpi] using SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi
  · rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨pi, hpi, -, -⟩ := table_row3_even hn_even (by omega)
      simpa [hpi] using SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi
    · obtain ⟨pi, hpi, -, -⟩ := table_row2_odd hn_odd (by omega) (l := 1) le_rfl (by omega)
      simpa [hpi] using SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi
  · have hn19 : 19 ≤ n := by omega
    have hmS1 : inS1 n ((m' + 2 : ℕ) : ℤ) := by
      rw [inS1_iff]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      split_ifs <;> omega
    exact lemma_1_s1 hn19 hmS1

/-- Asymptotic linear-length spectral segment: for any $k \in \mathbb{N}$, there exists $n_0$
such that for all $n \ge n_0$ and $0 \le m \le k$, `(m : ℝ)` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem theorem_1_kk22 (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, m ≤ k →
      ((m : ℤ) : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
  ⟨10 * k + 4, theorem_1_kk22_explicit k⟩

/-- Integer-bound form of the symmetric linear spectral segment: for any $n \ge 19$ and
$m \in \mathbb{Z}$ with $2|m| \le n - 4$, `(m : ℝ)` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem theorem_2_kk23_int {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : 2 * m.natAbs ≤ n - 4) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  rcases le_or_gt 0 m with hm_nonneg | hm_neg
  · have hmS1 : inS1 n m := by
      rw [inS1_iff]
      refine ⟨hm_nonneg, ?_⟩
      split_ifs <;> omega
    exact lemma_1_s1 hn hmS1
  · have hnegS1 : inS1 n (-m) := by
      rw [inS1_iff]
      refine ⟨by omega, ?_⟩
      split_ifs <;> omega
    have hmem : ((-m : ℤ) : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
      lemma_1_s1 hn hnegS1
    rw [Int.cast_neg, SimpleGraph.neg_mem_spectrumMultiset_transpositionGraph_iff] at hmem
    exact hmem

/-- Symmetric linear-length spectral segment: for any $n \ge 19$, every integer $m$ in
$[-(n - 4)/2, (n - 4)/2]$ belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem theorem_2_kk23 {n : ℕ} (hn : 19 ≤ n) {m : ℤ}
    (hm_lo : -(((n - 4 : ℕ) : ℝ) / 2) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ ((n - 4 : ℕ) : ℝ) / 2) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  have h1 : (((-((n - 4 : ℕ) : ℤ) : ℤ) : ℝ)) ≤ ((2 * m : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : ((2 * m : ℤ) : ℝ) ≤ (((n - 4 : ℕ) : ℤ) : ℝ) := by
    push_cast
    linarith
  have h1' : -((n - 4 : ℕ) : ℤ) ≤ 2 * m := Int.cast_le.mp h1
  have h2' : 2 * m ≤ ((n - 4 : ℕ) : ℤ) := Int.cast_le.mp h2
  exact theorem_2_kk23_int hn (by omega)

end Papers.arxiv_2404_00410
