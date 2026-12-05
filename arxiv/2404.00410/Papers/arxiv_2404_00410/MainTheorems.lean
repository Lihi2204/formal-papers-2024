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

public import PaperLib.Combinatorics.SpectralGraph.TranspositionConjecture
public import Papers.arxiv_2404_00410.SegmentS1
public import Papers.arxiv_2404_00410.SegmentsS2A1A2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Segment [-n, n], Quadratic Spectral Segments, and Conjectures

This module proves the main results of Artem Kravchuk's paper *"Constructing segments of quadratic
length in $Spec(T_n)$ through segments of linear length"* (`arXiv:2404.00410v1`) for the
transposition graph $T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$:

1. **Linear-length spectral segment $[-n, n]$ (`corollary_1_with_conjugate`, `corollary_1`,
   `theorem_3`)**: combining the subsegments $S_1, S_2$ and discrete sets $A_1, A_2$ from
   `SegmentS1` and `SegmentsS2A1A2` with partition conjugation establishes that for all $n \ge 31$,
   every integer $m \in [-n, n]$ is realized by a partition of $n$ whose first part and conjugate
   first part are at most $(n + 3)/2$, hence $[-n, n] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$.
2. **Quadratic-length spectral segments (`theorem_4_pos`, `theorem_4`, `theorem_4_of_ge_92`)**: for
   all $n \ge 48$, every integer in $[-y_2(n), -y_1(n)] \cup [y_1(n), y_2(n)]$ belongs to
   $\mathrm{Spec}(T_n)$, where
   $y_1(n) = \binom{\lfloor (n + 2) / 3 \rfloor + 1}{2} - 2(\lfloor 2n / 3 \rfloor - 1)$ and
   $y_2(n) = \binom{\lfloor (2n + 1) / 3 \rfloor}{2}$. For $n \ge 92$ (and whenever
   $n - n_1 \ge 31$), the top-row prepending recurrence reduces directly to `corollary_1`
   (`theorem_4_of_ge_92`), while for $16 \le n - n_1 \le 30$ (arising when $48 \le n \le 91$),
   explicit kernel-verified witness tables and partition families complete the coverage.
3. **Section 5 conditional conjecture reductions (`section_5_conjecture_reduction`,
   `section_5_conjecture_reduction_from_48`)**: assuming `SimpleGraph.TranspositionGapConjecture`
   (or its pointwise form for all $n \ge 48$) yields
   `SimpleGraph.TranspositionQuadraticSpectrumConjecture` (respectively, its pointwise form for all
   $n \ge 48$).
4. **Source proof-gap counterexample and concrete witnesses
   (`erratum_seven_notMem_spectrum_transpositionGraph_16`, `erratum_theorem_4_proof_gap_at_48`,
   `theorem_3_witness_31`, `theorem_4_witness_48`)**: a pruned branch-and-bound search over
   partitions of $16$ proves $7 \notin \mathrm{Spec}(T_{16})$, showing that the condition
   $n - n_1 \ge 31$ in the Section 3 proof of Theorem 4 does not hold across the full range
   $n_1 \in [\lceil n / 3 \rceil + 1, \lfloor (2n + 1) / 3 \rfloor]$ when $48 \le n \le 91$,
   although Theorem 4 itself remains true for all $n \ge 48$.

## Main declarations

- `Papers.arxiv_2404_00410.corollary_1_with_conjugate`,
  `Papers.arxiv_2404_00410.corollary_1`: bounded-part realization of $[-n, n]$ for $n \ge 31$
  with first part and conjugate first part at most $(n + 3)/2$.
- `Papers.arxiv_2404_00410.theorem_3`: $[-n, n] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$
  for all $n \ge 31$.
- `Papers.arxiv_2404_00410.theorem_4_of_ge_92`: quadratic spectral segments for $n \ge 92$ via
  the direct $n - n_1 \ge 31$ reduction.
- `Papers.arxiv_2404_00410.theorem_4_pos`, `Papers.arxiv_2404_00410.theorem_4`: quadratic
  spectral segments $[-y_2(n), -y_1(n)] \cup [y_1(n), y_2(n)] \subseteq \mathrm{Spec}(T_n)$ for
  all $n \ge 48$.
- `Papers.arxiv_2404_00410.section_5_conjecture_reduction`,
  `Papers.arxiv_2404_00410.section_5_conjecture_reduction_from_48`: conditional reductions from
  the gap conjecture to the full quadratic spectrum conjecture.
- `Papers.arxiv_2404_00410.erratum_seven_notMem_spectrum_transpositionGraph_16`,
  `Papers.arxiv_2404_00410.erratum_theorem_4_proof_gap_at_48`: formal counterexample showing
  $7 \notin \mathrm{Spec}(T_{16})$ at $n = 48, n_1 = 32$.
- `Papers.arxiv_2404_00410.theorem_3_witness_31`,
  `Papers.arxiv_2404_00410.theorem_4_witness_48`: concrete non-vacuity witnesses at $n = 31$ and
  $n = 48$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.00410v1`):
- Theorem  (Section 1 & Section 2): `theorem_3`.
- Corollary  (Section 1 & Section 2): `corollary_1_with_conjugate`, `corollary_1`.
- Theorem  (Section 1 & Section 3): `theorem_4_pos`, `theorem_4`,
  `theorem_4_of_ge_92`.
- Section 5 Conjecture (`main.tex:664-667`): `section_5_conjecture_reduction`,
  `section_5_conjecture_reduction_from_48`.

## Formalization Notes

In Section 3 (`main.tex`, proof of Theorem ), the
proof invokes Theorem  ($n - n_1 \ge 31$) for all integers $n_1$ in
$[\lceil n/3 \rceil + 1, \lfloor (2n+1)/3 \rfloor]$ once $n \ge 48$. In fact,
$n - \lfloor (2n+1)/3 \rfloor \ge 31$ holds if and only if $n \ge 92$ (formalized in
`theorem_4_of_ge_92`), whereas for $48 \le n \le 91$ the upper end of the interval has
$16 \le n - n_1 \le 30$; at $n = 48$ and $n_1 = 32$, $n - n_1 = 16$ and
$7 \notin \mathrm{Spec}(T_{16})$ (`erratum_seven_notMem_spectrum_transpositionGraph_16`,
`erratum_theorem_4_proof_gap_at_48`). The statement of Theorem  nevertheless holds
for all $n \ge 48$ (`theorem_4`).
-/

@[expose] public section

namespace Papers.arxiv_2404_00410

/-! ### Conjugation and bounded-part realization of [-n, n] (Theorem 3 and Corollary 1) -/

private lemma firstPart_conjugate_conjugate {n : ℕ} (pi : Nat.Partition n) :
    firstPart pi.conjugate.conjugate = firstPart pi := by
  rw [firstPart_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.transpose_transpose, firstPart_def]

private lemma exists_neg_of_exists_bounds {n B : ℕ} {m : ℤ}
    (h : ∃ pi : Nat.Partition n,
      pi.totalContent = -m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  obtain ⟨pi, htot, hp1, hp2⟩ := h
  refine ⟨pi.conjugate, ?_, hp2, ?_⟩
  · rw [conj_eigen_eq, htot, neg_neg]
  · rw [firstPart_conjugate_conjugate]
    exact hp1

private lemma nonneg_mem_split_0n {n : ℕ} {m : ℤ}
    (hm0 : 0 ≤ m) (hmn : m ≤ (n : ℤ)) :
    inS1 n m ∨ inA1 n m ∨ inS2 n m ∨ inA2 n m := by
  rw [inS1_iff, inA1_iff, inS2_iff, inA2_iff]
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hn_even
    simp only [hnot, ↓reduceIte]
    omega
  · simp only [hn_odd, ↓reduceIte]
    omega

/-- Bounded-part realization of `[-n, n]` with conjugate control: for every `n ≥ 31` and
`-(n : ℤ) ≤ m ≤ (n : ℤ)`, there exists a partition `pi` of `n` with total content `m` such that
both `firstPart pi` and `firstPart pi.conjugate` are at most `(n + 3) / 2`. -/
theorem corollary_1_with_conjugate {n : ℕ} (hn : 31 ≤ n) {m : ℤ}
    (hm_lo : -(n : ℤ) ≤ m) (hm_hi : m ≤ (n : ℤ)) :
    ∃ pi : Nat.Partition n, pi.totalContent = m ∧
      firstPart pi ≤ (n + 3) / 2 ∧ firstPart pi.conjugate ≤ (n + 3) / 2 := by
  have hnonneg : ∀ k : ℤ, 0 ≤ k → k ≤ (n : ℤ) →
      ∃ pi : Nat.Partition n, pi.totalContent = k ∧
        firstPart pi ≤ (n + 3) / 2 ∧ firstPart pi.conjugate ≤ (n + 3) / 2 := by
    intro k hk0 hkn
    rcases nonneg_mem_split_0n hk0 hkn with hS1 | hA1 | hS2 | hA2
    · obtain ⟨pi, rfl, h1, h2⟩ := lemma_1_s1_with_bounds (by omega) hS1
      exact ⟨pi, rfl, le_trans h1 (by omega), le_trans h2 (by omega)⟩
    · obtain ⟨pi, rfl, h1, h2⟩ := lemma_3_a1_with_bounds hn hA1
      exact ⟨pi, rfl, le_trans h1 (by omega), le_trans h2 (by omega)⟩
    · obtain ⟨pi, rfl, h1, h2⟩ := lemma_2_s2_with_bounds (by omega) hS2
      exact ⟨pi, rfl, le_trans h1 (by omega), le_trans h2 (by omega)⟩
    · exact lemma_4_a2_with_bounds (by omega) hA2
  rcases le_or_gt 0 m with hm0 | hm_neg
  · exact hnonneg m hm0 hm_hi
  · exact exists_neg_of_exists_bounds (hnonneg (-m) (by omega) (by omega))

/-- Bounded-part realization of `[-n, n]`: for every `n ≥ 31` and `-(n : ℤ) ≤ m ≤ (n : ℤ)`, there
exists a partition `pi` of `n` with total content `m` and `firstPart pi ≤ (n + 3) / 2`. -/
theorem corollary_1 {n : ℕ} (hn : 31 ≤ n) {m : ℤ}
    (hm_lo : -(n : ℤ) ≤ m) (hm_hi : m ≤ (n : ℤ)) :
    ∃ pi : Nat.Partition n, pi.totalContent = m ∧ firstPart pi ≤ (n + 3) / 2 := by
  obtain ⟨pi, htot, h1, -⟩ := corollary_1_with_conjugate hn hm_lo hm_hi
  exact ⟨pi, htot, h1⟩

/-- **Linear-length spectral segment `[-n, n]`**: for every `n ≥ 31` and every integer `m` with
`-(n : ℤ) ≤ m ≤ (n : ℤ)`, `(m : ℝ)` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem theorem_3 {n : ℕ} (hn : 31 ≤ n) {m : ℤ}
    (hm_lo : -(n : ℤ) ≤ m) (hm_hi : m ≤ (n : ℤ)) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  obtain ⟨pi, rfl, -⟩ := corollary_1 hn hm_lo hm_hi
  exact SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi

/-! ### Interval selection and n ≥ 92 reduction for Theorem 4 -/

private lemma choose_two_succ_sub (j : ℕ) :
    ((j + 1).choose 2 : ℤ) - (j.choose 2 : ℤ) = (j : ℤ) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast
  ring

private lemma exists_n1_interval {n : ℕ} (hn : 48 ≤ n) {m : ℤ}
    (hm_lo : SimpleGraph.transpositionLowerQuadraticEndpoint n ≤ m)
    (hm_hi : m ≤ SimpleGraph.transpositionUpperQuadraticEndpoint n) :
    ∃ n₁ : ℕ, (n + 2) / 3 + 1 ≤ n₁ ∧ n₁ ≤ (2 * n + 1) / 3 ∧
      (n₁.choose 2 : ℤ) - 2 * ((n - n₁ : ℕ) : ℤ) ≤ m ∧ m ≤ (n₁.choose 2 : ℤ) := by
  rw [SimpleGraph.transpositionLowerQuadraticEndpoint_def] at hm_lo
  rw [SimpleGraph.transpositionUpperQuadraticEndpoint_def] at hm_hi
  set a : ℕ := (n + 2) / 3 + 1
  set b : ℕ := (2 * n + 1) / 3
  have hab : a ≤ b := by omega
  have hsub_a : ((n - a : ℕ) : ℤ) = ((2 * n) / 3 : ℤ) - 1 := by omega
  have hm_lo' : (a.choose 2 : ℤ) - 2 * ((n - a : ℕ) : ℤ) ≤ m := by
    rw [hsub_a]
    exact hm_lo
  have hex : ∃ k : ℕ, m ≤ (k.choose 2 : ℤ) := ⟨b, hm_hi⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : m ≤ (k₀.choose 2 : ℤ) := Nat.find_spec hex
  have hk₀_le_b : k₀ ≤ b := Nat.find_min' hex hm_hi
  rcases le_or_gt k₀ a with hk₀_a | ha_k₀
  · refine ⟨a, le_rfl, hab, hm_lo', le_trans hk₀_spec ?_⟩
    exact_mod_cast Nat.choose_le_choose 2 hk₀_a
  · refine ⟨k₀, le_of_lt ha_k₀, hk₀_le_b, ?_, hk₀_spec⟩
    have hk₀_pos : 1 ≤ k₀ := by omega
    have hlt : k₀ - 1 < k₀ := by omega
    have hnot : ¬ (m ≤ ((k₀ - 1).choose 2 : ℤ)) := Nat.find_min hex hlt
    have hprev : ((k₀ - 1).choose 2 : ℤ) < m := lt_of_not_ge hnot
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k₀ = j + 1 := ⟨k₀ - 1, by omega⟩
    have hdiff : (k₀.choose 2 : ℤ) - ((k₀ - 1).choose 2 : ℤ) = (j : ℤ) := by
      rw [hj, Nat.add_sub_cancel]
      exact choose_two_succ_sub j
    have hj_le : (j : ℤ) ≤ 2 * ((n - k₀ : ℕ) : ℤ) := by omega
    omega

private lemma mem_spectrum_of_ge_31_branch {n n₁ : ℕ} (hn : 48 ≤ n)
    (hn1_lo : (n + 2) / 3 + 1 ≤ n₁) (hd31 : 31 ≤ n - n₁) {m : ℤ}
    (hm_lo : (n₁.choose 2 : ℤ) - 2 * ((n - n₁ : ℕ) : ℤ) ≤ m)
    (hm_hi : m ≤ (n₁.choose 2 : ℤ)) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  set d : ℕ := n - n₁
  have hsum : n₁ + d = n := by omega
  have hn1_pos : 0 < n₁ := by omega
  have hbound : (d + 3) / 2 ≤ n₁ := by omega
  set r : ℤ := m - ((n₁.choose 2 : ℤ) - (d : ℤ))
  have hr_lo : -(d : ℤ) ≤ r := by omega
  have hr_hi : r ≤ (d : ℤ) := by omega
  obtain ⟨pi₁, hpi₁_tot, hpi₁_first⟩ := corollary_1 hd31 hr_lo hr_hi
  have hle : firstPart pi₁ ≤ n₁ := le_trans hpi₁_first hbound
  have hspec := mem_spectrum_of_consPart n₁ hn1_pos pi₁ hle hsum
  have hm_eq : (n₁.choose 2 : ℤ) + pi₁.totalContent - (d : ℤ) = m := by
    rw [hpi₁_tot]
    omega
  rwa [hm_eq] at hspec

/-- **Quadratic-length spectral segments for $n \ge 92$**: when $n \ge 92$, every integer $n_1$
in $[\lceil n/3 \rceil + 1, \lfloor (2n + 1)/3 \rfloor]$ satisfies $n - n_1 \ge 31$, so
`corollary_1` and top-row prepending yield $[-y_2(n), -y_1(n)] \cup [y_1(n), y_2(n)] \subseteq
\mathrm{Spec}(T_n)$ directly. -/
theorem theorem_4_of_ge_92 {n : ℕ} (hn : 92 ≤ n) {m : ℤ}
    (hm : (-SimpleGraph.transpositionUpperQuadraticEndpoint n ≤ m ∧
        m ≤ -SimpleGraph.transpositionLowerQuadraticEndpoint n) ∨
      (SimpleGraph.transpositionLowerQuadraticEndpoint n ≤ m ∧
        m ≤ SimpleGraph.transpositionUpperQuadraticEndpoint n)) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  have hpos : ∀ k : ℤ, SimpleGraph.transpositionLowerQuadraticEndpoint n ≤ k →
      k ≤ SimpleGraph.transpositionUpperQuadraticEndpoint n →
      (k : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
    intro k hk_lo hk_hi
    obtain ⟨n₁, hn1_lo, hn1_hi, hk1, hk2⟩ := exists_n1_interval (by omega) hk_lo hk_hi
    have hd31 : 31 ≤ n - n₁ := by omega
    exact mem_spectrum_of_ge_31_branch (by omega) hn1_lo hd31 hk1 hk2
  rcases hm with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hmem : ((-m : ℤ) : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
      hpos (-m) (by omega) (by omega)
    rw [Int.cast_neg, SimpleGraph.neg_mem_spectrumMultiset_transpositionGraph_iff] at hmem
    exact hmem
  · exact hpos m hlo hhi

/-! ### Kernel-verified witness checkers and small-d partition families (16 ≤ d ≤ 30) -/

private def checkPartWitness (d B : ℕ) (target : ℤ) (l : List ℕ) : Bool :=
  (l != []) &&
  l.all (fun x ↦ decide (0 < x)) &&
  decide l.SortedGE &&
  (l.sum == d) &&
  (doubleEigenFrom 0 l == 2 * target) &&
  decide (l.headD 0 ≤ B) &&
  decide (l.length ≤ B)

private lemma exists_partition_of_checkPartWitness {d B : ℕ} {target : ℤ} {l : List ℕ}
    (h : checkPartWitness d B target l = true) :
    ∃ pi : Nat.Partition d,
      pi.totalContent = target ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  simp only [checkPartWitness, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hne, hpos⟩, hsort⟩, hsum⟩, heig⟩, hhead⟩, hlen⟩
  refine ⟨partitionOfListCast l hpos hsort hsum, ?_, ?_, ?_⟩
  · have h2 : 2 * (partitionOfListCast l hpos hsort hsum).totalContent = 2 * target := by
      rw [two_mul_totalContent_eq_doubleEigenFrom, sort_parts_partitionOfListCast]
      exact heig
    omega
  · rw [firstPart_partitionOfListCast]
    exact hhead
  · rw [firstPart_conjugate_partitionOfListCast]
    exact hlen

private def coversRange (d B : ℕ) (tbl : List (ℤ × List ℕ)) (pred : ℕ → Bool) : Bool :=
  tbl.all (fun entry ↦ checkPartWitness d B entry.1 entry.2) &&
  (List.range (d + 1)).all fun r ↦
    !pred r || tbl.any fun entry ↦ (entry.1 == (r : ℤ))

private lemma exists_partition_of_coversRange {d B : ℕ} {tbl : List (ℤ × List ℕ)}
    {pred : ℕ → Bool} (hcov : coversRange d B tbl pred = true)
    {r : ℕ} (hrd : r ≤ d) (hpred : pred r = true) :
    ∃ pi : Nat.Partition d,
      pi.totalContent = (r : ℤ) ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  simp only [coversRange, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with ⟨htbl, hrange⟩
  have hmem_range : r ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
  rcases hrange r hmem_range with hfalse | ⟨entry, hentry_mem, hentry_eq⟩
  · simp [hpred] at hfalse
  · rw [← hentry_eq]
    exact exists_partition_of_checkPartWitness (htbl entry hentry_mem)

private lemma exists_int_partition_of_coversRange {d B : ℕ} {tbl : List (ℤ × List ℕ)}
    {pred : ℕ → Bool} (hcov : coversRange d B tbl pred = true) {r : ℤ}
    (hr_lo : -(d : ℤ) ≤ r) (hr_hi : r ≤ (d : ℤ)) (hpred : pred r.natAbs = true) :
    ∃ pi : Nat.Partition d,
      pi.totalContent = r ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  have hr_abs : r.natAbs ≤ d := by omega
  obtain ⟨pi, htot, h1, h2⟩ := exists_partition_of_coversRange hcov hr_abs hpred
  rcases le_or_gt 0 r with hr0 | hr_neg
  · have hcast : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr0
    rw [hcast] at htot
    exact ⟨pi, htot, h1, h2⟩
  · have hcast : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos (le_of_lt hr_neg)
    rw [hcast] at htot
    exact exists_neg_of_exists_bounds ⟨pi, htot, h1, h2⟩

private def table17 : List (ℤ × List ℕ) :=
  [(0, [7, 3, 3, 1, 1, 1, 1]), (1, [8, 3, 1, 1, 1, 1, 1, 1]),
   (2, [7, 4, 2, 1, 1, 1, 1]), (3, [6, 5, 2, 2, 1, 1]),
   (4, [8, 2, 2, 2, 1, 1, 1]), (5, [6, 5, 3, 1, 1, 1]),
   (6, [7, 5, 1, 1, 1, 1, 1]), (7, [8, 3, 2, 1, 1, 1, 1]),
   (8, [7, 4, 3, 1, 1, 1]), (9, [6, 6, 2, 1, 1, 1]),
   (10, [8, 4, 1, 1, 1, 1, 1]), (11, [8, 3, 2, 2, 1, 1]),
   (12, [6, 6, 2, 2, 1]), (13, [8, 3, 3, 1, 1, 1]),
   (14, [7, 5, 2, 2, 1]), (15, [8, 4, 2, 1, 1, 1]),
   (16, [8, 3, 3, 2, 1]), (17, [6, 5, 5, 1])]

private lemma table17_covers :
    coversRange 17 10 table17 (fun _ ↦ true) = true := by decide

private def table19 : List (ℤ × List ℕ) :=
  [(0, [7, 4, 3, 2, 1, 1, 1]), (1, [6, 6, 2, 2, 1, 1, 1]),
   (2, [6, 5, 3, 3, 1, 1]), (3, [7, 6, 1, 1, 1, 1, 1, 1]),
   (4, [6, 6, 2, 2, 2, 1]), (5, [7, 5, 3, 1, 1, 1, 1]),
   (6, [7, 5, 2, 2, 2, 1]), (7, [7, 4, 4, 2, 1, 1]),
   (8, [6, 5, 5, 1, 1, 1]), (9, [7, 6, 2, 1, 1, 1, 1]),
   (10, [6, 6, 4, 1, 1, 1]), (11, [7, 5, 3, 2, 2]),
   (12, [7, 5, 4, 1, 1, 1]), (13, [7, 6, 2, 2, 1, 1]),
   (14, [6, 5, 5, 3]), (15, [7, 7, 1, 1, 1, 1, 1]),
   (16, [6, 6, 4, 3]), (17, [6, 6, 5, 1, 1]),
   (18, [7, 6, 3, 2, 1]), (19, [7, 5, 5, 1, 1])]

private lemma table19_covers :
    coversRange 19 11 table19 (fun _ ↦ true) = true := by decide

private def table16 : List (ℤ × List ℕ) :=
  [(0, [8, 2, 1, 1, 1, 1, 1, 1]), (1, [5, 4, 4, 2, 1]),
   (2, [6, 4, 3, 1, 1, 1]), (3, [7, 4, 1, 1, 1, 1, 1]),
   (4, [7, 3, 2, 2, 1, 1]), (5, [6, 5, 2, 1, 1, 1]),
   (6, [8, 2, 2, 1, 1, 1, 1]), (8, [9, 1, 1, 1, 1, 1, 1, 1]),
   (9, [7, 3, 3, 2, 1]), (10, [8, 2, 2, 2, 1, 1]),
   (11, [7, 4, 2, 2, 1]), (12, [8, 2, 2, 2, 2]),
   (13, [8, 3, 2, 1, 1, 1]), (14, [6, 6, 2, 1, 1]),
   (15, [9, 2, 1, 1, 1, 1, 1]), (16, [8, 4, 1, 1, 1, 1])]

private lemma table16_covers :
    coversRange 16 16 table16 (fun r ↦ r != 7) = true := by decide

private def table18 : List (ℤ × List ℕ) :=
  [(0, [9, 2, 1, 1, 1, 1, 1, 1, 1]), (1, [8, 2, 2, 2, 2, 1, 1]),
   (2, [7, 4, 3, 1, 1, 1, 1]), (3, [8, 4, 1, 1, 1, 1, 1, 1]),
   (5, [8, 3, 2, 2, 1, 1, 1]), (6, [7, 4, 3, 2, 1, 1]),
   (7, [9, 2, 2, 1, 1, 1, 1, 1]), (8, [8, 3, 2, 2, 2, 1]),
   (9, [10, 1, 1, 1, 1, 1, 1, 1, 1]), (10, [7, 6, 1, 1, 1, 1, 1]),
   (11, [8, 3, 3, 2, 1, 1]), (12, [9, 2, 2, 2, 1, 1, 1]),
   (13, [8, 5, 1, 1, 1, 1, 1]), (14, [7, 5, 3, 2, 1]),
   (15, [9, 3, 2, 1, 1, 1, 1]), (17, [10, 2, 1, 1, 1, 1, 1, 1]),
   (18, [9, 4, 1, 1, 1, 1, 1])]

private lemma table18_covers :
    coversRange 18 18 table18 (fun r ↦ (r != 4) && (r != 16)) = true := by decide

private def tableA1Small : List (ℕ × ℤ × List ℕ) :=
  [(21, 11, [10, 2, 2, 2, 2, 1, 1, 1]),
   (23, 12, [10, 3, 3, 2, 2, 1, 1, 1]),
   (20, 9, [7, 6, 3, 1, 1, 1, 1]),
   (20, 11, [7, 4, 4, 4, 1]),
   (22, 10, [9, 6, 1, 1, 1, 1, 1, 1, 1]),
   (22, 12, [10, 3, 2, 2, 2, 1, 1, 1]),
   (24, 11, [10, 3, 3, 3, 2, 1, 1, 1]),
   (24, 13, [8, 5, 4, 4, 2, 1]),
   (26, 12, [11, 4, 2, 2, 2, 2, 1, 1, 1]),
   (26, 14, [10, 7, 2, 1, 1, 1, 1, 1, 1, 1]),
   (28, 13, [13, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]),
   (30, 14, [13, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1])]

private def a1SmallTargets : List (ℕ × ℤ) :=
  [(20, 9), (20, 11), (21, 11), (22, 10), (22, 12), (23, 12),
   (24, 11), (24, 13), (26, 12), (26, 14), (28, 13), (30, 14)]

private def checkAllA1Small (tbl : List (ℕ × ℤ × List ℕ)) : Bool :=
  tbl.all (fun e ↦ checkPartWitness e.1 ((e.1 + 3) / 2) e.2.1 e.2.2) &&
  a1SmallTargets.all (fun dr ↦ tbl.any fun e ↦ (e.1 == dr.1) && (e.2.1 == dr.2))

private lemma tableA1Small_covers : checkAllA1Small tableA1Small = true := by decide

private lemma exists_partition_of_a1Small {d : ℕ} {r : ℤ} (hdr : (d, r) ∈ a1SmallTargets) :
    ∃ pi : Nat.Partition d, pi.totalContent = r ∧
      firstPart pi ≤ (d + 3) / 2 ∧ firstPart pi.conjugate ≤ (d + 3) / 2 := by
  have hcov := tableA1Small_covers
  simp only [checkAllA1Small, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hcov
  obtain ⟨e, he_mem, hd_eq, hr_eq⟩ := hcov.2 (d, r) hdr
  subst hd_eq hr_eq
  exact exists_partition_of_checkPartWitness (hcov.1 e he_mem)

private lemma exists_append_one_bounds {n : ℕ} (a : ℕ) (t : List ℕ) (t₁ : ℕ) (m : ℤ) (B : ℕ)
    (a_q t₁_q : ℚ) (ha_q : (a : ℚ) = a_q) (ht_q : (t₁ : ℚ) = t₁_q)
    (ha_pos : 0 < a) (ha_ge : ∀ b ∈ t, b ≤ a) (hsum : a + t.sum + t₁ = n)
    (d : ℤ) (len : ℕ)
    (heig : (a_q * (a_q - 1) + (d : ℚ)) / 2 -
      t₁_q * ((t₁_q - 1) / 2 + ((len + 1 : ℕ) : ℚ)) = (m : ℚ))
    (hhead : a ≤ B) (hlen : len + 1 + t₁ ≤ B)
    (hd : doubleEigenFrom 1 t = d := by rfl)
    (hlen_t : t.length = len := by rfl)
    (ht_sort : t.SortedGE := by decide) (ht_pos : ∀ x ∈ t, 0 < x := by decide) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  refine exists_partition_of_append_one (a :: t) t₁ (List.cons_ne_nil a t)
    (List.sortedGE_cons.mpr ⟨ha_ge, ht_sort⟩) ?_ ?_ m ?_ B hhead ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha_pos
    · exact ht_pos x hx
  · simpa [List.sum_cons] using hsum
  · rw [listEigen_def, doubleEigenFrom_cons, hd, List.length_cons, hlen_t]
    push_cast at heig ⊢
    rw [ha_q, ht_q]
    simpa using heig
  · rw [List.length_cons, hlen_t]
    exact hlen

private lemma exists_partition_20_to_30 {d : ℕ} (hd_lo : 20 ≤ d) (hd_hi : d ≤ 30)
    {r : ℤ} (hr_lo : -(d : ℤ) ≤ r) (hr_hi : r ≤ (d : ℤ)) :
    ∃ pi : Nat.Partition d, pi.totalContent = r ∧
      firstPart pi ≤ (d + 3) / 2 ∧ firstPart pi.conjugate ≤ (d + 3) / 2 := by
  have hnonneg : ∀ u : ℤ, 0 ≤ u → u ≤ (d : ℤ) →
      ∃ pi : Nat.Partition d, pi.totalContent = u ∧
        firstPart pi ≤ (d + 3) / 2 ∧ firstPart pi.conjugate ≤ (d + 3) / 2 := by
    intro u hu0 hud
    by_cases hS1 : inS1 d u
    · obtain ⟨pi, rfl, h1, h2⟩ := lemma_1_s1_with_bounds (by omega) hS1
      exact ⟨pi, rfl, le_trans h1 (by omega), le_trans h2 (by omega)⟩
    · by_cases hS2 : inS2 d u
      · obtain ⟨pi, rfl, h1, h2⟩ := lemma_2_s2_with_bounds hd_lo hS2
        exact ⟨pi, rfl, le_trans h1 (by omega), le_trans h2 (by omega)⟩
      · by_cases hA2 : inA2 d u
        · exact lemma_4_a2_with_bounds (by omega) hA2
        · rw [inS1_iff] at hS1
          rw [inS2_iff] at hS2
          rw [inA2_iff] at hA2
          rcases Nat.even_or_odd d with hd_even | hd_odd
          · have hnot : ¬ Odd d := Nat.not_odd_iff_even.mpr hd_even
            simp only [hnot, ↓reduceIte] at hS1 hS2
            obtain ⟨k, hk_eq⟩ := hd_even
            obtain rfl : d = 2 * k := by omega
            have hk_bounds : 10 ≤ k ∧ k ≤ 15 := by omega
            have hu_cases : u = (k : ℤ) - 1 ∨ u = (k : ℤ) ∨ u = (k : ℤ) + 1 := by omega
            rcases hu_cases with hu1 | hu2 | hu3
            · refine exists_partition_of_a1Small ?_
              rcases (by omega : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
                rfl | rfl | rfl | rfl | rfl | rfl
              all_goals rw [hu1]; simp [a1SmallTargets]
            · have huq : (u : ℚ) = (k : ℚ) := by exact_mod_cast hu2
              refine exists_append_one_bounds (k + 1) [] (k - 1) u ((2 * k + 3) / 2)
                ((k : ℚ) + 1) ((k : ℚ) - 1) (by push_cast; ring)
                (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                (by omega) (by simp) (by simp; omega) 0 0 ?_ (by omega) (by omega)
              rw [huq]; push_cast; ring
            · by_cases hk14 : 14 ≤ k
              · have huq : (u : ℚ) = (k : ℚ) + 1 := by exact_mod_cast hu3
                refine exists_append_one_bounds (k - 6) [8, 3, 3, 3, 2] (k - 13) u
                  ((2 * k + 3) / 2) ((k : ℚ) - 6) ((k : ℚ) - 13)
                  (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                  (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                  (by omega) (by simp; omega) (by simp; omega) (-14) 5 ?_
                  (by omega) (by omega)
                rw [huq]; push_cast; ring
              · refine exists_partition_of_a1Small ?_
                rcases (by omega : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13) with
                  rfl | rfl | rfl | rfl
                all_goals rw [hu3]; simp [a1SmallTargets]
          · simp only [hd_odd, ↓reduceIte] at hS1 hS2
            obtain ⟨k, rfl⟩ := hd_odd
            have hk_bounds : 10 ≤ k ∧ k ≤ 14 := by omega
            have hu_cases : u = (k : ℤ) + 1 ∨ u = (k : ℤ) + 2 ∨ u = (k : ℤ) + 3 := by omega
            rcases hu_cases with hu1 | hu2 | hu3
            · by_cases hk12 : 12 ≤ k
              · have huq : (u : ℚ) = (k : ℚ) + 1 := by exact_mod_cast hu1
                refine exists_append_one_bounds (k - 5) [7, 4, 3, 3] (k - 11) u
                  ((2 * k + 1 + 3) / 2) ((k : ℚ) - 5) ((k : ℚ) - 11)
                  (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                  (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                  (by omega) (by simp; omega) (by simp; omega) (-6) 4 ?_
                  (by omega) (by omega)
                rw [huq]; push_cast; ring
              · refine exists_partition_of_a1Small ?_
                rcases (by omega : k = 10 ∨ k = 11) with rfl | rfl
                all_goals rw [hu1]; simp [a1SmallTargets]
            · have huq : (u : ℚ) = (k : ℚ) + 2 := by exact_mod_cast hu2
              refine exists_append_one_bounds k [4] (k - 3) u ((2 * k + 1 + 3) / 2)
                (k : ℚ) ((k : ℚ) - 3) rfl
                (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                (by omega) (by simp; omega) (by simp; omega) 4 1 ?_ (by omega) (by omega)
              rw [huq]; push_cast; ring
            · have huq : (u : ℚ) = (k : ℚ) + 3 := by exact_mod_cast hu3
              refine exists_append_one_bounds (k - 1) [5, 2] (k - 5) u ((2 * k + 1 + 3) / 2)
                ((k : ℚ) - 1) ((k : ℚ) - 5)
                (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
                (by omega) (by simp; omega) (by simp; omega) 4 2 ?_ (by omega) (by omega)
              rw [huq]; push_cast; ring
  rcases le_or_gt 0 r with hr0 | hr_neg
  · exact hnonneg r hr0 hr_hi
  · exact exists_neg_of_exists_bounds (hnonneg (-r) (by omega) (by omega))

private def tableSpecialBoundary : List (ℕ × ℤ × ℕ × List ℕ) :=
  [(48, 473, 31, [8, 5, 2, 2]), (48, 487, 31, [10, 3, 3, 1]),
   (49, 505, 32, [9, 3, 3, 1, 1]), (49, 519, 32, [11, 2, 1, 1, 1, 1]),
   (48, 401, 29, [6, 5, 5, 3]), (48, 413, 29, [9, 5, 2, 1, 1, 1]),
   (48, 421, 29, [8, 7, 2, 2]), (48, 433, 31, [6, 3, 2, 2, 1, 1, 1, 1]),
   (49, 431, 30, [9, 3, 3, 1, 1, 1, 1]), (49, 443, 30, [11, 2, 1, 1, 1, 1, 1, 1]),
   (49, 451, 30, [11, 3, 1, 1, 1, 1, 1]), (49, 463, 30, [11, 4, 2, 1, 1]),
   (50, 462, 31, [10, 2, 2, 1, 1, 1, 1, 1]), (50, 474, 31, [10, 3, 2, 2, 1, 1]),
   (50, 482, 31, [10, 5, 1, 1, 1, 1]), (50, 494, 31, [10, 6, 2, 1]),
   (51, 494, 32, [9, 4, 2, 1, 1, 1, 1]), (51, 506, 32, [9, 5, 2, 2, 1]),
   (51, 514, 32, [11, 2, 2, 2, 1, 1]), (51, 526, 32, [11, 4, 2, 2]),
   (52, 527, 33, [10, 3, 1, 1, 1, 1, 1, 1]), (52, 539, 33, [10, 3, 3, 1, 1, 1]),
   (52, 547, 33, [12, 1, 1, 1, 1, 1, 1, 1]), (52, 559, 33, [12, 2, 2, 1, 1, 1]),
   (53, 561, 34, [11, 1, 1, 1, 1, 1, 1, 1, 1]), (53, 573, 34, [9, 6, 1, 1, 1, 1]),
   (53, 581, 34, [11, 2, 2, 2, 2]), (53, 593, 34, [11, 5, 1, 1, 1]),
   (54, 596, 35, [7, 7, 2, 1, 1, 1]), (54, 608, 35, [10, 4, 2, 1, 1, 1]),
   (54, 616, 35, [11, 3, 2, 1, 1, 1]), (54, 628, 35, [12, 3, 1, 1, 1, 1]),
   (55, 632, 36, [10, 2, 2, 2, 1, 1, 1]), (55, 644, 36, [11, 2, 2, 1, 1, 1, 1]),
   (55, 652, 36, [9, 7, 1, 1, 1]), (55, 664, 36, [12, 2, 2, 2, 1])]

private def checkSpecialEntry (e : ℕ × ℤ × ℕ × List ℕ) : Bool :=
  let n := e.1
  let target := e.2.1
  let n1 := e.2.2.1
  let p := e.2.2.2
  decide (0 < n1) && decide (n1 ≤ n) &&
  checkPartWitness (n - n1) n1 (target + ((n - n1 : ℕ) : ℤ) - (n1.choose 2 : ℤ)) p

private def specialTargets : List (ℕ × ℤ) :=
  [(48, 473), (48, 487), (49, 505), (49, 519)] ++
  ([48, 49, 50, 51, 52, 53, 54, 55].flatMap fun n ↦
    ([(-16 : ℤ), -4, 4, 16].map fun r ↦
      (n, (((n - 18).choose 2 : ℕ) : ℤ) + r - 18)))

private def checkAllSpecial (tbl : List (ℕ × ℤ × ℕ × List ℕ)) : Bool :=
  tbl.all checkSpecialEntry &&
  specialTargets.all (fun nm ↦ tbl.any fun e ↦ (e.1 == nm.1) && (e.2.1 == nm.2))

private lemma tableSpecialBoundary_covers : checkAllSpecial tableSpecialBoundary = true := by
  decide

private lemma mem_spectrum_of_specialTarget {n : ℕ} {m : ℤ} (hnm : (n, m) ∈ specialTargets) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  have hcov := tableSpecialBoundary_covers
  simp only [checkAllSpecial, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hcov
  obtain ⟨e, he_mem, hn_eq, hm_eq⟩ := hcov.2 (n, m) hnm
  have hentry := hcov.1 e he_mem
  simp only [checkSpecialEntry, Bool.and_eq_true, decide_eq_true_eq] at hentry
  rcases hentry with ⟨⟨hn1_pos, hn1_le⟩, hpart⟩
  obtain ⟨pi_rest, htot, hfirst, -⟩ := exists_partition_of_checkPartWitness hpart
  have hsum : e.2.2.1 + (e.1 - e.2.2.1) = e.1 := by omega
  have hspec := mem_spectrum_of_consPart e.2.2.1 hn1_pos pi_rest hfirst hsum
  have hval : (e.2.2.1.choose 2 : ℤ) + pi_rest.totalContent - ((e.1 - e.2.2.1 : ℕ) : ℤ) =
      e.2.1 := by
    rw [htot]
    omega
  rw [hval, hn_eq, hm_eq] at hspec
  exact hspec

private lemma interval_mem_spectrum_of_n1 {n n₁ : ℕ} (hn : 48 ≤ n)
    (hn1_lo : (n + 2) / 3 + 1 ≤ n₁) (hn1_hi : n₁ ≤ (2 * n + 1) / 3) {m : ℤ}
    (hm_lo : (n₁.choose 2 : ℤ) - 2 * ((n - n₁ : ℕ) : ℤ) ≤ m)
    (hm_hi : m ≤ (n₁.choose 2 : ℤ)) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  by_cases hd31 : 31 ≤ n - n₁
  · exact mem_spectrum_of_ge_31_branch hn hn1_lo hd31 hm_lo hm_hi
  · set d : ℕ := n - n₁
    have hd_lo : 16 ≤ d := by omega
    have hd_hi : d ≤ 30 := by omega
    have hsum : n₁ + d = n := by omega
    have hn1_pos : 0 < n₁ := by omega
    have hbound : (d + 3) / 2 ≤ n₁ := by omega
    set r : ℤ := m - ((n₁.choose 2 : ℤ) - (d : ℤ))
    have hr_lo : -(d : ℤ) ≤ r := by omega
    have hr_hi : r ≤ (d : ℤ) := by omega
    have hm_eq : (n₁.choose 2 : ℤ) + r - (d : ℤ) = m := by omega
    by_cases hd20 : 20 ≤ d
    · obtain ⟨pi₁, htot, hfirst, -⟩ := exists_partition_20_to_30 hd20 hd_hi hr_lo hr_hi
      have hspec := mem_spectrum_of_consPart n₁ hn1_pos pi₁ (le_trans hfirst hbound) hsum
      rwa [htot, hm_eq] at hspec
    · have hd_cases : d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 := by omega
      rcases hd_cases with hd16 | hd17 | hd18 | hd19
      · have hn_48_49 : n = 48 ∨ n = 49 := by omega
        have hn1_16 : 16 ≤ n₁ := by omega
        by_cases hr7 : r.natAbs = 7
        · refine mem_spectrum_of_specialTarget ?_
          simp only [specialTargets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          left
          rcases hn_48_49 with rfl | rfl
          · have hn1_eq : n₁ = 32 := by omega
            have hr_cases : r = -7 ∨ r = 7 := by omega
            rcases hr_cases with hr_val | hr_val
            · have hm_val : m = 473 := by rw [← hm_eq, hn1_eq, hd16, hr_val]; decide
              rw [hm_val]; decide
            · have hm_val : m = 487 := by rw [← hm_eq, hn1_eq, hd16, hr_val]; decide
              rw [hm_val]; decide
          · have hn1_eq : n₁ = 33 := by omega
            have hr_cases : r = -7 ∨ r = 7 := by omega
            rcases hr_cases with hr_val | hr_val
            · have hm_val : m = 505 := by rw [← hm_eq, hn1_eq, hd16, hr_val]; decide
              rw [hm_val]; decide
            · have hm_val : m = 519 := by rw [← hm_eq, hn1_eq, hd16, hr_val]; decide
              rw [hm_val]; decide
        · have hr_lo' : -((16 : ℕ) : ℤ) ≤ r := by omega
          have hr_hi' : r ≤ ((16 : ℕ) : ℤ) := by omega
          obtain ⟨pi₁, htot, hfirst, -⟩ := exists_int_partition_of_coversRange table16_covers
            hr_lo' hr_hi' (by simp [hr7])
          have hsum' : n₁ + 16 = n := by omega
          have hspec := mem_spectrum_of_consPart n₁ hn1_pos pi₁ (le_trans hfirst hn1_16) hsum'
          have hm_eq' : (n₁.choose 2 : ℤ) + pi₁.totalContent - ((16 : ℕ) : ℤ) = m := by
            rw [htot]; omega
          rwa [hm_eq'] at hspec
      · have hr_lo' : -((17 : ℕ) : ℤ) ≤ r := by omega
        have hr_hi' : r ≤ ((17 : ℕ) : ℤ) := by omega
        obtain ⟨pi₁, htot, hfirst, -⟩ := exists_int_partition_of_coversRange table17_covers
          hr_lo' hr_hi' rfl
        have hn1_10 : 10 ≤ n₁ := by omega
        have hsum' : n₁ + 17 = n := by omega
        have hspec := mem_spectrum_of_consPart n₁ hn1_pos pi₁ (le_trans hfirst hn1_10) hsum'
        have hm_eq' : (n₁.choose 2 : ℤ) + pi₁.totalContent - ((17 : ℕ) : ℤ) = m := by
          rw [htot]; omega
        rwa [hm_eq'] at hspec
      · have hn_range : 48 ≤ n ∧ n ≤ 55 := by omega
        have hn1_18 : 18 ≤ n₁ := by omega
        by_cases hr_ex : r.natAbs = 4 ∨ r.natAbs = 16
        · refine mem_spectrum_of_specialTarget ?_
          have hn1_eq : n₁ = n - 18 := by omega
          have hm_expr : m = (((n - 18).choose 2 : ℕ) : ℤ) + r - 18 := by
            rw [← hm_eq, hn1_eq, hd18]
            ring
          rw [hm_expr]
          simp only [specialTargets, List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_cons, List.not_mem_nil, or_false]
          right
          refine ⟨n, by omega, r, by omega, rfl⟩
        · have hr_lo' : -((18 : ℕ) : ℤ) ≤ r := by omega
          have hr_hi' : r ≤ ((18 : ℕ) : ℤ) := by omega
          have hpred : ((r.natAbs != 4) && (r.natAbs != 16)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
            omega
          obtain ⟨pi₁, htot, hfirst, -⟩ := exists_int_partition_of_coversRange table18_covers
            hr_lo' hr_hi' hpred
          have hsum' : n₁ + 18 = n := by omega
          have hspec := mem_spectrum_of_consPart n₁ hn1_pos pi₁ (le_trans hfirst hn1_18) hsum'
          have hm_eq' : (n₁.choose 2 : ℤ) + pi₁.totalContent - ((18 : ℕ) : ℤ) = m := by
            rw [htot]; omega
          rwa [hm_eq'] at hspec
      · have hr_lo' : -((19 : ℕ) : ℤ) ≤ r := by omega
        have hr_hi' : r ≤ ((19 : ℕ) : ℤ) := by omega
        obtain ⟨pi₁, htot, hfirst, -⟩ := exists_int_partition_of_coversRange table19_covers
          hr_lo' hr_hi' rfl
        have hn1_11 : 11 ≤ n₁ := by omega
        have hsum' : n₁ + 19 = n := by omega
        have hspec := mem_spectrum_of_consPart n₁ hn1_pos pi₁ (le_trans hfirst hn1_11) hsum'
        have hm_eq' : (n₁.choose 2 : ℤ) + pi₁.totalContent - ((19 : ℕ) : ℤ) = m := by
          rw [htot]; omega
        rwa [hm_eq'] at hspec

/-! ### Main Theorem 4 (all n ≥ 48) and Section 5 Conjecture Reductions -/

/-- **Positive quadratic spectral segment `[y₁(n), y₂(n)]`**: for all `n ≥ 48` and every integer `m`
with `transpositionLowerQuadraticEndpoint n ≤ m ≤ transpositionUpperQuadraticEndpoint n`, `(m : ℝ)`
belongs to the adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem theorem_4_pos {n : ℕ} (hn : 48 ≤ n) {m : ℤ}
    (hm_lo : SimpleGraph.transpositionLowerQuadraticEndpoint n ≤ m)
    (hm_hi : m ≤ SimpleGraph.transpositionUpperQuadraticEndpoint n) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  obtain ⟨n₁, hn1_lo, hn1_hi, hm1, hm2⟩ := exists_n1_interval hn hm_lo hm_hi
  exact interval_mem_spectrum_of_n1 hn hn1_lo hn1_hi hm1 hm2

/-- **Symmetric quadratic-length spectral segments**: for all `n ≥ 48`, every integer `m` in
`[-y₂(n), -y₁(n)] ∪ [y₁(n), y₂(n)]` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem theorem_4 {n : ℕ} (hn : 48 ≤ n) {m : ℤ}
    (hm : (-SimpleGraph.transpositionUpperQuadraticEndpoint n ≤ m ∧
        m ≤ -SimpleGraph.transpositionLowerQuadraticEndpoint n) ∨
      (SimpleGraph.transpositionLowerQuadraticEndpoint n ≤ m ∧
        m ≤ SimpleGraph.transpositionUpperQuadraticEndpoint n)) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  rcases hm with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hmem : ((-m : ℤ) : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
      theorem_4_pos hn (by omega) (by omega)
    rw [Int.cast_neg, SimpleGraph.neg_mem_spectrumMultiset_transpositionGraph_iff] at hmem
    exact hmem
  · exact theorem_4_pos hn hlo hhi

/-- **Conditional conjecture reduction**: if `SimpleGraph.TranspositionGapConjecture` holds, then
`SimpleGraph.TranspositionQuadraticSpectrumConjecture` holds. -/
theorem section_5_conjecture_reduction :
    SimpleGraph.TranspositionGapConjecture →
      SimpleGraph.TranspositionQuadraticSpectrumConjecture :=
  fun hGap ↦
    SimpleGraph.transpositionQuadraticSpectrumConjecture_of_forall_ge
      (N := 48) (fun _ hn _ ↦ theorem_3 (le_trans (by decide) hn)) hGap
      (fun _ hn _ ↦ theorem_4_pos hn)

/-- **Pointwise conjecture reduction from `n ≥ 48`**: if
`SimpleGraph.TranspositionGapConjectureAt n` holds for all `n ≥ 48`, then
`SimpleGraph.TranspositionQuadraticSpectrumConjectureAt n` holds for all `n ≥ 48`. -/
theorem section_5_conjecture_reduction_from_48
    (hGap : ∀ n : ℕ, 48 ≤ n → SimpleGraph.TranspositionGapConjectureAt n) :
    ∀ n : ℕ, 48 ≤ n → SimpleGraph.TranspositionQuadraticSpectrumConjectureAt n :=
  fun n hn ↦
    SimpleGraph.transpositionQuadraticSpectrumConjectureAt_of_segments
      (fun _ ↦ theorem_3 (le_trans (by decide) hn)) (hGap n hn) (fun _ ↦ theorem_4_pos hn)

/-! ### Source Proof-Gap Counterexample (7 ∉ Spec(T₁₆) at n = 48, n₁ = 32) -/

private lemma doubleEigenFrom_le_of_forall_le (M : ℕ) :
    ∀ (idx : ℕ) (t : List ℕ), (∀ x ∈ t, x ≤ M) →
      doubleEigenFrom idx t ≤ (t.sum : ℤ) * ((M : ℤ) - 2 * (idx : ℤ) - 1)
  | idx, [], _ => by simp
  | idx, a :: t', hle => by
    have ha : (a : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (hle a (by simp))
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
    have ht0 : (0 : ℤ) ≤ (t'.sum : ℤ) := Int.natCast_nonneg t'.sum
    have ht' : ∀ x ∈ t', x ≤ M := fun x hx ↦ hle x (by simp [hx])
    have ih := doubleEigenFrom_le_of_forall_le M (idx + 1) t' ht'
    rw [doubleEigenFrom_cons, List.sum_cons]
    push_cast at ht0 ih ⊢
    nlinarith

private lemma neg_mul_le_doubleEigenFrom :
    ∀ (idx : ℕ) (t : List ℕ), (∀ x ∈ t, 0 < x) →
      -(t.sum : ℤ) * (2 * (idx : ℤ) + (t.sum : ℤ) - 1) ≤ doubleEigenFrom idx t
  | idx, [], _ => by simp
  | idx, a :: t', hpos => by
    have ha : (1 : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr (hpos a (by simp))
    have ht0 : (0 : ℤ) ≤ (t'.sum : ℤ) := Int.natCast_nonneg t'.sum
    have ht' : ∀ x ∈ t', 0 < x := fun x hx ↦ hpos x (by simp [hx])
    have ih := neg_mul_le_doubleEigenFrom (idx + 1) t' ht'
    rw [doubleEigenFrom_cons, List.sum_cons]
    push_cast at ht0 ih ⊢
    nlinarith

private def canReachAux (idx : ℕ) (curDouble : ℤ) (rec : ℕ → ℤ → Bool) : ℕ → Bool
  | 0 => false
  | a + 1 =>
    rec (a + 1) (curDouble + ((a + 1 : ℕ) : ℤ) * (((a + 1 : ℕ) : ℤ) - 2 * (idx : ℤ) - 1)) ||
    canReachAux idx curDouble rec a

private lemma canReachAux_of_mem {idx : ℕ} {curDouble : ℤ} {rec : ℕ → ℤ → Bool} :
    ∀ {hi a : ℕ}, 1 ≤ a → a ≤ hi →
      rec a (curDouble + (a : ℤ) * ((a : ℤ) - 2 * (idx : ℤ) - 1)) = true →
      canReachAux idx curDouble rec hi = true
  | 0, a, ha1, hahi, _ => by omega
  | k + 1, a, ha1, hahi, hrec => by
    rw [canReachAux, Bool.or_eq_true]
    rcases eq_or_lt_of_le hahi with rfl | hlt
    · exact Or.inl hrec
    · exact Or.inr (canReachAux_of_mem ha1 (by omega) hrec)

private def canReach : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, remSum, curDouble, target2 => (remSum == 0) && (curDouble == target2)
  | fuel + 1, idx, prev, remSum, curDouble, target2 =>
    if remSum == 0 then
      curDouble == target2
    else
      let hi := min prev remSum
      if curDouble + (remSum : ℤ) * ((hi : ℤ) - 2 * (idx : ℤ) - 1) < target2 then
        false
      else if target2 < curDouble - (remSum : ℤ) * (2 * (idx : ℤ) + (remSum : ℤ) - 1) then
        false
      else
        canReachAux idx curDouble
          (fun prev' cur' ↦ canReach fuel (idx + 1) prev' (remSum - prev') cur' target2) hi

private lemma canReach_of_list :
    ∀ (t : List ℕ) (fuel idx prev : ℕ) (curDouble target2 : ℤ),
      t.sum ≤ fuel →
      (∀ x ∈ t, 0 < x) →
      t.SortedGE →
      (∀ x ∈ t, x ≤ prev) →
      curDouble + doubleEigenFrom idx t = target2 →
      canReach fuel idx prev t.sum curDouble target2 = true
  | [], 0, _, _, curDouble, target2, _, _, _, _, heig => by
    simp only [List.sum_nil, doubleEigenFrom_nil, add_zero] at heig ⊢
    simp [canReach, heig]
  | [], fuel + 1, _, _, curDouble, target2, _, _, _, _, heig => by
    simp only [List.sum_nil, doubleEigenFrom_nil, add_zero] at heig ⊢
    simp [canReach, heig]
  | a :: t', 0, _, _, _, _, hfuel, hpos, _, _, _ => by
    have ha : 0 < a := hpos a (by simp)
    simp only [List.sum_cons] at hfuel
    omega
  | a :: t', fuel + 1, idx, prev, curDouble, target2, hfuel, hpos, hsort, hprev, heig => by
    have ha_pos : 0 < a := hpos a (by simp)
    have hsum_ne : (a :: t').sum ≠ 0 := by
      simp only [List.sum_cons]
      omega
    have hsum_beq : ¬ (((a :: t').sum == 0) = true) := fun h ↦ hsum_ne (beq_iff_eq.mp h)
    set hi : ℕ := min prev (a :: t').sum
    have hle_hi : ∀ x ∈ a :: t', x ≤ hi := fun x hx ↦
      le_min (hprev x hx) (List.le_sum_of_mem hx)
    have hub := doubleEigenFrom_le_of_forall_le hi idx (a :: t') hle_hi
    have hlb := neg_mul_le_doubleEigenFrom idx (a :: t') hpos
    have hnot_lt1 :
        ¬ (curDouble + ((a :: t').sum : ℤ) * ((hi : ℤ) - 2 * (idx : ℤ) - 1) < target2) := by
      linarith
    have hnot_lt2 :
        ¬ (target2 < curDouble - ((a :: t').sum : ℤ) *
          (2 * (idx : ℤ) + ((a :: t').sum : ℤ) - 1)) := by
      linarith
    rw [canReach, ite_eq_right (fun h ↦ absurd h hsum_beq),
      ite_eq_right hnot_lt1, ite_eq_right hnot_lt2]
    refine canReachAux_of_mem ha_pos (hle_hi a (by simp)) ?_
    have hrem : (a :: t').sum - a = t'.sum := by
      simp only [List.sum_cons]
      omega
    rw [hrem]
    refine canReach_of_list t' fuel (idx + 1) a
      (curDouble + (a : ℤ) * ((a : ℤ) - 2 * (idx : ℤ) - 1)) target2
      (by simp only [List.sum_cons] at hfuel; omega)
      (fun x hx ↦ hpos x (by simp [hx]))
      (List.sortedGE_cons.mp hsort).2
      (List.sortedGE_cons.mp hsort).1
      ?_
    rw [doubleEigenFrom_cons] at heig
    omega

private lemma canReach_16_7_false : canReach 16 0 16 16 0 14 = false := by decide

/-- **Counterexample to $7 \in \mathrm{Spec}(T_{16})$**: no integer partition of `16` has total
content `7`, so `(7 : ℝ)` does not belong to the adjacency spectrum of
`SimpleGraph.transpositionGraph 16`. -/
theorem erratum_seven_notMem_spectrum_transpositionGraph_16 :
    (7 : ℝ) ∉ (SimpleGraph.transpositionGraph 16).spectrumMultiset := by
  intro hmem
  rw [SimpleGraph.mem_spectrumMultiset_transpositionGraph_iff] at hmem
  obtain ⟨pi, hpi⟩ := hmem
  have hpi7 : pi.totalContent = 7 := by exact_mod_cast hpi
  set l : List ℕ := pi.parts.sort (· ≥ ·)
  have hl_sum : l.sum = 16 := pi.sum_sort_parts
  have hreach : canReach 16 0 16 l.sum 0 14 = true := by
    refine canReach_of_list l 16 0 16 0 14
      (by omega)
      (fun x hx ↦ pi.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
      (Multiset.pairwise_sort pi.parts (· ≥ ·)).sortedGE
      (fun x hx ↦ le_trans (List.le_sum_of_mem hx) (by omega))
      ?_
    have h2 := two_mul_totalContent_eq_doubleEigenFrom pi
    change 2 * pi.totalContent = doubleEigenFrom 0 l at h2
    omega
  rw [hl_sum, canReach_16_7_false] at hreach
  exact Bool.false_ne_true hreach

/-- **Formal counterexample to the $n - n_1 \ge 31$ step for $48 \le n \le 91$**: at $n = 48$ and
$n_1 = \lfloor (2 \cdot 48 + 1) / 3 \rfloor = 32$, we have $n - n_1 = 16 < 31$, and the linear
segment $[-16, 16]$ fails to lie in $\mathrm{Spec}(T_{16})$ since
$7 \notin \mathrm{Spec}(T_{16})$. -/
theorem erratum_theorem_4_proof_gap_at_48 :
    48 - (2 * 48 + 1) / 3 < 31 ∧
      ¬ (∀ m : ℤ, -((48 - (2 * 48 + 1) / 3 : ℕ) : ℤ) ≤ m →
        m ≤ ((48 - (2 * 48 + 1) / 3 : ℕ) : ℤ) →
        (m : ℝ) ∈ (SimpleGraph.transpositionGraph (48 - (2 * 48 + 1) / 3)).spectrumMultiset) := by
  refine ⟨by decide, fun h ↦ ?_⟩
  have hmem := h 7 (by decide) (by decide)
  change (7 : ℝ) ∈ (SimpleGraph.transpositionGraph 16).spectrumMultiset at hmem
  exact erratum_seven_notMem_spectrum_transpositionGraph_16 hmem

/-! ### Concrete Non-Vacuity Witnesses at n = 31 and n = 48 -/

/-- Concrete non-vacuity witness for `theorem_3` at the sharp threshold `n = 31`: every integer
`m ∈ [-31, 31]` lies in `Spec(T₃₁)`. -/
theorem theorem_3_witness_31 (m : ℤ) (hm_lo : -31 ≤ m) (hm_hi : m ≤ 31) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph 31).spectrumMultiset :=
  theorem_3 le_rfl hm_lo hm_hi

/-- Concrete non-vacuity witness for `theorem_4` at the sharp threshold `n = 48`: every integer
`m ∈ [-496, -74] ∪ [74, 496]` lies in `Spec(T₄₈)`. -/
theorem theorem_4_witness_48 (m : ℤ)
    (hm : (-496 ≤ m ∧ m ≤ -74) ∨ (74 ≤ m ∧ m ≤ 496)) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph 48).spectrumMultiset := by
  rw [← SimpleGraph.transpositionLowerQuadraticEndpoint_48,
    ← SimpleGraph.transpositionUpperQuadraticEndpoint_48] at hm
  exact theorem_4 le_rfl hm

end Papers.arxiv_2404_00410
