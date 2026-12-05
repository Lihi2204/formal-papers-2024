module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Counting of surfaces and computational complexity in column sums of symmetric group
   character tables", arXiv:2406.17613 (v1), https://arxiv.org/abs/2406.17613v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17613.LowerBounds

import PaperLib.Data.Nat.DoubleFactorial

/-!
# Specializations, Integrality, Partition Extremal Problems, and Benchmark Tables

This module formalizes Sections 6.3.1, 6.3.2, and the concrete benchmark tables and partition
multiplicity problems in Sections 6.3.3–6.4 of `arXiv:2406.17613v1` under standard Lean axioms on
canonical shared carriers (`Nat.Partition`, `twoOnePartition`, `classStructureConstant`,
`columnSum`, `columnSumNat`, and `twoOneColumnSumNat`):

1. **Rectangular partitions and factorial divisibility**: `rectPartition` ($[c^m] \vdash c m$),
   parity-count specializations, and `pow_mul_factorial_dvd_factorial_mul` ($a^k k! \mid (a k)!$).
2. **Odd-cycle specializations (Section 6.3.1)**:
   - Single odd cycle $\lambda = [n]$ (`\eqref{BSOddCyc}`): `twoOneColumnSumNat_indiscrete_odd`,
     `columnSumNat_lowerBound_indiscrete_odd`, `columnSum_lowerBound_indiscrete_odd`.
   - Uniform odd cycles $\lambda = [a^p]$ (`\eqref{k-decomp}`, `\eqref{BPowOddCyc}`,
     `\eqref{interme}`): `choose_two_mul_mul_doubleFactorial_mul_pow`,
     `classStructureConstant_muEll_splitting_rect_odd`, `pow_mul_factorial_dvd_rect_odd`,
     `twoOneColumnSumNat_rect_odd`, `columnSumNat_lowerBound_rect_odd`,
     `columnSum_lowerBound_rect_odd`.
   - General odd-part partitions (`\eqref{a-odd}`, `\eqref{muOdd}`, `\eqref{eq:GenBoundOdd}`):
     `classStructureConstant_muEll_splitting_of_all_odd`, `columnSum_lowerBound_all_odd`.
3. **Even-cycle specializations (Section 6.3.2)**:
   - Single even cycle vanishing: `twoOneColumnSumNat_indiscrete_even`.
   - Uniform even cycles $\lambda = [b^q]$ (`\eqref{p:2even}`, `g_{b,q}(k)`, $b \ge 4$ integrality,
     and the $b = 2$ double-factorial reduction $t_k$):
     `classStructureConstant_muEll_splitting_rect_even_zero`,
     `classStructureConstant_muEll_splitting_rect_even`, `twoOneColumnSumNat_rect_even`,
     `columnSum_lowerBound_rect_even`, `pow_mul_factorial_dvd_rect_even`,
     `twoOneColumnSumNat_rect_even_of_four_le`, `rect_two_even_term_eq_nat`,
     `twoOneColumnSumNat_rect_two_even`, `columnSumNat_lowerBound_rect_two_even`.
   - General even-part partitions (`\eqref{b-even}`, `\eqref{muEven}`, `\eqref{eq:GenBoundEven}`):
     `classStructureConstant_muEll_splitting_of_all_even`, `columnSum_lowerBound_all_even`.
4. **Problems 1–2 and Tables 1–4 benchmarks**:
   `prodPartMultiplicity`, `maxProdPartMultiplicity`, `prodHalfPartMultiplicity`,
   `maxProdHalfPartMultiplicity`, and concrete checks (`table1_single_odd_cycle_benchmarks`,
   `table2_rect_odd_benchmarks`, `table3_two_two_benchmark`, `table3_two_two_one_one_benchmark`).

## Main declarations

- `Papers.arxiv_2406_17613.rectPartition`,
  `Papers.arxiv_2406_17613.pow_mul_factorial_dvd_factorial_mul`.
- `Papers.arxiv_2406_17613.twoOneColumnSumNat_indiscrete_odd`,
  `Papers.arxiv_2406_17613.columnSumNat_lowerBound_indiscrete_odd`,
  `Papers.arxiv_2406_17613.twoOneColumnSumNat_rect_odd`,
  `Papers.arxiv_2406_17613.columnSum_lowerBound_rect_odd`,
  `Papers.arxiv_2406_17613.columnSum_lowerBound_all_odd`.
- `Papers.arxiv_2406_17613.twoOneColumnSumNat_indiscrete_even`,
  `Papers.arxiv_2406_17613.twoOneColumnSumNat_rect_even`,
  `Papers.arxiv_2406_17613.columnSumNat_lowerBound_rect_even_of_four_le`,
  `Papers.arxiv_2406_17613.rect_two_even_term_eq_nat`,
  `Papers.arxiv_2406_17613.columnSumNat_lowerBound_rect_two_even`,
  `Papers.arxiv_2406_17613.columnSum_lowerBound_all_even`.
- `Papers.arxiv_2406_17613.prodPartMultiplicity`,
  `Papers.arxiv_2406_17613.maxProdPartMultiplicity`,
  `Papers.arxiv_2406_17613.prodHalfPartMultiplicity`,
  `Papers.arxiv_2406_17613.maxProdHalfPartMultiplicity`,
  `Papers.arxiv_2406_17613.table1_single_odd_cycle_benchmarks`,
  `Papers.arxiv_2406_17613.table2_rect_odd_benchmarks`,
  `Papers.arxiv_2406_17613.table3_two_two_benchmark`,
  `Papers.arxiv_2406_17613.table3_two_two_one_one_benchmark`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Section 6.3.1 (lines 2160–2422, `\eqref{BSOddCyc}`, `\eqref{k-decomp}`, `\eqref{BPowOddCyc}`,
    `\eqref{interme}`, `\eqref{a-odd}`, `\eqref{muOdd}`, `\eqref{eq:GenBoundOdd}`, Tables 1–2
    `\label{tab:singlecycl}`): single odd cycle, uniform odd cycles,
    general odd-part partitions, and Tables 1–2 benchmarks.
  - Section 6.3.2 (lines 2425–2614, `\eqref{p:2even}`, `\eqref{b-even}`, `\eqref{muEven}`,
    `\eqref{eq:GenBoundEven}`): uniform even cycles (including $b \ge 4$ integrality and $b = 2$
    double-factorial reduction) and general even-part partitions.
  - Sections 6.3.3–6.4 and Appendix B.4 (lines 2795–2799, 2828–2867, 3681, Tables 3–4
    `\label{tab:cmulam}`): Problems 1–2 and Table 3 benchmarks.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv
open scoped BigOperators Nat

/-! ### 1. Rectangular Partitions and Factorial Divisibility -/

/-- The uniform rectangular partition $[c^m] \vdash c m$ consisting of $m$ parts equal to
$c > 0$. -/
def rectPartition (c m : ℕ) (hc : 0 < c) : (c * m).Partition :=
  { parts := Multiset.replicate m c
    parts_pos := fun hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact hc
    parts_sum := by simp [Multiset.sum_replicate, smul_eq_mul, mul_comm] }

/-- The multiset of parts of `rectPartition c m hc` consists of `m` copies of `c`. -/
@[simp, grind =]
theorem rectPartition_parts (c m : ℕ) (hc : 0 < c) :
    (rectPartition c m hc).parts = Multiset.replicate m c := rfl

/-- The number of parts of `rectPartition c m hc` is `m`. -/
theorem card_parts_rectPartition (c m : ℕ) (hc : 0 < c) :
    (rectPartition c m hc).parts.card = m := by
  simp

private lemma oddPartCount_rectPartition_of_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    oddPartCount (rectPartition a p ha.pos) = p := by
  rw [oddPartCount_def, rectPartition_parts]
  rw [Multiset.filter_eq_self.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact ha,
    Multiset.card_replicate]

private lemma evenPartCount_rectPartition_of_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    evenPartCount (rectPartition a p ha.pos) = 0 := by
  rw [evenPartCount_def, rectPartition_parts]
  rw [Multiset.filter_eq_nil.mpr fun x hx ↦ by
    rw [Multiset.eq_of_mem_replicate hx]; exact Nat.not_even_iff_odd.mpr ha, Multiset.card_zero]

private lemma oddPairCap_rectPartition_of_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    oddPairCap (rectPartition a p ha.pos) = p / 2 := by
  rw [oddPairCap_def, rectPartition_parts]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp [Multiset.toFinset_replicate, hp, Finset.filter_singleton, ha, Multiset.count_replicate]

private lemma evenPairCap_rectPartition_of_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    evenPairCap (rectPartition a p ha.pos) = 0 := by
  rw [evenPairCap_def, rectPartition_parts]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_replicate] at hx
  exact absurd (hx.1.2 ▸ hx.2) (Nat.not_even_iff_odd.mpr ha)

private lemma oddPartCount_rectPartition_of_even {b q : ℕ} (hb : 0 < b) (heb : Even b) :
    oddPartCount (rectPartition b q hb) = 0 := by
  rw [oddPartCount_def, rectPartition_parts]
  rw [Multiset.filter_eq_nil.mpr fun x hx ↦ by
    rw [Multiset.eq_of_mem_replicate hx]; exact Nat.not_odd_iff_even.mpr heb, Multiset.card_zero]

private lemma evenPartCount_rectPartition_of_even {b q : ℕ} (hb : 0 < b) (heb : Even b) :
    evenPartCount (rectPartition b q hb) = q := by
  rw [evenPartCount_def, rectPartition_parts]
  rw [Multiset.filter_eq_self.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact heb,
    Multiset.card_replicate]

private lemma oddPairCap_rectPartition_of_even {b q : ℕ} (hb : 0 < b) (heb : Even b) :
    oddPairCap (rectPartition b q hb) = 0 := by
  rw [oddPairCap_def, rectPartition_parts]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_replicate] at hx
  exact absurd (hx.1.2 ▸ hx.2) (Nat.not_odd_iff_even.mpr heb)

private lemma evenPairCap_rectPartition_of_even {b q : ℕ} (hb : 0 < b) (heb : Even b) :
    evenPairCap (rectPartition b q hb) = q / 2 := by
  rw [evenPairCap_def, rectPartition_parts]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp [Multiset.toFinset_replicate, hq, Finset.filter_singleton, heb, Multiset.count_replicate]

/-- Every rectangular partition `[a^p]` with odd part size `a` is an even partition. -/
theorem isEvenPartition_rectPartition_of_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    isEvenPartition (rectPartition a p ha.pos) := by
  rw [isEvenPartition_iff]
  change Even (evenPartCount (rectPartition a p ha.pos))
  rw [evenPartCount_rectPartition_of_odd ha p]
  exact Even.zero

/-- A rectangular partition `[b^q]` with even part size `b > 0` is an even partition iff `q`
is even. -/
theorem isEvenPartition_rectPartition_of_even_iff {b q : ℕ} (hb : 0 < b) (heb : Even b) :
    isEvenPartition (rectPartition b q hb) ↔ Even q := by
  rw [isEvenPartition_iff]
  change Even (evenPartCount (rectPartition b q hb)) ↔ Even q
  rw [evenPartCount_rectPartition_of_even hb heb]

/-- Fundamental factorial divisibility $a^k k! \mid (a k)!$ for all $a > 0$ and $k \in \mathbb{N}$.
-/
theorem pow_mul_factorial_dvd_factorial_mul (a k : ℕ) (ha : 0 < a) :
    a ^ k * k ! ∣ (a * k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : a ^ (k + 1) * (k + 1)! = (a * (k + 1)) * (a ^ k * k !) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have hfac : (a * (k + 1))! = (a * (k + 1)) * (a * k + (a - 1))! := by
      rw [show a * (k + 1) = (a * k + (a - 1)) + 1 by rw [Nat.mul_succ]; omega,
        ← Nat.factorial_succ]
    rw [hmul, hfac]
    exact Nat.mul_dvd_mul_left _ (ih.trans (Nat.factorial_dvd_factorial (by omega)))

/-- Generalized factorial divisibility $a^k k! \mid m!$ whenever $a > 0$ and $a k \le m$. -/
theorem pow_mul_factorial_dvd_factorial_of_le {a k m : ℕ} (ha : 0 < a) (hle : a * k ≤ m) :
    a ^ k * k ! ∣ m ! :=
  (pow_mul_factorial_dvd_factorial_mul a k ha).trans (Nat.factorial_dvd_factorial hle)

private lemma twoOneColumnSumNat_eq_sum_range {n : ℕ} (lam : n.Partition)
    (heven : isEvenPartition lam) :
    twoOneColumnSumNat lam =
      ∑ ℓ ∈ Finset.range (oddPairCap lam + evenPairCap lam + 1),
        if hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam then
          classStructureConstant (muEll lam heven ℓ hℓ) lam (muEll lam heven ℓ hℓ)
        else 0 := by
  rw [twoOneColumnSumNat_eq_sum_muEll lam heven]
  have hsum : (∑ ℓ : Fin (oddPairCap lam + evenPairCap lam + 1),
      classStructureConstant (muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2)) lam
        (muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2))) =
      ∑ ℓ : Fin (oddPairCap lam + evenPairCap lam + 1),
        if hℓ : ℓ.1 ≤ oddPairCap lam + evenPairCap lam then
          classStructureConstant (muEll lam heven ℓ.1 hℓ) lam (muEll lam heven ℓ.1 hℓ)
        else 0 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      split_ifs with h
      · rfl
      · exact absurd (Nat.le_of_lt_succ ℓ.2) h
  rw [hsum, Fin.sum_univ_eq_sum_range (fun ℓ ↦
    if hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam then
      classStructureConstant (muEll lam heven ℓ hℓ) lam (muEll lam heven ℓ hℓ)
    else 0)]

private lemma sum_filter_rect_singleton {c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    (sumFn : (∀ x : (rectPartition c m hc).parts.toFinset,
      Fin ((rectPartition c m hc).parts.count x.1 / 2 + 1)) → ℕ)
    (hsumFn : ∀ k, sumFn k = (k ⟨c, by
      rw [Multiset.mem_toFinset, rectPartition_parts]
      exact Multiset.mem_replicate.mpr ⟨hm.ne', rfl⟩⟩).1)
    {ℓ : ℕ} (hℓ : ℓ ≤ m / 2) (g : ℕ → ℕ → ℚ) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ sumFn k = ℓ),
      ∏ x : (rectPartition c m hc).parts.toFinset, g x.1 (k x).1) = g c ℓ := by
  let lam := rectPartition c m hc
  let c₀ : lam.parts.toFinset := ⟨c, by
    rw [Multiset.mem_toFinset, rectPartition_parts]
    exact Multiset.mem_replicate.mpr ⟨hm.ne', rfl⟩⟩
  have hc_uniq : ∀ x : lam.parts.toFinset, x = c₀ := fun x ↦ Subtype.ext (by
    have hx : x.1 ∈ Multiset.replicate m c := Multiset.mem_toFinset.mp x.2
    exact (Multiset.mem_replicate.mp hx).2)
  have huniv : (Finset.univ : Finset lam.parts.toFinset) = {c₀} := by
    ext x; simp [hc_uniq x]
  have hℓ_le : ℓ ≤ lam.parts.count c₀.1 / 2 := by
    change ℓ ≤ lam.parts.count c / 2
    simpa [lam] using hℓ
  let k₀ : ∀ x : lam.parts.toFinset, Fin (lam.parts.count x.1 / 2 + 1) :=
    fun x ↦ ⟨ℓ, by rw [hc_uniq x]; exact Nat.lt_succ_of_le hℓ_le⟩
  rw [Finset.sum_eq_single k₀]
  · rw [huniv, Finset.prod_singleton]
  · intro k hk hne
    exfalso; apply hne; funext x; rw [hc_uniq x]
    exact Fin.ext (by rw [← hsumFn k]; exact (Finset.mem_filter.mp hk).2)
  · intro hmem
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hsumFn k₀⟩) hmem

/-! ### 2. Single Odd-Length Cycle $\lambda = [n]$ -/

/-- For odd $n$, the single-cycle partition $[n]$ is an even partition. -/
theorem isEvenPartition_indiscrete_of_odd {n : ℕ} (hodd : Odd n) :
    isEvenPartition (Nat.Partition.indiscrete n) := by
  rw [isEvenPartition_iff, Nat.Partition.indiscrete_parts hodd.pos.ne']
  rw [Multiset.filter_eq_nil.mpr fun x hx ↦ by
    rw [Multiset.mem_singleton.mp hx]; exact Nat.not_even_iff_odd.mpr hodd, Multiset.card_zero]
  exact Even.zero

/-- Exact diagonal structure constant $C_{[2^{(n-1)/2}, 1], [n]}^{\;\;\;[2^{(n-1)/2}, 1]} =
2^{(n-1)/2} ((n-1)/2)!$ for odd $n$. -/
theorem classStructureConstant_twoOne_indiscrete_odd_diag {n : ℕ} (hodd : Odd n) :
    let μ := twoOnePartition n ((n - 1) / 2) (by omega)
    classStructureConstant μ (Nat.Partition.indiscrete n) μ =
      2 ^ ((n - 1) / 2) * ((n - 1) / 2)! := by
  intro μ
  have hmul := classStructureConstant_mul_classSize μ μ (Nat.Partition.indiscrete n)
  rw [classStructureConstant_twoOne_indiscrete_odd hodd, classSize_indiscrete,
    Nat.mul_factorial_pred hodd.pos.ne', classSize_twoOnePartition] at hmul
  have hsub1 : n - 2 * ((n - 1) / 2) = 1 := by rcases hodd with ⟨r, rfl⟩; omega
  let D : ℕ := 2 ^ ((n - 1) / 2) * ((n - 1) / 2)!
  have hD_eq : 2 ^ ((n - 1) / 2) * ((n - 1) / 2)! * (n - 2 * ((n - 1) / 2))! = D := by
    rw [hsub1, Nat.factorial_one, mul_one]
  have hdvd : D ∣ n ! := by
    rw [← hD_eq]; exact two_pow_mul_factorial_mul_sub_dvd_factorial (by omega)
  have hcs_pos : 0 < n ! / D := by
    rw [← hD_eq, ← classSize_twoOnePartition]; exact classSize_pos μ
  rw [hD_eq] at hmul
  nth_rw 2 [← Nat.mul_div_cancel' hdvd] at hmul
  exact Nat.mul_right_cancel hcs_pos hmul

/-- Exact evaluation of `twoOneColumnSumNat` for a single odd cycle $[n]$:
$\sum_{\mu \in [2^*, 1^*]} C_{\mu [n]}^{\;\;\;\mu} = 2^{(n-1)/2} ((n-1)/2)!$. -/
theorem twoOneColumnSumNat_indiscrete_odd {n : ℕ} (hodd : Odd n) :
    twoOneColumnSumNat (Nat.Partition.indiscrete n) = 2 ^ ((n - 1) / 2) * ((n - 1) / 2)! := by
  have heven := isEvenPartition_indiscrete_of_odd hodd
  have hparts : (Nat.Partition.indiscrete n).parts = {n} :=
    Nat.Partition.indiscrete_parts hodd.pos.ne'
  have hP : oddPairCap (Nat.Partition.indiscrete n) = 0 := by
    rw [oddPairCap_def, hparts]
    have hto : ({n} : Multiset ℕ).toFinset = {n} := by ext x; simp
    rw [hto, Finset.filter_singleton]
    simp [hodd]
  have hQ : evenPairCap (Nat.Partition.indiscrete n) = 0 := by
    rw [evenPairCap_def, hparts]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_singleton] at hx
    exact absurd (hx.1 ▸ hx.2) (Nat.not_even_iff_odd.mpr hodd)
  rw [twoOneColumnSumNat_eq_sum_range _ heven,
    Finset.sum_congr (by rw [hP, hQ, zero_add]) fun _ _ ↦ rfl, Finset.sum_range_one]
  split_ifs with h
  · have hmu : muEll (Nat.Partition.indiscrete n) heven 0 h =
        twoOnePartition n ((n - 1) / 2) (by omega) := by
      rw [muEll_def, twoOnePartition_inj, hparts, Multiset.card_singleton, add_zero]
    rw [hmu]
    exact classStructureConstant_twoOne_indiscrete_odd_diag hodd
  · exact absurd (Nat.zero_le _) h

/-- Natural-number column-sum lower bound for a single odd cycle $[n]$:
$2^{(n-1)/2} ((n-1)/2)! \le \sum_{\mu \vdash n} C_{\mu [n]}^{\;\;\;\mu}$. -/
theorem columnSumNat_lowerBound_indiscrete_odd {n : ℕ} (hodd : Odd n) :
    2 ^ ((n - 1) / 2) * ((n - 1) / 2)! ≤ columnSumNat (Nat.Partition.indiscrete n) := by
  rw [← twoOneColumnSumNat_indiscrete_odd hodd]
  exact twoOneColumnSumNat_le_columnSumNat _

/-- Rational column-sum lower bound for a single odd cycle $[n]$:
$2^{(n-1)/2} ((n-1)/2)! \le \sum_{R \vdash n} \widehat{\chi}^R(T_{[n]})$. -/
theorem columnSum_lowerBound_indiscrete_odd {n : ℕ} (hodd : Odd n) :
    ((2 ^ ((n - 1) / 2) * ((n - 1) / 2)! : ℕ) : ℚ) ≤
      columnSum (Nat.Partition.indiscrete n) := by
  rw [← twoOneColumnSumNat_indiscrete_odd hodd]
  exact cast_twoOneColumnSumNat_le_columnSum _

/-! ### 3. General Odd-Part Partitions $\lambda = [a_1^{p_1}, \dots, a_K^{p_K}]$ -/

private lemma evenPartCount_eq_zero_of_all_odd {n : ℕ} {lam : n.Partition}
    (hodd : ∀ c ∈ lam.parts, Odd c) : evenPartCount lam = 0 := by
  rw [evenPartCount_def, Multiset.filter_eq_nil.mpr fun x hx ↦ Nat.not_even_iff_odd.mpr
    (hodd x hx), Multiset.card_zero]

private lemma evenPairCap_eq_zero_of_all_odd {n : ℕ} {lam : n.Partition}
    (hodd : ∀ c ∈ lam.parts, Odd c) : evenPairCap lam = 0 := by
  rw [evenPairCap_def, Finset.filter_eq_empty_iff.mpr fun x hx ↦
    Nat.not_even_iff_odd.mpr (hodd x (Multiset.mem_toFinset.mp hx)), Finset.sum_empty]

private lemma evenPairSum_eq_zero_of_all_odd {n : ℕ} {lam : n.Partition}
    (hodd : ∀ c ∈ lam.parts, Odd c)
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    evenPairSum k = 0 := by
  rw [evenPairSum_def, Finset.filter_eq_empty_iff.mpr fun c _ ↦
    Nat.not_even_iff_odd.mpr (hodd c.1 (Multiset.mem_toFinset.mp c.2)), Finset.sum_empty]

/-- Any partition $\lambda \vdash n$ whose parts are all odd is an even partition. -/
theorem isEvenPartition_of_all_odd {n : ℕ} {lam : n.Partition}
    (hodd : ∀ c ∈ lam.parts, Odd c) : isEvenPartition lam := by
  rw [isEvenPartition_iff]
  change Even (evenPartCount lam)
  rw [evenPartCount_eq_zero_of_all_odd hodd]
  exact Even.zero

/-- Exact $[2^*, 1^*]$ splitting count for a partition whose parts are all odd. -/
theorem classStructureConstant_muEll_splitting_of_all_odd {n : ℕ} {lam : n.Partition}
    (hodd : ∀ c ∈ lam.parts, Odd c) (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam) :
    let heven := isEvenPartition_of_all_odd hodd
    have hℓ' : ℓ ≤ oddPairCap lam + evenPairCap lam := hℓ.trans (Nat.le_add_right _ _)
    (classStructureConstant (muEll lam heven ℓ hℓ') (muEll lam heven ℓ hℓ') lam : ℚ) =
      (1 : ℚ) / (2 : ℚ) ^ ℓ *
        ∑ k ∈ Finset.univ.filter (fun k :
            (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
              oddPairSum k = ℓ),
          ∏ c : lam.parts.toFinset,
            ((lam.parts.count c.1)! : ℚ) /
              (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
  intro heven hℓ'
  rw [classStructureConstant_muEll_splitting]
  have hQ0 := evenPartCount_eq_zero_of_all_odd hodd
  have htQ0 := evenPairCap_eq_zero_of_all_odd hodd
  have hL0 : ∀ k, evenPairSum k = 0 := evenPairSum_eq_zero_of_all_odd hodd
  simp_rw [hQ0, htQ0, hL0]
  rw [Finset.sum_comm, Finset.sum_range_one]
  simp only [mul_zero, tsub_zero, Nat.choose_self, Nat.cast_one, mul_one, add_zero]
  rw [Finset.sum_eq_single ℓ]
  · simp only [↓reduceIte, and_true]
  · intro K _ hKne; simp only [hKne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)) hmem

private lemma two_zpow_sub_zero_add_mul {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam)
    (ℓ : ℕ) :
    (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (0 : ℤ) + 2 * (ℓ : ℤ)) *
        ((1 : ℚ) / (2 : ℚ) ^ (2 * ℓ)) =
      (2 : ℚ) ^ ((n - lam.parts.card) / 2) := by
  have hcard_le : lam.parts.card ≤ n := lam.card_parts_le
  obtain ⟨m, hm⟩ := (isEvenPartition_iff_even_sub_card_parts lam).mp heven
  have hm1 : (n - lam.parts.card) / 2 = m := by omega
  have hm2 : ((n : ℤ) - (lam.parts.card : ℤ)) / 2 = (m : ℤ) := by
    have : (n : ℤ) - (lam.parts.card : ℤ) = 2 * (m : ℤ) := by omega
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hm1, hm2, sub_zero, one_div, ← zpow_natCast (2 : ℚ) (2 * ℓ), ← zpow_neg,
    ← zpow_add₀ (by norm_num)]
  have hexp : (m : ℤ) + 2 * (ℓ : ℤ) + -((2 * ℓ : ℕ) : ℤ) = (m : ℤ) := by push_cast; ring
  rw [hexp, zpow_natCast]

/-- Lower bound on the column sum of normalized central characters for any partition
$\lambda \vdash n$ whose parts are all odd. -/
theorem columnSum_lowerBound_all_odd {n : ℕ} (lam : n.Partition)
    (hodd : ∀ c ∈ lam.parts, Odd c) :
    (∑ ℓ ∈ Finset.range (oddPairCap lam + 1),
      (2 : ℚ) ^ ((n - lam.parts.card) / 2) *
        (((n - lam.parts.card) / 2 + ℓ)! : ℚ) * ((lam.parts.card - 2 * ℓ)! : ℚ) *
        ∑ k ∈ Finset.univ.filter (fun k :
            (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
              oddPairSum k = ℓ),
          ∏ c : lam.parts.toFinset,
            (1 : ℚ) / ((c.1 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
              ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ))) ≤
      columnSum lam := by
  have heven := isEvenPartition_of_all_odd hodd
  refine le_trans (le_of_eq ?_) (columnSum_lowerBound_general lam heven)
  have hQ0 := evenPartCount_eq_zero_of_all_odd hodd
  have htQ0 := evenPairCap_eq_zero_of_all_odd hodd
  have hL0 : ∀ k, evenPairSum k = 0 := evenPairSum_eq_zero_of_all_odd hodd
  simp_rw [hQ0, htQ0, hL0]
  rw [add_zero]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ oddPairCap lam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [Finset.sum_comm, Finset.sum_range_one]
  simp only [mul_zero, tsub_zero, Nat.choose_self, Nat.cast_one, mul_one, add_zero]
  rw [Finset.sum_eq_single ℓ]
  · simp only [↓reduceIte, and_true]
    rw [← two_zpow_sub_zero_add_mul lam heven ℓ]
    ring
  · intro K _ hKne; simp only [hKne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ_le)) hmem

/-! ### 4. Uniform Odd Cycles $\lambda = [a^p]$ -/

/-- Pairing-count identity $\binom{p}{2k} (2k - 1)!! a^k a^{p - 2k} =
\frac{p!}{2^k k! (p - 2k)!} a^{p - k}$ for $2k \le p$. -/
theorem choose_two_mul_mul_doubleFactorial_mul_pow (a p k : ℕ) (hk : 2 * k ≤ p) :
    p.choose (2 * k) * (2 * k - 1)‼ * a ^ k * a ^ (p - 2 * k) =
      (p ! / (2 ^ k * k ! * (p - 2 * k)!)) * a ^ (p - k) := by
  have hdvd : 2 ^ k * k ! * (p - 2 * k)! ∣ p ! :=
    two_pow_mul_factorial_mul_sub_dvd_factorial hk
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k * k ! * (p - 2 * k)!)
  have hpow : a ^ k * a ^ (p - 2 * k) = a ^ (p - k) := by
    rw [← pow_add]; congr 1; omega
  calc (p.choose (2 * k) * (2 * k - 1)‼ * a ^ k * a ^ (p - 2 * k)) *
        (2 ^ k * k ! * (p - 2 * k)!)
    _ = p.choose (2 * k) * ((2 * k - 1)‼ * 2 ^ k * k !) * (p - 2 * k)! *
          (a ^ k * a ^ (p - 2 * k)) := by ring
    _ = p.choose (2 * k) * (2 * k)! * (p - 2 * k)! * a ^ (p - k) := by
        rw [← Nat.factorial_two_mul k, hpow]
    _ = p ! * a ^ (p - k) := by rw [Nat.choose_mul_factorial_mul_factorial hk]
    _ = (p ! / (2 ^ k * k ! * (p - 2 * k)!)) * (2 ^ k * k ! * (p - 2 * k)!) * a ^ (p - k) := by
        rw [Nat.div_mul_cancel hdvd]
    _ = _ := by ring

private lemma all_odd_rectPartition {a : ℕ} (ha : Odd a) (p : ℕ) :
    ∀ c ∈ (rectPartition a p ha.pos).parts, Odd c := fun c hc ↦ by
  rw [rectPartition_parts] at hc
  rw [Multiset.eq_of_mem_replicate hc]; exact ha

private lemma sub_div_two_rect_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    (a * p - p) / 2 = p * (a - 1) / 2 := by
  rcases ha with ⟨r, rfl⟩
  rw [show (2 * r + 1) * p - p = 2 * (r * p) by
      rw [add_mul, one_mul, Nat.add_sub_cancel, mul_assoc],
    show p * (2 * r + 1 - 1) = 2 * (r * p) by
      rw [Nat.add_sub_cancel, mul_comm p (2 * r), mul_assoc]]

private lemma oddPairSum_rect_odd {a p : ℕ} (ha : Odd a) (hp : 0 < p)
    (k : ∀ x : (rectPartition a p ha.pos).parts.toFinset,
      Fin ((rectPartition a p ha.pos).parts.count x.1 / 2 + 1)) :
    oddPairSum k = (k ⟨a, by
      rw [Multiset.mem_toFinset, rectPartition_parts]
      exact Multiset.mem_replicate.mpr ⟨hp.ne', rfl⟩⟩).1 := by
  let c₀ : (rectPartition a p ha.pos).parts.toFinset := ⟨a, by
    rw [Multiset.mem_toFinset, rectPartition_parts]
    exact Multiset.mem_replicate.mpr ⟨hp.ne', rfl⟩⟩
  rw [oddPairSum_def]
  have hflt : Finset.univ.filter (fun c : (rectPartition a p ha.pos).parts.toFinset ↦ Odd c.1) =
      {c₀} := by
    ext c
    have hc : c.1 ∈ Multiset.replicate p a := Multiset.mem_toFinset.mp c.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subtype.ext (Multiset.mem_replicate.mp hc).2, fun h ↦ h ▸ ha⟩
  rw [hflt, Finset.sum_singleton]

/-- Exact $[2^*, 1^*]$ splitting count for a uniform odd-cycle partition $[a^p]$:
$\delta(T_{\mu_k} T_{\mu_k} \sigma_3^*) = \frac{p!}{2^k k! (p - 2k)!} a^{p - k} =
\binom{p}{2k} (2k - 1)!! a^k a^{p - 2k}$. -/
theorem classStructureConstant_muEll_splitting_rect_odd {a : ℕ} (ha : Odd a) (p k : ℕ)
    (hk : k ≤ p / 2) :
    let lam := rectPartition a p ha.pos
    let heven := isEvenPartition_rectPartition_of_odd ha p
    have hk' : k ≤ oddPairCap lam + evenPairCap lam := by
      rw [oddPairCap_rectPartition_of_odd ha p, evenPairCap_rectPartition_of_odd ha p, add_zero]
      exact hk
    classStructureConstant (muEll lam heven k hk') (muEll lam heven k hk') lam =
      (p ! / (2 ^ k * k ! * (p - 2 * k)!)) * a ^ (p - k) ∧
    classStructureConstant (muEll lam heven k hk') (muEll lam heven k hk') lam =
      p.choose (2 * k) * (2 * k - 1)‼ * a ^ k * a ^ (p - 2 * k) := by
  intro lam heven hk'
  have hfirst : classStructureConstant (muEll lam heven k hk') (muEll lam heven k hk') lam =
      (p ! / (2 ^ k * k ! * (p - 2 * k)!)) * a ^ (p - k) := by
    rcases eq_or_ne p 0 with rfl | hp
    · obtain rfl : k = 0 := by omega
      have hlam0 : lam = TauCeti.Nat.Partition.ones (a * 0) :=
        Nat.Partition.ext (by simp [lam])
      rw [show muEll lam heven 0 hk' = lam from Nat.Partition.ext (by simp [lam]),
        hlam0, classStructureConstant_ones_left]
      simp
    · refine Nat.cast_injective (R := ℚ) ?_
      have hk_odd : k ≤ oddPairCap lam := by
        rw [oddPairCap_rectPartition_of_odd ha p]; exact hk
      have hsplit := classStructureConstant_muEll_splitting_of_all_odd
        (all_odd_rectPartition ha p) k hk_odd
      change (classStructureConstant (muEll lam heven k hk')
        (muEll lam heven k hk') lam : ℚ) = _ at hsplit
      rw [hsplit]
      have hsum := sum_filter_rect_singleton ha.pos (Nat.pos_of_ne_zero hp) oddPairSum
        (oddPairSum_rect_odd ha (Nat.pos_of_ne_zero hp)) hk
        (fun c x ↦ ((lam.parts.count c)! : ℚ) /
          ((x ! : ℚ) * ((lam.parts.count c - 2 * x)! : ℚ)) *
          (c : ℚ) ^ (lam.parts.count c - x))
      rw [hsum]
      have hcnt : lam.parts.count a = p := by simp [lam]
      rw [hcnt]
      have hdvd : 2 ^ k * k ! * (p - 2 * k)! ∣ p ! :=
        two_pow_mul_factorial_mul_sub_dvd_factorial (by omega)
      have hnz : ((2 ^ k * k ! * (p - 2 * k)! : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by positivity)
      rw [Nat.cast_mul, Nat.cast_div hdvd hnz]
      push_cast; ring
  exact ⟨hfirst, hfirst.trans (choose_two_mul_mul_doubleFactorial_mul_pow a p k (by omega)).symm⟩

/-- Exact integer divisibility $a^k k! \mid (p (a - 1) / 2 + k)!$ for odd $a$ and
$k \le \lfloor p / 2 \rfloor$. -/
theorem pow_mul_factorial_dvd_rect_odd {a : ℕ} (ha : Odd a) (p k : ℕ) (hk : k ≤ p / 2) :
    a ^ k * k ! ∣ (p * (a - 1) / 2 + k)! := by
  refine pow_mul_factorial_dvd_factorial_of_le ha.pos ?_
  have hp : 2 * k ≤ p := by omega
  rcases ha with ⟨r, rfl⟩
  have h1 : p * (2 * r + 1 - 1) / 2 = p * r := by
    rw [show p * (2 * r + 1 - 1) = 2 * (p * r) by
      rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm p 2, mul_assoc]]
    exact Nat.mul_div_cancel_left _ zero_lt_two
  rw [h1]; nlinarith

/-- Exact natural-number diagonal structure constant for $[a^p]$ with odd $a$:
$C_{\mu_k, [a^p]}^{\;\;\;\mu_k} = 2^{p (a - 1) / 2} \frac{(p (a - 1) / 2 + k)!}{a^k k!}$. -/
theorem classStructureConstant_muEll_diag_rect_odd {a : ℕ} (ha : Odd a) (p k : ℕ)
    (hk : k ≤ p / 2) :
    let lam := rectPartition a p ha.pos
    let heven := isEvenPartition_rectPartition_of_odd ha p
    have hk' : k ≤ oddPairCap lam + evenPairCap lam := by
      rw [oddPairCap_rectPartition_of_odd ha p, evenPairCap_rectPartition_of_odd ha p, add_zero]
      exact hk
    classStructureConstant (muEll lam heven k hk') lam (muEll lam heven k hk') =
      2 ^ (p * (a - 1) / 2) * ((p * (a - 1) / 2 + k)! / (a ^ k * k !)) := by
  intro lam heven hk'
  refine Nat.cast_injective (R := ℚ) ?_
  have hcs := classStructureConstant_eq_mul_div_classSize
    (muEll lam heven k hk') (muEll lam heven k hk') lam
  have hsplit := (classStructureConstant_muEll_splitting_rect_odd ha p k hk).1
  change (classStructureConstant (muEll lam heven k hk') lam (muEll lam heven k hk') : ℚ) = _
  rw [hcs, hsplit]
  have hratio : (classSize lam : ℚ) / (classSize (muEll lam heven k hk') : ℚ) =
      (TauCeti.zPart (muEll lam heven k hk') : ℚ) / (TauCeti.zPart lam : ℚ) := by
    have h1 : (classSize lam : ℚ) * (TauCeti.zPart lam : ℚ) = ((a * p)! : ℚ) := by
      exact_mod_cast classSize_mul_zPart lam
    have h2 : (classSize (muEll lam heven k hk') : ℚ) *
        (TauCeti.zPart (muEll lam heven k hk') : ℚ) = ((a * p)! : ℚ) := by
      exact_mod_cast classSize_mul_zPart (muEll lam heven k hk')
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (classSize_pos _).ne')
      (Nat.cast_ne_zero.mpr (TauCeti.zPart_pos lam).ne'), h1]
    conv_rhs => rw [mul_comm, h2]
  have hz_lam : TauCeti.zPart lam = a ^ p * p ! := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [lam, TauCeti.zPart_def]
    · have hto : lam.parts.toFinset = {a} := by ext x; simp [lam, hp]
      rw [TauCeti.zPart_eq_prod_of_subset lam hto.subset, Finset.prod_singleton]
      simp [lam]
  rw [mul_div_assoc, hratio, zPart_muEll, hz_lam, card_parts_rectPartition,
    sub_div_two_rect_odd ha p]
  have hdvd1 : 2 ^ k * k ! * (p - 2 * k)! ∣ p ! :=
    two_pow_mul_factorial_mul_sub_dvd_factorial (by omega)
  have hdvd2 : a ^ k * k ! ∣ (p * (a - 1) / 2 + k)! := pow_mul_factorial_dvd_rect_odd ha p k hk
  have ha_pos : 0 < a := ha.pos
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div hdvd1 (Nat.cast_ne_zero.mpr (by positivity))]
  conv_rhs => rw [Nat.cast_mul, Nat.cast_div hdvd2 (Nat.cast_ne_zero.mpr (by positivity))]
  push_cast
  have hpow_a : (a : ℚ) ^ p = (a : ℚ) ^ (p - k) * (a : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ha_ne : (a : ℚ) ^ (p - k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.pos.ne')
  have hsub_ne : ((p - 2 * k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp_ne : (p ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_k_ne : (a : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.pos.ne')
  rw [hpow_a, pow_add (2 : ℚ)]
  field_simp [ha_ne, hsub_ne, hk_ne, hp_ne, ha_k_ne]

/-- Exact evaluation of `twoOneColumnSumNat` for a uniform odd-cycle partition $[a^p]$:
$\sum_{\mu \in [2^*, 1^*]} C_{\mu [a^p]}^{\;\;\;\mu} =
2^{p (a - 1) / 2} \sum_{k=0}^{\lfloor p/2 \rfloor} \frac{(p (a - 1) / 2 + k)!}{a^k k!}$. -/
theorem twoOneColumnSumNat_rect_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    twoOneColumnSumNat (rectPartition a p ha.pos) =
      2 ^ (p * (a - 1) / 2) *
        ∑ k ∈ Finset.range (p / 2 + 1), (p * (a - 1) / 2 + k)! / (a ^ k * k !) := by
  let lam := rectPartition a p ha.pos
  have heven := isEvenPartition_rectPartition_of_odd ha p
  rw [twoOneColumnSumNat_eq_sum_range lam heven,
    Finset.sum_congr (by
      rw [oddPairCap_rectPartition_of_odd ha p, evenPairCap_rectPartition_of_odd ha p, add_zero])
      fun _ _ ↦ rfl,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk' : k ≤ oddPairCap lam + evenPairCap lam := by
    rw [oddPairCap_rectPartition_of_odd ha p, evenPairCap_rectPartition_of_odd ha p, add_zero]
    exact hk_le
  split_ifs
  exact classStructureConstant_muEll_diag_rect_odd ha p k hk_le

/-- Natural-number column-sum lower bound for a uniform odd-cycle partition $[a^p]$. -/
theorem columnSumNat_lowerBound_rect_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    2 ^ (p * (a - 1) / 2) *
        ∑ k ∈ Finset.range (p / 2 + 1), (p * (a - 1) / 2 + k)! / (a ^ k * k !) ≤
      columnSumNat (rectPartition a p ha.pos) := by
  rw [← twoOneColumnSumNat_rect_odd ha p]
  exact twoOneColumnSumNat_le_columnSumNat _

/-- Rational column-sum lower bound for a uniform odd-cycle partition $[a^p]$:
$2^{p (a - 1) / 2} \sum_{k=0}^{\lfloor p/2 \rfloor} \frac{(p (a - 1) / 2 + k)!}{a^k k!} \le
\sum_{R \vdash a p} \widehat{\chi}^R(T_{[a^p]})$. -/
theorem columnSum_lowerBound_rect_odd {a : ℕ} (ha : Odd a) (p : ℕ) :
    (2 : ℚ) ^ (p * (a - 1) / 2) *
        ∑ k ∈ Finset.range (p / 2 + 1),
          (((p * (a - 1) / 2 + k)! : ℚ) / ((a : ℚ) ^ k * (k ! : ℚ))) ≤
      columnSum (rectPartition a p ha.pos) := by
  have hcast : ((2 ^ (p * (a - 1) / 2) *
      ∑ k ∈ Finset.range (p / 2 + 1), (p * (a - 1) / 2 + k)! / (a ^ k * k !) : ℕ) : ℚ) =
      (2 : ℚ) ^ (p * (a - 1) / 2) *
        ∑ k ∈ Finset.range (p / 2 + 1),
          (((p * (a - 1) / 2 + k)! : ℚ) / ((a : ℚ) ^ k * (k ! : ℚ))) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdvd := pow_mul_factorial_dvd_rect_odd ha p k hk_le
    have ha_pos : 0 < a := ha.pos
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by positivity))]
    push_cast; rfl
  rw [← hcast, ← twoOneColumnSumNat_rect_odd ha p]
  exact cast_twoOneColumnSumNat_le_columnSum _

/-! ### 5. General Even-Part Partitions $\lambda = [b_1^{q_1}, \dots, b_L^{q_L}]$ -/

private lemma oddPartCount_eq_zero_of_all_even {n : ℕ} {lam : n.Partition}
    (hev : ∀ c ∈ lam.parts, Even c) : oddPartCount lam = 0 := by
  rw [oddPartCount_def, Multiset.filter_eq_nil.mpr fun x hx ↦ Nat.not_odd_iff_even.mpr
    (hev x hx), Multiset.card_zero]

private lemma oddPairCap_eq_zero_of_all_even {n : ℕ} {lam : n.Partition}
    (hev : ∀ c ∈ lam.parts, Even c) : oddPairCap lam = 0 := by
  rw [oddPairCap_def, Finset.filter_eq_empty_iff.mpr fun x hx ↦
    Nat.not_odd_iff_even.mpr (hev x (Multiset.mem_toFinset.mp hx)), Finset.sum_empty]

private lemma evenPartCount_eq_card_parts_of_all_even {n : ℕ} {lam : n.Partition}
    (hev : ∀ c ∈ lam.parts, Even c) : evenPartCount lam = lam.parts.card := by
  have hsum := oddPartCount_add_evenPartCount lam
  rw [oddPartCount_eq_zero_of_all_even hev, zero_add] at hsum
  exact hsum

private lemma oddPairSum_eq_zero_of_all_even {n : ℕ} {lam : n.Partition}
    (hev : ∀ c ∈ lam.parts, Even c)
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    oddPairSum k = 0 := by
  rw [oddPairSum_def, Finset.filter_eq_empty_iff.mpr fun c _ ↦
    Nat.not_odd_iff_even.mpr (hev c.1 (Multiset.mem_toFinset.mp c.2)), Finset.sum_empty]

/-- Exact $[2^*, 1^*]$ splitting count for an even partition whose parts are all even. -/
theorem classStructureConstant_muEll_splitting_of_all_even {n : ℕ} {lam : n.Partition}
    (hev : ∀ c ∈ lam.parts, Even c) (heven : isEvenPartition lam)
    (ℓ : ℕ) (hℓ : ℓ ≤ evenPairCap lam) :
    have hℓ' : ℓ ≤ oddPairCap lam + evenPairCap lam := hℓ.trans (Nat.le_add_left _ _)
    (classStructureConstant (muEll lam heven ℓ hℓ') (muEll lam heven ℓ hℓ') lam : ℚ) =
      (1 : ℚ) / (2 : ℚ) ^ (lam.parts.card - ℓ) *
        ((lam.parts.card - 2 * ℓ).choose ((lam.parts.card - 2 * ℓ) / 2) : ℚ) *
        ∑ k ∈ Finset.univ.filter (fun k :
            (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
              evenPairSum k = ℓ),
          ∏ c : lam.parts.toFinset,
            ((lam.parts.count c.1)! : ℚ) /
              (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
  intro hℓ'
  rw [classStructureConstant_muEll_splitting]
  have hQeq := evenPartCount_eq_card_parts_of_all_even hev
  have htP0 := oddPairCap_eq_zero_of_all_even hev
  have hK0 : ∀ k, oddPairSum k = 0 := oddPairSum_eq_zero_of_all_even hev
  simp_rw [hQeq, htP0, hK0]
  rw [Finset.sum_range_one, zero_add, Finset.sum_eq_single ℓ]
  · simp only [zero_add, ↓reduceIte, true_and]
  · intro L _ hLne; simp only [zero_add, hLne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)) hmem

/-- Lower bound on the column sum of normalized central characters for an even partition
$\lambda \vdash n$ whose parts are all even. -/
theorem columnSum_lowerBound_all_even {n : ℕ} (lam : n.Partition)
    (hev : ∀ c ∈ lam.parts, Even c) (heven : isEvenPartition lam) :
    (∑ ℓ ∈ Finset.range (evenPairCap lam + 1),
      (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (lam.parts.card : ℤ) + 2 * (ℓ : ℤ)) *
        (((n - lam.parts.card) / 2 + ℓ)! : ℚ) * ((lam.parts.card - 2 * ℓ)! : ℚ) *
        ((lam.parts.card - 2 * ℓ).choose ((lam.parts.card - 2 * ℓ) / 2) : ℚ) *
        ∑ k ∈ Finset.univ.filter (fun k :
            (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
              evenPairSum k = ℓ),
          ∏ c : lam.parts.toFinset,
            (1 : ℚ) / ((c.1 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
              ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ))) ≤
      columnSum lam := by
  refine le_trans (le_of_eq ?_) (columnSum_lowerBound_general lam heven)
  have hQeq := evenPartCount_eq_card_parts_of_all_even hev
  have htP0 := oddPairCap_eq_zero_of_all_even hev
  have hK0 : ∀ k, oddPairSum k = 0 := oddPairSum_eq_zero_of_all_even hev
  simp_rw [hQeq, htP0, hK0]
  rw [zero_add]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ evenPairCap lam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [Finset.sum_range_one]
  simp only [zero_add, mul_zero, pow_zero, div_one]
  rw [Finset.sum_eq_single ℓ]
  · simp only [↓reduceIte, one_mul, true_and]; ring
  · intro L _ hLne; simp only [hLne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ_le)) hmem

/-! ### 6. Uniform Even Cycles $\lambda = [b^q]$ and Integrality -/

/-- For a single even cycle $[n]$ ($n > 0$ even), the $[2^*, 1^*]$-restricted diagonal sum
`twoOneColumnSumNat` vanishes. -/
theorem twoOneColumnSumNat_indiscrete_even {n : ℕ} (hn : 0 < n) (hev : Even n) :
    twoOneColumnSumNat (Nat.Partition.indiscrete n) = 0 := by
  refine twoOneColumnSumNat_eq_zero_of_not_isEvenPartition _ ?_
  rw [isEvenPartition_iff_even_sub_card_parts, Nat.Partition.indiscrete_parts hn.ne',
    Multiset.card_singleton, Nat.not_even_iff_odd]
  rcases hev with ⟨k, rfl⟩
  exact ⟨k - 1, by omega⟩

private lemma all_even_rectPartition {b q : ℕ} (hb : 0 < b) (heb : Even b) :
    ∀ c ∈ (rectPartition b q hb).parts, Even c := fun c hc ↦ by
  rw [rectPartition_parts] at hc
  rw [Multiset.eq_of_mem_replicate hc]; exact heb

private lemma sub_div_two_rect_even {b q : ℕ} (heb : Even b) (heq : Even q) :
    (b * q - q) / 2 = (b - 1) * (q / 2) := by
  rcases heb with ⟨s, rfl⟩
  rcases heq with ⟨ℓ, rfl⟩
  have h1 : (s + s) * (ℓ + ℓ) - (ℓ + ℓ) = 2 * ((s + s - 1) * ℓ) := by
    cases s with
    | zero => simp
    | succ s =>
      rw [show s + 1 + (s + 1) - 1 = 2 * s + 1 by omega,
        show (s + 1 + (s + 1)) * (ℓ + ℓ) = 2 * ((2 * s + 1) * ℓ) + (ℓ + ℓ) by ring,
        Nat.add_sub_cancel]
  have h2 : (ℓ + ℓ) / 2 = ℓ := by omega
  rw [h1, h2, Nat.mul_div_cancel_left _ zero_lt_two]

private lemma zexp_rect_even {b q : ℕ} (heb : Even b) (heq : Even q) (k : ℕ) :
    ((((b * q : ℕ) : ℤ) - (q : ℤ)) / 2 - (q : ℤ) + 2 * (k : ℤ)) =
      ((b : ℤ) - 3) * ((q / 2 : ℕ) : ℤ) + 2 * (k : ℤ) := by
  rcases heb with ⟨s, rfl⟩
  rcases heq with ⟨ℓ, rfl⟩
  have hq : (ℓ + ℓ) / 2 = ℓ := by omega
  have hnum : ((((s + s) * (ℓ + ℓ) : ℕ) : ℤ) - ((ℓ + ℓ : ℕ) : ℤ)) =
      2 * ((2 * (s : ℤ) - 1) * (ℓ : ℤ)) := by push_cast; ring
  rw [hnum, Int.mul_ediv_cancel_left _ (by decide), hq]
  push_cast; ring

private lemma evenPairSum_rect_even {b q : ℕ} (hb : 0 < b) (heb : Even b) (hq : 0 < q)
    (k : ∀ x : (rectPartition b q hb).parts.toFinset,
      Fin ((rectPartition b q hb).parts.count x.1 / 2 + 1)) :
    evenPairSum k = (k ⟨b, by
      rw [Multiset.mem_toFinset, rectPartition_parts]
      exact Multiset.mem_replicate.mpr ⟨hq.ne', rfl⟩⟩).1 := by
  let c₀ : (rectPartition b q hb).parts.toFinset := ⟨b, by
    rw [Multiset.mem_toFinset, rectPartition_parts]
    exact Multiset.mem_replicate.mpr ⟨hq.ne', rfl⟩⟩
  rw [evenPairSum_def]
  have hflt : Finset.univ.filter (fun c : (rectPartition b q hb).parts.toFinset ↦ Even c.1) =
      {c₀} := by
    ext c
    have hc : c.1 ∈ Multiset.replicate q b := Multiset.mem_toFinset.mp c.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subtype.ext (Multiset.mem_replicate.mp hc).2, fun h ↦ h ▸ heb⟩
  rw [hflt, Finset.sum_singleton]

/-- Exact $[2^*, 1^*]$ splitting count $g_{b,q}(k)$ for a uniform even-cycle partition $[b^q]$
($b > 0$ even, $q$ even, $k \le q / 2$). -/
theorem classStructureConstant_muEll_splitting_rect_even {b q k : ℕ} (hb : 0 < b) (heb : Even b)
    (heq : Even q) (hk : k ≤ q / 2) :
    let lam := rectPartition b q hb
    let heven := (isEvenPartition_rectPartition_of_even_iff hb heb).mpr heq
    have hk' : k ≤ oddPairCap lam + evenPairCap lam := by
      rw [oddPairCap_rectPartition_of_even hb heb, evenPairCap_rectPartition_of_even hb heb,
        zero_add]
      exact hk
    classStructureConstant (muEll lam heven k hk') (muEll lam heven k hk') lam =
      (q ! / (2 ^ k * k ! * (q - 2 * k)!)) *
        ((q - 2 * k).choose ((q - 2 * k) / 2)) * b ^ k * (b / 2) ^ (q - 2 * k) := by
  intro lam heven hk'
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : k = 0 := by omega
    have hlam0 : lam = TauCeti.Nat.Partition.ones (b * 0) :=
      Nat.Partition.ext (by simp [lam])
    rw [show muEll lam heven 0 hk' = lam from Nat.Partition.ext (by simp [lam]),
      hlam0, classStructureConstant_ones_left]
    simp
  · refine Nat.cast_injective (R := ℚ) ?_
    have hk_even : k ≤ evenPairCap lam := by
      rw [evenPairCap_rectPartition_of_even hb heb]; exact hk
    have hsplit := classStructureConstant_muEll_splitting_of_all_even
      (all_even_rectPartition hb heb) heven k hk_even
    change (classStructureConstant (muEll lam heven k hk')
      (muEll lam heven k hk') lam : ℚ) = _ at hsplit
    rw [hsplit, card_parts_rectPartition]
    have hsum := sum_filter_rect_singleton hb (Nat.pos_of_ne_zero hq) evenPairSum
      (evenPairSum_rect_even hb heb (Nat.pos_of_ne_zero hq)) hk
      (fun c x ↦ ((lam.parts.count c)! : ℚ) /
        ((x ! : ℚ) * ((lam.parts.count c - 2 * x)! : ℚ)) *
        (c : ℚ) ^ (lam.parts.count c - x))
    rw [hsum]
    have hcnt : lam.parts.count b = q := by simp [lam]
    rw [hcnt]
    have hdvd : 2 ^ k * k ! * (q - 2 * k)! ∣ q ! :=
      two_pow_mul_factorial_mul_sub_dvd_factorial (by omega)
    have h2b : ((b / 2 : ℕ) : ℚ) = (b : ℚ) / 2 := by
      rw [Nat.cast_div (even_iff_two_dvd.mp heb) (by norm_num)]; push_cast; rfl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by positivity)), Nat.cast_pow, Nat.cast_pow, h2b]
    push_cast
    have hsub1 : q - k = k + (q - 2 * k) := by omega
    rw [show (2 : ℚ) ^ (q - k) = (2 : ℚ) ^ k * (2 : ℚ) ^ (q - 2 * k) by rw [hsub1, pow_add],
      show (b : ℚ) ^ (q - k) = (b : ℚ) ^ k * (b : ℚ) ^ (q - 2 * k) by rw [hsub1, pow_add],
      div_pow]
    ring

/-- Disconnected $[2^*, 1^*]$ splitting count for $[b^q]$ ($b > 0$ even, $q$ even):
$\delta(T_{\mu_0} T_{\mu_0} \sigma_3^*) = \binom{q}{q/2} (b / 2)^q$. -/
theorem classStructureConstant_muEll_splitting_rect_even_zero {b q : ℕ} (hb : 0 < b) (heb : Even b)
    (heq : Even q) :
    let lam := rectPartition b q hb
    let heven := (isEvenPartition_rectPartition_of_even_iff hb heb).mpr heq
    classStructureConstant (muEll lam heven 0 (Nat.zero_le _))
        (muEll lam heven 0 (Nat.zero_le _)) lam =
      q.choose (q / 2) * (b / 2) ^ q := by
  intro lam heven
  simpa [Nat.div_self (Nat.factorial_pos q)] using
    classStructureConstant_muEll_splitting_rect_even hb heb heq (Nat.zero_le _)

/-- Rational diagonal structure constant for a uniform even-cycle partition $[b^q]$
($b > 0$ even, $q$ even, $k \le q / 2$). -/
theorem classStructureConstant_muEll_diag_rect_even {b q k : ℕ} (hb : 0 < b) (heb : Even b)
    (heq : Even q) (hk : k ≤ q / 2) :
    let lam := rectPartition b q hb
    let heven := (isEvenPartition_rectPartition_of_even_iff hb heb).mpr heq
    have hk' : k ≤ oddPairCap lam + evenPairCap lam := by
      rw [oddPairCap_rectPartition_of_even hb heb, evenPairCap_rectPartition_of_even hb heb,
        zero_add]
      exact hk
    (classStructureConstant (muEll lam heven k hk') lam (muEll lam heven k hk') : ℚ) =
      (2 : ℚ) ^ (((b : ℤ) - 3) * ((q / 2 : ℕ) : ℤ) + 2 * (k : ℤ)) *
        ((((b - 1) * (q / 2) + k)! : ℚ) / ((b : ℚ) ^ k * (k ! : ℚ))) *
        ((q - 2 * k).choose ((q - 2 * k) / 2) : ℚ) := by
  intro lam heven hk'
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : k = 0 := by omega
    have hlam0 : lam = TauCeti.Nat.Partition.ones (b * 0) :=
      Nat.Partition.ext (by simp [lam])
    rw [show muEll lam heven 0 hk' = lam from Nat.Partition.ext (by simp [lam]),
      hlam0, classStructureConstant_ones_left]
    norm_num
  · rw [classStructureConstant_muEll_diag, oddPairCap_rectPartition_of_even hb heb,
      evenPairCap_rectPartition_of_even hb heb, evenPartCount_rectPartition_of_even hb heb,
      card_parts_rectPartition, zexp_rect_even heb heq k, sub_div_two_rect_even heb heq,
      Finset.sum_range_one]
    simp only [zero_add, mul_zero, pow_zero, div_one]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_mul]
      have hK0 : ∀ v : (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)),
          oddPairSum v = 0 :=
        oddPairSum_eq_zero_of_all_even (all_even_rectPartition (q := q) hb heb)
      have hfilt : (Finset.univ.filter fun v :
          (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
            oddPairSum v = 0 ∧ evenPairSum v = k) =
          Finset.univ.filter fun v ↦ evenPairSum v = k := by ext v; simp [hK0 v]
      rw [hfilt]
      have hsum := sum_filter_rect_singleton hb (Nat.pos_of_ne_zero hq) evenPairSum
        (evenPairSum_rect_even hb heb (Nat.pos_of_ne_zero hq)) hk
        (fun c x ↦ (1 : ℚ) / ((c : ℚ) ^ x * (x ! : ℚ) * ((lam.parts.count c - 2 * x)! : ℚ)))
      rw [hsum, show lam.parts.count b = q by simp [lam]]
      have hsub_ne : ((q - 2 * k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hb_ne : (b : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hb.ne')
      have hk_ne : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hsub_ne, hb_ne, hk_ne]
    · intro L _ hLne; simp only [hLne, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

/-- Exact rational formula for `twoOneColumnSumNat` of a uniform even-cycle partition $[b^q]$
($b > 0$ even, $q$ even). -/
theorem twoOneColumnSumNat_rect_even {b q : ℕ} (hb : 0 < b) (heb : Even b) (heq : Even q) :
    (twoOneColumnSumNat (rectPartition b q hb) : ℚ) =
      ∑ k ∈ Finset.range (q / 2 + 1),
        (2 : ℚ) ^ (((b : ℤ) - 3) * ((q / 2 : ℕ) : ℤ) + 2 * (k : ℤ)) *
          ((((b - 1) * (q / 2) + k)! : ℚ) / ((b : ℚ) ^ k * (k ! : ℚ))) *
          ((q - 2 * k).choose ((q - 2 * k) / 2) : ℚ) := by
  let lam := rectPartition b q hb
  have heven := (isEvenPartition_rectPartition_of_even_iff hb heb).mpr heq
  rw [twoOneColumnSumNat_eq_sum_range lam heven,
    Finset.sum_congr (by
      rw [oddPairCap_rectPartition_of_even hb heb, evenPairCap_rectPartition_of_even hb heb,
        zero_add])
      fun _ _ ↦ rfl,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk' : k ≤ oddPairCap lam + evenPairCap lam := by
    rw [oddPairCap_rectPartition_of_even hb heb, evenPairCap_rectPartition_of_even hb heb, zero_add]
    exact hk_le
  split_ifs
  exact classStructureConstant_muEll_diag_rect_even hb heb heq hk_le

/-- Rational column-sum lower bound for a uniform even-cycle partition $[b^q]$ ($b > 0$ even,
$q$ even). -/
theorem columnSum_lowerBound_rect_even {b q : ℕ} (hb : 0 < b) (heb : Even b) (heq : Even q) :
    (∑ k ∈ Finset.range (q / 2 + 1),
      (2 : ℚ) ^ (((b : ℤ) - 3) * ((q / 2 : ℕ) : ℤ) + 2 * (k : ℤ)) *
        ((((b - 1) * (q / 2) + k)! : ℚ) / ((b : ℚ) ^ k * (k ! : ℚ))) *
        ((q - 2 * k).choose ((q - 2 * k) / 2) : ℚ)) ≤
      columnSum (rectPartition b q hb) := by
  rw [← twoOneColumnSumNat_rect_even hb heb heq]
  exact cast_twoOneColumnSumNat_le_columnSum _

/-- Exact integer divisibility $b^k k! \mid ((b - 1)(q / 2) + k)!$ for $b > 0$, $q$ even,
and $k \le q / 2$. -/
theorem pow_mul_factorial_dvd_rect_even {b q k : ℕ} (hb : 0 < b) (heq : Even q)
    (hk : k ≤ q / 2) : b ^ k * k ! ∣ ((b - 1) * (q / 2) + k)! := by
  refine pow_mul_factorial_dvd_factorial_of_le hb ?_
  rcases heq with ⟨ℓ, rfl⟩
  rw [show (ℓ + ℓ) / 2 = ℓ by omega] at hk ⊢
  have hle : (b - 1) * k ≤ (b - 1) * ℓ := Nat.mul_le_mul_left (b - 1) hk
  have hb1 : (b - 1) * k + k = b * k := by
    cases b with
    | zero => omega
    | succ b' => rw [Nat.succ_sub_one]; ring
  omega

/-- Exact natural-number evaluation of `twoOneColumnSumNat` for $[b^q]$ when $b \ge 4$ and $q$
are even. -/
theorem twoOneColumnSumNat_rect_even_of_four_le {b q : ℕ} (hb : 4 ≤ b) (heb : Even b)
    (heq : Even q) :
    twoOneColumnSumNat (rectPartition b q (by omega)) =
      ∑ k ∈ Finset.range (q / 2 + 1),
        2 ^ ((b - 3) * (q / 2) + 2 * k) *
          (((b - 1) * (q / 2) + k)! / (b ^ k * k !)) *
          (q - 2 * k).choose ((q - 2 * k) / 2) := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [twoOneColumnSumNat_rect_even (by omega) heb heq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hb_pos : 0 < b := by omega
  have hdvd := pow_mul_factorial_dvd_rect_even hb_pos heq hk_le
  have hexp : (((b : ℤ) - 3) * ((q / 2 : ℕ) : ℤ) + 2 * (k : ℤ)) =
      (((b - 3) * (q / 2) + 2 * k : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]
    push_cast; rfl
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by positivity)), hexp, zpow_natCast]
  push_cast; rfl

/-- Natural-number column-sum lower bound for $[b^q]$ when $b \ge 4$ and $q$ are even. -/
theorem columnSumNat_lowerBound_rect_even_of_four_le {b q : ℕ} (hb : 4 ≤ b) (heb : Even b)
    (heq : Even q) :
    ∑ k ∈ Finset.range (q / 2 + 1),
        2 ^ ((b - 3) * (q / 2) + 2 * k) *
          (((b - 1) * (q / 2) + k)! / (b ^ k * k !)) *
          (q - 2 * k).choose ((q - 2 * k) / 2) ≤
      columnSumNat (rectPartition b q (by omega)) := by
  rw [← twoOneColumnSumNat_rect_even_of_four_le hb heb heq]
  exact twoOneColumnSumNat_le_columnSumNat _

private lemma factorial_mul_factorial_dvd_add_of_le {k ℓ : ℕ} (hk : k ≤ ℓ) :
    k ! * (ℓ - k)! ∣ (ℓ + k)! :=
  Nat.dvd_trans ⟨ℓ.choose k, by rw [mul_comm, ← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial hk]⟩ (Nat.factorial_dvd_factorial (by omega))

/-- Double-factorial integrality identity for the $b = 2$ even-cycle summand $t_k$:
for $k \le \ell$,
$2^{-(\ell - k)} \frac{(\ell + k)!}{k!} \binom{2(\ell - k)}{\ell - k} =
\frac{(\ell + k)!}{k! (\ell - k)!} (2(\ell - k) - 1)!!$. -/
theorem rect_two_even_term_eq_nat {ℓ k : ℕ} (hk : k ≤ ℓ) :
    (2 : ℚ) ^ (-((ℓ : ℤ) - (k : ℤ))) * (((ℓ + k)! : ℚ) / (k ! : ℚ)) *
        ((2 * (ℓ - k)).choose (ℓ - k) : ℚ) =
      ((((ℓ + k)! / (k ! * (ℓ - k)!)) * (2 * (ℓ - k) - 1)‼ : ℕ) : ℚ) := by
  have hdvd := factorial_mul_factorial_dvd_add_of_le hk
  rw [Nat.cast_mul, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by positivity)),
    Nat.cast_choose_two_mul_eq_div (K := ℚ) (ℓ - k), Nat.doubleFactorial_two_mul]
  have hpow : (2 : ℚ) ^ (-((ℓ : ℤ) - (k : ℤ))) * (2 : ℚ) ^ (2 * (ℓ - k)) /
      (2 : ℚ) ^ (ℓ - k) = 1 := by
    rw [show -((ℓ : ℤ) - (k : ℤ)) = -((ℓ - k : ℕ) : ℤ) by rw [Nat.cast_sub hk],
      zpow_neg, zpow_natCast, show 2 * (ℓ - k) = (ℓ - k) + (ℓ - k) by omega, pow_add]
    field_simp [(pow_ne_zero _ (by norm_num) : (2 : ℚ) ^ (ℓ - k) ≠ 0)]
  push_cast
  calc (2 : ℚ) ^ (-((ℓ : ℤ) - (k : ℤ))) * (((ℓ + k)! : ℚ) / (k ! : ℚ)) *
        ((2 : ℚ) ^ (2 * (ℓ - k)) * ((2 * (ℓ - k) - 1)‼ : ℚ) /
          ((2 : ℚ) ^ (ℓ - k) * ((ℓ - k)! : ℚ)))
    _ = ((2 : ℚ) ^ (-((ℓ : ℤ) - (k : ℤ))) * (2 : ℚ) ^ (2 * (ℓ - k)) / (2 : ℚ) ^ (ℓ - k)) *
          (((ℓ + k)! : ℚ) / ((k ! : ℚ) * ((ℓ - k)! : ℚ)) * ((2 * (ℓ - k) - 1)‼ : ℚ)) := by
        ring
    _ = _ := by rw [hpow, one_mul]

/-- Exact natural-number evaluation of `twoOneColumnSumNat` for $[2^{2 \ell}]$:
$\sum_{\mu \in [2^*, 1^*]} C_{\mu [2^{2\ell}]}^{\;\;\;\mu} =
\sum_{k=0}^\ell \frac{(\ell + k)!}{k! (\ell - k)!} (2(\ell - k) - 1)!!$. -/
theorem twoOneColumnSumNat_rect_two_even (ℓ : ℕ) :
    twoOneColumnSumNat (rectPartition 2 (2 * ℓ) (by decide)) =
      ∑ k ∈ Finset.range (ℓ + 1),
        ((ℓ + k)! / (k ! * (ℓ - k)!)) * (2 * (ℓ - k) - 1)‼ := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [twoOneColumnSumNat_rect_even (by decide) ⟨1, rfl⟩ ⟨ℓ, by omega⟩, Nat.cast_sum,
    Nat.mul_div_cancel_left ℓ zero_lt_two]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2_split : (2 : ℚ) ^ (((2 : ℤ) - 3) * (ℓ : ℤ) + 2 * (k : ℤ)) / (2 : ℚ) ^ k =
      (2 : ℚ) ^ (-((ℓ : ℤ) - (k : ℤ))) := by
    rw [show (((2 : ℤ) - 3) * (ℓ : ℤ) + 2 * (k : ℤ)) =
        (-((ℓ : ℤ) - (k : ℤ))) + ((k : ℕ) : ℤ) by ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    field_simp [(pow_ne_zero _ (by norm_num) : (2 : ℚ) ^ k ≠ 0)]
  have hsub2 : 2 * ℓ - 2 * k = 2 * (ℓ - k) := by omega
  have hsub_div : (2 * ℓ - 2 * k) / 2 = ℓ - k := by
    rw [hsub2, Nat.mul_div_cancel_left _ zero_lt_two]
  rw [show 2 - 1 = 1 by decide, one_mul, hsub_div, hsub2]
  calc (2 : ℚ) ^ (((2 : ℤ) - 3) * (ℓ : ℤ) + 2 * (k : ℤ)) *
        ((((ℓ + k)! : ℚ) / ((2 : ℚ) ^ k * (k ! : ℚ)))) *
        ((2 * (ℓ - k)).choose (ℓ - k) : ℚ)
    _ = ((2 : ℚ) ^ (((2 : ℤ) - 3) * (ℓ : ℤ) + 2 * (k : ℤ)) / (2 : ℚ) ^ k) *
          (((ℓ + k)! : ℚ) / (k ! : ℚ)) * ((2 * (ℓ - k)).choose (ℓ - k) : ℚ) := by ring
    _ = (2 : ℚ) ^ (-((ℓ : ℤ) - (k : ℤ))) * (((ℓ + k)! : ℚ) / (k ! : ℚ)) *
          ((2 * (ℓ - k)).choose (ℓ - k) : ℚ) := by rw [h2_split]
    _ = _ := rect_two_even_term_eq_nat hk_le

/-- Natural-number column-sum lower bound for $[2^{2 \ell}]$:
$\sum_{k=0}^\ell \frac{(\ell + k)!}{k! (\ell - k)!} (2(\ell - k) - 1)!! \le
\sum_{\mu \vdash 4 \ell} C_{\mu [2^{2\ell}]}^{\;\;\;\mu}$. -/
theorem columnSumNat_lowerBound_rect_two_even (ℓ : ℕ) :
    ∑ k ∈ Finset.range (ℓ + 1), ((ℓ + k)! / (k ! * (ℓ - k)!)) * (2 * (ℓ - k) - 1)‼ ≤
      columnSumNat (rectPartition 2 (2 * ℓ) (by decide)) := by
  rw [← twoOneColumnSumNat_rect_two_even ℓ]
  exact twoOneColumnSumNat_le_columnSumNat _

/-! ### 7. Partition Multiplicity Extremal Problems and Benchmark Tables -/

/-- Product $f(p, n) = \prod_{c \in \mathrm{supp}(p)} m_c(p)$ of distinct-part multiplicities of
a partition $p \vdash n$. -/
def prodPartMultiplicity {n : ℕ} (p : n.Partition) : ℕ :=
  ∏ c ∈ p.parts.toFinset, p.parts.count c

theorem prodPartMultiplicity_def {n : ℕ} (p : n.Partition) :
    prodPartMultiplicity p = ∏ c ∈ p.parts.toFinset, p.parts.count c := rfl

/-- Extremal multiplicity product $\tilde{f}(n) = \max_{p \vdash n} f(p, n)$. -/
def maxProdPartMultiplicity (n : ℕ) : ℕ :=
  Finset.univ.sup (prodPartMultiplicity (n := n))

theorem maxProdPartMultiplicity_def (n : ℕ) :
    maxProdPartMultiplicity n = Finset.univ.sup (prodPartMultiplicity (n := n)) := rfl

/-- Every partition $p \vdash n$ satisfies `prodPartMultiplicity p ≤ maxProdPartMultiplicity n`. -/
theorem prodPartMultiplicity_le_max {n : ℕ} (p : n.Partition) :
    prodPartMultiplicity p ≤ maxProdPartMultiplicity n :=
  Finset.le_sup (Finset.mem_univ p)

/-- The maximum `maxProdPartMultiplicity n` is attained by some partition $p \vdash n$. -/
theorem exists_prodPartMultiplicity_eq_max (n : ℕ) :
    ∃ p : n.Partition, prodPartMultiplicity p = maxProdPartMultiplicity n := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (prodPartMultiplicity (n := n))
  exact ⟨p, hp.symm⟩

/-- Product $g(p, n) = \prod_{c \in \mathrm{supp}(p)} \lfloor m_c(p) / 2 \rfloor$ of halved
distinct-part multiplicities of a partition $p \vdash n$. -/
def prodHalfPartMultiplicity {n : ℕ} (p : n.Partition) : ℕ :=
  ∏ c ∈ p.parts.toFinset, p.parts.count c / 2

theorem prodHalfPartMultiplicity_def {n : ℕ} (p : n.Partition) :
    prodHalfPartMultiplicity p = ∏ c ∈ p.parts.toFinset, p.parts.count c / 2 := rfl

/-- Extremal halved-multiplicity product $\tilde{g}(n) = \max_{p \vdash n} g(p, n)$. -/
def maxProdHalfPartMultiplicity (n : ℕ) : ℕ :=
  Finset.univ.sup (prodHalfPartMultiplicity (n := n))

theorem maxProdHalfPartMultiplicity_def (n : ℕ) :
    maxProdHalfPartMultiplicity n = Finset.univ.sup (prodHalfPartMultiplicity (n := n)) := rfl

/-- Every partition $p \vdash n$ satisfies
`prodHalfPartMultiplicity p ≤ maxProdHalfPartMultiplicity n`. -/
theorem prodHalfPartMultiplicity_le_max {n : ℕ} (p : n.Partition) :
    prodHalfPartMultiplicity p ≤ maxProdHalfPartMultiplicity n :=
  Finset.le_sup (Finset.mem_univ p)

/-- The maximum `maxProdHalfPartMultiplicity n` is attained by some partition $p \vdash n$. -/
theorem exists_prodHalfPartMultiplicity_eq_max (n : ℕ) :
    ∃ p : n.Partition, prodHalfPartMultiplicity p = maxProdHalfPartMultiplicity n := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (prodHalfPartMultiplicity (n := n))
  exact ⟨p, hp.symm⟩

/-- Concrete single odd-cycle benchmarks for $\lambda = [3], [5], [7]$:
$[2^*, 1^*]$ lower bounds evaluate to $2$, $8$, and $48$ respectively. -/
theorem table1_single_odd_cycle_benchmarks :
    (twoOneColumnSumNat (Nat.Partition.indiscrete 3) = 2 ∧
      2 ≤ columnSumNat (Nat.Partition.indiscrete 3)) ∧
    (twoOneColumnSumNat (Nat.Partition.indiscrete 5) = 8 ∧
      8 ≤ columnSumNat (Nat.Partition.indiscrete 5)) ∧
    (twoOneColumnSumNat (Nat.Partition.indiscrete 7) = 48 ∧
      48 ≤ columnSumNat (Nat.Partition.indiscrete 7)) := by
  have h3 : twoOneColumnSumNat (Nat.Partition.indiscrete 3) = 2 := by
    rw [twoOneColumnSumNat_indiscrete_odd (by decide)]; decide
  have h5 : twoOneColumnSumNat (Nat.Partition.indiscrete 5) = 8 := by
    rw [twoOneColumnSumNat_indiscrete_odd (by decide)]; decide
  have h7 : twoOneColumnSumNat (Nat.Partition.indiscrete 7) = 48 := by
    rw [twoOneColumnSumNat_indiscrete_odd (by decide)]; decide
  exact ⟨⟨h3, h3 ▸ twoOneColumnSumNat_le_columnSumNat _⟩,
    ⟨h5, h5 ▸ twoOneColumnSumNat_le_columnSumNat _⟩,
    ⟨h7, h7 ▸ twoOneColumnSumNat_le_columnSumNat _⟩⟩

/-- Concrete uniform odd-cycle benchmarks for $\lambda = [3^2]$ and $\lambda = [3^3]$:
$[2^*, 1^*]$ lower bounds evaluate to $16$ and $112$ respectively. -/
theorem table2_rect_odd_benchmarks :
    (twoOneColumnSumNat (rectPartition 3 2 (by decide)) = 16 ∧
      16 ≤ columnSumNat (rectPartition 3 2 (by decide))) ∧
    (twoOneColumnSumNat (rectPartition 3 3 (by decide)) = 112 ∧
      112 ≤ columnSumNat (rectPartition 3 3 (by decide))) := by
  have h32 : twoOneColumnSumNat (rectPartition 3 2 (by decide)) = 16 := by
    rw [twoOneColumnSumNat_rect_odd (by decide) 2]; decide
  have h33 : twoOneColumnSumNat (rectPartition 3 3 (by decide)) = 112 := by
    rw [twoOneColumnSumNat_rect_odd (by decide) 3]; decide
  exact ⟨⟨h32, h32 ▸ twoOneColumnSumNat_le_columnSumNat _⟩,
    ⟨h33, h33 ▸ twoOneColumnSumNat_le_columnSumNat _⟩⟩

/-- Concrete benchmark for $\lambda = [2^2] \vdash 4$: $C_{[2, 1^2], [2^2]}^{\;\;\;[2, 1^2]} = 1$,
$C_{[2^2], [2^2]}^{\;\;\;[2^2]} = 2$, and the $[2^*, 1^*]$ lower bound is $3 \le G_{[2^2]}$. -/
theorem table3_two_two_benchmark :
    let lam := rectPartition 2 2 (by decide)
    classStructureConstant (twoOnePartition 4 1 (by decide)) lam
        (twoOnePartition 4 1 (by decide)) = 1 ∧
    classStructureConstant (twoOnePartition 4 2 (by decide)) lam
        (twoOnePartition 4 2 (by decide)) = 2 ∧
    twoOneColumnSumNat lam = 3 ∧ 3 ≤ columnSumNat lam := by
  intro lam
  have heven : isEvenPartition lam :=
    (isEvenPartition_rectPartition_of_even_iff (by decide) ⟨1, rfl⟩).mpr ⟨1, rfl⟩
  have hsum : twoOneColumnSumNat lam = 3 := by
    rw [twoOneColumnSumNat_rect_two_even 1]; decide
  have hpt : ∀ (heven' : isEvenPartition lam) (k : ℕ)
      (hk' : k ≤ oddPairCap lam + evenPairCap lam),
      muEll lam heven' k hk' = twoOnePartition 4 (1 + k) (by
        have hcap : oddPairCap lam + evenPairCap lam = 1 := by
          rw [oddPairCap_rectPartition_of_even (by decide) ⟨1, rfl⟩,
            evenPairCap_rectPartition_of_even (by decide) ⟨1, rfl⟩]
        omega) := fun heven' k hk' ↦ by
    rw [muEll_def, twoOnePartition_inj]; simp [lam]
  have h0 : classStructureConstant (twoOnePartition 4 1 (by decide)) lam
      (twoOnePartition 4 1 (by decide)) = 1 := by
    refine Nat.cast_injective (R := ℚ) ?_
    have hdiag := classStructureConstant_muEll_diag_rect_even (b := 2) (q := 2) (k := 0)
      (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩ (by decide)
    dsimp only at hdiag
    rw [hpt _ 0 _] at hdiag
    simp only [add_zero] at hdiag
    exact hdiag.trans (by norm_num)
  have h1 : classStructureConstant (twoOnePartition 4 2 (by decide)) lam
      (twoOnePartition 4 2 (by decide)) = 2 := by
    refine Nat.cast_injective (R := ℚ) ?_
    have hdiag := classStructureConstant_muEll_diag_rect_even (b := 2) (q := 2) (k := 1)
      (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩ (by decide)
    dsimp only at hdiag
    rw [hpt _ 1 _] at hdiag
    simp only [Nat.reduceAdd] at hdiag
    exact hdiag.trans (by norm_num)
  exact ⟨h0, h1, hsum, hsum ▸ twoOneColumnSumNat_le_columnSumNat lam⟩

/-- Concrete benchmark for $\lambda = [2^2, 1^2] \vdash 6$: diagonal structure constants at
$\mu_0 = [2, 1^4]$, $\mu_1 = [2^2, 1^2]$, and $\mu_2 = [2^3]$ evaluate to $6$, $4$, and $6$,
summing to $16 \le G_{[2^2, 1^2]}$. -/
theorem table3_two_two_one_one_benchmark :
    let lam : (6 : ℕ).Partition := Nat.Partition.ofSums 6 {2, 2, 1, 1} (by decide)
    classStructureConstant (twoOnePartition 6 1 (by decide)) lam
        (twoOnePartition 6 1 (by decide)) = 6 ∧
    classStructureConstant (twoOnePartition 6 2 (by decide)) lam
        (twoOnePartition 6 2 (by decide)) = 4 ∧
    classStructureConstant (twoOnePartition 6 3 (by decide)) lam
        (twoOnePartition 6 3 (by decide)) = 6 ∧
    twoOneColumnSumNat lam = 16 ∧ 16 ≤ columnSumNat lam := by
  intro lam
  have hparts : lam.parts = {2, 2, 1, 1} := by simp [lam]
  have hcard : lam.parts.card = 4 := by rw [hparts]; decide
  have hQ : evenPartCount lam = 2 := by rw [evenPartCount_def, hparts]; decide
  have hc1 : lam.parts.count 1 = 2 := by rw [hparts]; decide
  have hc2 : lam.parts.count 2 = 2 := by rw [hparts]; decide
  have hto : lam.parts.toFinset = {1, 2} := by ext x; simp [hparts]; omega
  have htP : oddPairCap lam = 1 := by
    rw [oddPairCap_def, hto, show ({1, 2} : Finset ℕ).filter Odd = {1} by decide,
      Finset.sum_singleton, hc1]
  have htQ : evenPairCap lam = 1 := by
    rw [evenPairCap_def, hto, show ({1, 2} : Finset ℕ).filter Even = {2} by decide,
      Finset.sum_singleton, hc2]
  have heven : isEvenPartition lam := by
    rw [isEvenPartition_iff]; change Even (evenPartCount lam); rw [hQ]; exact ⟨1, rfl⟩
  let c1 : lam.parts.toFinset := ⟨1, by rw [hto]; simp⟩
  let c2 : lam.parts.toFinset := ⟨2, by rw [hto]; simp⟩
  have hpair_set : (Finset.univ : Finset lam.parts.toFinset) = {c1, c2} := by
    ext c
    have hc : c.1 ∈ ({1, 2} : Finset ℕ) := hto ▸ c.2
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff] at hc ⊢
    exact hc
  have hcne : c1 ≠ c2 := by simp [c1, c2]
  have hcnt1 : lam.parts.count c1.1 / 2 + 1 = 2 := by
    change lam.parts.count 1 / 2 + 1 = 2; rw [hc1]
  have hcnt2 : lam.parts.count c2.1 / 2 + 1 = 2 := by
    change lam.parts.count 2 / 2 + 1 = 2; rw [hc2]
  let e : (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ≃ Fin 2 × Fin 2 :=
    { toFun := fun k ↦ (Fin.cast hcnt1 (k c1), Fin.cast hcnt2 (k c2))
      invFun := fun p c ↦
        if h : c = c1 then Fin.cast (by rw [h]; exact hcnt1.symm) p.1
        else Fin.cast (by
          have hc2_eq : c = c2 := by
            have := Finset.mem_univ c
            rw [hpair_set, Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left h
          rw [hc2_eq]; exact hcnt2.symm) p.2
      left_inv := fun k ↦ funext fun c ↦ by
        have hc := Finset.mem_univ c
        rw [hpair_set, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Fin.ext (by simp)
        · exact Fin.ext (by simp [hcne.symm])
      right_inv := fun p ↦ Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp [hcne.symm])) }
  have hoddPair : ∀ p : Fin 2 × Fin 2, oddPairSum (e.symm p) = p.1.1 := fun p ↦ by
    rw [oddPairSum_def]
    have hflt : Finset.univ.filter (fun c : lam.parts.toFinset ↦ Odd c.1) = {c1} := by
      ext c; have hc := Finset.mem_univ c
      rw [hpair_set, Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hc with rfl | rfl
      · simp [c1]
      · simp [c1, c2, hcne.symm]
    rw [hflt, Finset.sum_singleton]; simp [e]
  have hevenPair : ∀ p : Fin 2 × Fin 2, evenPairSum (e.symm p) = p.2.1 := fun p ↦ by
    rw [evenPairSum_def]
    have hflt : Finset.univ.filter (fun c : lam.parts.toFinset ↦ Even c.1) = {c2} := by
      ext c; have hc := Finset.mem_univ c
      rw [hpair_set, Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hc with rfl | rfl
      · simp [c1, c2, hcne]
      · simp [c2]
    rw [hflt, Finset.sum_singleton]; simp [e, hcne.symm]
  have heval : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam),
      (classStructureConstant (muEll lam heven ℓ hℓ) lam (muEll lam heven ℓ hℓ) : ℚ) =
        (2 : ℚ) ^ ((1 : ℤ) - 2 + 2 * (ℓ : ℤ)) * (((1 + ℓ : ℕ)! : ℚ)) *
          (((4 - 2 * ℓ : ℕ)! : ℚ)) *
          ∑ K ∈ Finset.range 2, ∑ L ∈ Finset.range 2,
            (if K + L = ℓ then (1 : ℚ) / (2 : ℚ) ^ (2 * K) else 0) *
              ((2 - 2 * L).choose ((2 - 2 * L) / 2) : ℚ) *
              ∑ a : Fin 2, ∑ b : Fin 2,
                (if a.1 = K ∧ b.1 = L then
                  (1 / ((1 : ℚ) ^ a.1 * (a.1 ! : ℚ) * ((2 - 2 * a.1)! : ℚ))) *
                  (1 / ((2 : ℚ) ^ b.1 * (b.1 ! : ℚ) * ((2 - 2 * b.1)! : ℚ)))
                else 0) := fun ℓ hℓ ↦ by
    rw [classStructureConstant_muEll_diag, hcard, hQ, htP, htQ,
      show (6 - 4) / 2 = 1 by decide,
      show (((6 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) / 2 = 1 by decide]
    congr 1; refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
    congr 1; rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hoddPair (a, b), hevenPair (a, b)]
    split_ifs
    · rw [hpair_set, Finset.prod_pair hcne]
      simp [e, hcne.symm, c1, c2, hc1, hc2]
    · rfl
  have hpt : ∀ (j : ℕ) (hj : j ≤ 2),
      ∃ hℓ : j ≤ oddPairCap lam + evenPairCap lam,
        muEll lam heven j hℓ = twoOnePartition 6 (1 + j) (by omega) := fun j hj ↦
    ⟨by rw [htP, htQ]; omega, by rw [muEll_def, twoOnePartition_inj, hcard]⟩
  have hc_0 : classStructureConstant (twoOnePartition 6 1 (by decide)) lam
      (twoOnePartition 6 1 (by decide)) = 6 := by
    refine Nat.cast_injective (R := ℚ) ?_
    obtain ⟨hℓ, hmu⟩ := hpt 0 (by decide)
    rw [← hmu, heval 0 hℓ]; simp [Finset.sum_range_succ, Fin.sum_univ_two]; norm_num
  have hc_1 : classStructureConstant (twoOnePartition 6 2 (by decide)) lam
      (twoOnePartition 6 2 (by decide)) = 4 := by
    refine Nat.cast_injective (R := ℚ) ?_
    obtain ⟨hℓ, hmu⟩ := hpt 1 (by decide)
    rw [← hmu, heval 1 hℓ]; simp [Finset.sum_range_succ, Fin.sum_univ_two]; norm_num
  have hc_2 : classStructureConstant (twoOnePartition 6 3 (by decide)) lam
      (twoOnePartition 6 3 (by decide)) = 6 := by
    refine Nat.cast_injective (R := ℚ) ?_
    obtain ⟨hℓ, hmu⟩ := hpt 2 (by decide)
    rw [← hmu, heval 2 hℓ]; simp [Finset.sum_range_succ, Fin.sum_univ_two]; norm_num
  have hsum : twoOneColumnSumNat lam = 16 := by
    rw [twoOneColumnSumNat_eq_sum_range lam heven,
      Finset.sum_congr (by rw [htP, htQ]) fun _ _ ↦ rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hpt0 : ∀ (j : ℕ) (hj : j ≤ 2),
        (if hℓ : j ≤ oddPairCap lam + evenPairCap lam then
          classStructureConstant (muEll lam heven j hℓ) lam (muEll lam heven j hℓ)
        else 0) = classStructureConstant (twoOnePartition 6 (1 + j) (by omega)) lam
          (twoOnePartition 6 (1 + j) (by omega)) := fun j hj ↦ by
      obtain ⟨hℓ, hmu⟩ := hpt j hj
      split_ifs
      rw [hmu]
    rw [hpt0 0 (by decide), hpt0 1 (by decide), hpt0 2 (by decide), hc_0, hc_1, hc_2]
  exact ⟨hc_0, hc_1, hc_2, hsum, hsum ▸ twoOneColumnSumNat_le_columnSumNat lam⟩

end Papers.arxiv_2406_17613
