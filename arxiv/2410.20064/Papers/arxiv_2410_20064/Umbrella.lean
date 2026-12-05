module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some restricted
   partition functions in terms of 2-adic valuation", arXiv:2410.20064 (v1),
   https://arxiv.org/abs/2410.20064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20064.DistinctParts
public import Papers.arxiv_2410_20064.EvenDenominator
public import Papers.arxiv_2410_20064.OddDenominator
public import Papers.arxiv_2410_20064.Preliminaries

/-!
# Some Restricted Partition Functions in Terms of $2$-Adic Valuation

Umbrella module for the Lean 4 formalization of Sabi Biswas and Nipen Saikia,
*Some restricted partition functions in terms of $2$-adic valuation*, `arXiv:2410.20064v1`
(`arXiv:2410.20064`, 2024-10-26).

All definitions, generating-function identities, infinite $2$-adic binomial product representations,
exact finite binomial-multiplicity formulas, and small-$n$ benchmark evaluations in Sections 1 and 2
of `arXiv:2410.20064v1` are proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on paper-independent `PaperLib` foundations
(`PaperLib.Combinatorics.Overpartition.EvenParts` and
`PaperLib.Combinatorics.Enumerative.BinomialPartitionProduct`).

## Module overview and source correspondence

- `Papers.«arxiv-2410.20064».Preliminaries` (Section 1, lines 134–158; Section 2 equations
  `(2.2)`/`\label{o1}`, `(2.3)`/`\label{o2}`, `(2.4)`/`\label{o4}`, `(2.5)`/`\label{o5}`):
  - Canonical `PaperLib` carrier recalls (`multiplicityTuples`, `boundedMultiplicityTuples`,
    `partitionMultiplicityEquiv`, `evenParts`, `evenPartitionCount`, `evenPartsEquiv`,
    `evenPartitionSeries`, `binomialPartitionSum`), `sum_partitionMultiplicityEquiv`, and $n = 3$
    benchmarks (`card_partition_three`, `multiplicityTuples_three`).
  - Maximum-power characterizations of $v_2(n)$ (`isGreatest_dvd_two_pow_padicValNat`,
    `padicValNat_two_eq_sSup`, `isGreatest_dvd_two_pow_padicValInt`, `padicValInt_two_eq_sSup`),
    $v_2(0) = \infty$ (`emultiplicity_two_zero_nat`, `emultiplicity_two_zero_int`), and
    $v_2(4n - 2) = 1$ (`padicValNat_four_mul_sub_two`, `padicValInt_four_mul_sub_two`).
  - Analytic generating functions on $\lVert q \rVert < 1$ for $p(n)$
    (`tsum_complex_card_partition_eq_one_div_qPochhammerInf`) and $\overline{p}(n)$
    (`tsum_complex_overpartitionCount_eq_div_qPochhammerInf`), dyadic infinite products
    (`inv_one_sub_complex_eq_tprod_one_add_pow_two_pow`,
    `inv_one_sub_pow_odd_complex_eq_tprod_two_pow`), and the formal-to-analytic binomial-product
    engine recalled from `PaperLib.Combinatorics.Enumerative.BinomialPartitionProduct`.
- `Papers.«arxiv-2410.20064».OddDenominator` (Section 2, lines 160–256):
  - Theorem 2.1 (`\label{th1}`, `\label{1}`), Corollary 2.2 (`\label{th2}`, `\label{o4}`,
    `\label{o5}`), and Remark 2.3 for overpartitions into odd parts $\overline{p}_o(n)$:
    `oddOverpartitionVal`, `tsum_oddOverpartitionCount_eq_div_qPochhammerInf_complex`,
    `tsum_oddOverpartitionCount_eq_tprod_pnat_complex`,
    `oddOverpartitionCount_eq_sum_boundedMultiplicityTuples`, `oddOverpartitionCount_five`.
  - Theorem 2.4 (`\label{th3}`, `\label{2}`), Corollary 2.5 (`\label{thm1}`), and Remark 2.6 for
    partitions into distinct even parts and unrestricted odd parts $\mathrm{ped}(n)$:
    `pedVal`, `tsum_pedCount_eq_div_qPochhammerInf_complex`,
    `tsum_pedCount_eq_tprod_pnat_complex`, `pedCount_eq_sum_boundedMultiplicityTuples`,
    `pedCount_five`.
- `Papers.«arxiv-2410.20064».DistinctParts` (Section 2, lines 258–290):
  - Theorem 2.7 (`\label{th4}`, `\label{3}`), Corollary 2.8 (`\label{thm2}`), and Remark 2.9 for
    partitions into distinct parts $p_d(n)$:
    `tsum_distincts_eq_one_div_qPochhammerInf_complex`,
    `tsum_distincts_eq_tprod_pnat_padicValNat_complex`,
    `card_distincts_eq_sum_boundedMultiplicityTuples`, `card_distincts_five`.
- `Papers.«arxiv-2410.20064».EvenDenominator` (Section 2, lines 292–366):
  - Theorem 2.10 (`\label{th5}`, `\label{4}`), Corollary 2.11 (`\label{thm3}`), and Remark 2.12 for
    partitions into distinct odd parts and unrestricted even parts $\mathrm{pod}(n)$:
    `podVal`, `tsum_complex_podCount_eq_div_qPochhammerInf`,
    `tsum_complex_podCount_eq_tprod_pnat`, `podCount_eq_sum_boundedMultiplicityTuples`,
    `podCount_five`.
  - Theorem 2.13 (`\label{th6}`, `\label{5}`), Corollary 2.14 (`\label{thm4}`), and Remark 2.15 for
    partitions into even parts $p_e(n)$:
    `tsum_complex_evenPartitionCount_eq_one_div_qPochhammerInf`,
    `tsum_complex_evenPartitionCount_eq_tprod_pnat`,
    `evenPartitionCount_eq_sum_boundedMultiplicityTuples`, `evenPartitionCount_eight`.

## Main declarations

- `Papers.«arxiv-2410.20064».exists_complex_unit_disc_joint_identities`: joint non-vacuity witness
  exhibiting a non-real complex point $q = i / 2$ ($\lVert q \rVert < 1$, $\mathrm{Im}(q) \ne 0$)
  at which all five analytic generating-function and $2$-adic infinite-product identities hold
  simultaneously with nonvanishing values.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_20064

/-- Joint complex unit-disc witness showing that at the non-real point $q = i / 2 \in \mathbb{C}$
($\lVert q \rVert < 1$, $\mathrm{Im}(q) \ne 0$), all five restricted partition generating series are
nonzero and simultaneously satisfy their $2$-adic infinite-product representations. -/
theorem exists_complex_unit_disc_joint_identities :
    ∃ q : ℂ, ‖q‖ < 1 ∧ q.im ≠ 0 ∧
      (∑' n : ℕ, (Nat.Partition.oddOverpartitionCount n : ℂ) * q ^ n) ≠ 0 ∧
      (∑' n : ℕ, (Nat.Partition.oddOverpartitionCount n : ℂ) * q ^ n) =
        (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ oddOverpartitionVal n) ∧
      (∑' n : ℕ, (Nat.Partition.pedCount n : ℂ) * q ^ n) ≠ 0 ∧
      (∑' n : ℕ, (Nat.Partition.pedCount n : ℂ) * q ^ n) =
        (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ pedVal n) ∧
      (∑' n : ℕ, ((Nat.Partition.distincts n).card : ℂ) * q ^ n) ≠ 0 ∧
      (∑' n : ℕ, ((Nat.Partition.distincts n).card : ℂ) * q ^ n) =
        (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (4 * (n : ℕ) - 2)) ∧
      (∑' n : ℕ, (Nat.Partition.podCount n : ℂ) * q ^ n) ≠ 0 ∧
      (∑' n : ℕ, (Nat.Partition.podCount n : ℂ) * q ^ n) =
        (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n) ∧
      (∑' n : ℕ, (evenPartitionCount n : ℂ) * q ^ n) ≠ 0 ∧
      (∑' n : ℕ, (evenPartitionCount n : ℂ) * q ^ n) =
        (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ)) := by
  let q : ℂ := Complex.I / 2
  have hq : ‖q‖ < 1 := by
    rw [show q = Complex.I / 2 from rfl, norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have him : q.im ≠ 0 := by simp [q]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hnegq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hnegq2 : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hq2
  have hden_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_odd_complex_ne_zero hq
  have hden_even : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_complex_sq_self_ne_zero hq
  have hnum_odd : TauCeti.qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnegq
  have hnum_even : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnegq2
  refine ⟨q, hq, him, ?_, tsum_oddOverpartitionCount_eq_tprod_pnat_complex hq,
    ?_, tsum_pedCount_eq_tprod_pnat_complex hq,
    ?_, tsum_distincts_eq_tprod_pnat_padicValNat_complex hq,
    ?_, tsum_complex_podCount_eq_tprod_pnat hq,
    ?_, tsum_complex_evenPartitionCount_eq_tprod_pnat hq⟩
  · rw [tsum_oddOverpartitionCount_eq_div_qPochhammerInf_complex hq]
    exact div_ne_zero hnum_odd hden_odd
  · rw [tsum_pedCount_eq_div_qPochhammerInf_complex hq]
    exact div_ne_zero hnum_even hden_odd
  · rw [tsum_distincts_eq_one_div_qPochhammerInf_complex hq]
    exact one_div_ne_zero hden_odd
  · rw [tsum_complex_podCount_eq_div_qPochhammerInf hq]
    exact div_ne_zero hnum_odd hden_even
  · rw [tsum_complex_evenPartitionCount_eq_one_div_qPochhammerInf hq]
    exact one_div_ne_zero hden_even

end Papers.arxiv_2410_20064
