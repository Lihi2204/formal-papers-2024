module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews and Mohamed El Bachraoui,
   "Identities involving partitions with distinct even parts and $4$-regular partitions",
   arXiv:2410.02738 (v1), https://arxiv.org/abs/2410.02738v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02738.Defs
public import Papers.arxiv_2410_02738.RestrictedSeries

import Papers.arxiv_2410_02738.AnalyticIdentities

/-!
# Generating Series and Partition Identities for Restricted Distinct-Even Partitions

Convergent generating-function identities on the open complex unit disk $\lVert q \rVert < 1$ and
enumerative partition identities relating the three restricted distinct-even-part counting
functions $\mathrm{DE1}(n)$, $\mathrm{DE2}(n)$, and $\mathrm{DE3}(n)$ (`Nat.Partition.de1Count`,
`Nat.Partition.de2Count`, `Nat.Partition.de3Count`) to $4$-regular partitions
(`arXiv:2410.02738v1`, Section 2):

- **Largest-odd-part generating series**: grouping `de1Parts n` and `de2Parts n` by their unique
  largest odd part $2k + 1$ (`de1MaxFiber`, `de2MaxFiber`) and exchanging summation order via
  absolute convergence on $\mathbb{N} \times \mathbb{N}$ identifies the power series of
  `de1Count` and `de2Count` with hypergeometric $q$-series, while the disjoint decomposition
  `de1Count n = de2Count n + de3Count n` yields the corresponding $q$-series for `de3Count`.
- **Infinite-product bridges**: combining these combinatorial generating series with the analytic
  summation formulas of `QSeries` expresses all three power series in terms of infinite
  $q$-Pochhammer quotients generating $4$-regular partitions.
- **Enumerative partition corollaries**: multiplying by $1 + q$ or $1 + q^3$ and extracting power
  series coefficients on $\lVert q \rVert < 1$ establishes the four partition identities of
  Section 2. For $\mathrm{DE2}(n) + \mathrm{DE2}(n - 3)$ (`0 < n`), the standard convention that
  partition counts vanish at negative arguments is modeled faithfully via
  `Function.extend (Nat.cast : ℕ → ℤ) de2Count 0`, paired with the direct natural-number
  specialization for `3 ≤ n`.

## Main declarations

- **$\mathrm{DE1}$ generating series**:
  - `Nat.Partition.hasSum_de1Count_mul_pow`, `Nat.Partition.tsum_de1Count_mul_pow`,
    `Nat.Partition.hasSum_de1Count_mul_pow_qPochhammerInf`
- **$\mathrm{DE2}$ generating series**:
  - `Nat.Partition.hasSum_de2Count_mul_pow`, `Nat.Partition.tsum_de2Count_mul_pow`,
    `Nat.Partition.hasSum_de2Count_mul_pow_qPochhammerInf`
- **$\mathrm{DE3}$ generating series**:
  - `Nat.Partition.hasSum_de3Count_mul_pow`, `Nat.Partition.tsum_de3Count_mul_pow`,
    `Nat.Partition.hasSum_de3Count_mul_pow_qPochhammerInf`
- **Enumerative partition corollaries**:
  - `Nat.Partition.de1Count_add_sub_one_eq_card_fourRegular`
  - `Nat.Partition.de2Count_add_extend_sub_three_eq_card_fourRegularGtOne`,
    `Nat.Partition.de2Count_add_sub_three_eq_card_fourRegularGtOne`
  - `Nat.Partition.de3Count_add_two_add_sub_one_eq_card_fourRegular`
  - `Nat.Partition.de3Count_add_two_add_sub_one_eq_de1Count_add_sub_one`
- **Concrete intended-domain non-vacuity witness**:
  - `Nat.Partition.nonvacuity_de_identities_half`

## Source correspondence

Source file: `main.tex` (`arXiv:2410.02738v1`,
`\label{sec results}`):

- `\label{DE1}` and bridge to `\label{main id-1}` (`lines 143–159`):
  `hasSum_de1Count_mul_pow`, `tsum_de1Count_mul_pow`, `hasSum_de1Count_mul_pow_qPochhammerInf`.
- `\label{cor main-1}` (`lines 162–164`): `de1Count_add_sub_one_eq_card_fourRegular`.
- `\label{DE2}` and bridge to `\label{main-id-2}` (`lines 189–209`):
  `hasSum_de2Count_mul_pow`, `tsum_de2Count_mul_pow`, `hasSum_de2Count_mul_pow_qPochhammerInf`.
- `\label{cor main-2}` (`lines 213–215`):
  `de2Count_add_extend_sub_three_eq_card_fourRegularGtOne`,
  `de2Count_add_sub_three_eq_card_fourRegularGtOne`.
- `\label{DE3}` and bridge to `\label{main-id-3}` (`lines 229–249`):
  `hasSum_de3Count_mul_pow`, `tsum_de3Count_mul_pow`, `hasSum_de3Count_mul_pow_qPochhammerInf`.
- `\label{cor main-3}` (`lines 252–254`): `de3Count_add_two_add_sub_one_eq_card_fourRegular`.
- Unlabeled closing corollary of `\label{sec results}` (`lines 269–274`):
  `de3Count_add_two_add_sub_one_eq_de1Count_add_sub_one`.
-/

public section

namespace Papers.arxiv_2410_02738

open _root_.Nat (Partition)
open _root_.Nat.Partition

namespace Nat.Partition

/-! ### Private Analytic and Power-Series Shift Helpers -/

private lemma one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {d : ℕ} (hd : d ≠ 0) :
    1 + q ^ d ≠ 0 := by
  intro h
  have hlt : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd
  have heq : q ^ d = -1 := eq_neg_of_add_eq_zero_right h
  rw [heq, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {d : ℕ} (hd : d ≠ 0) :
    1 - q ^ d ≠ 0 := by
  intro h
  have hlt : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd
  have heq : q ^ d = 1 := (sub_eq_zero.mp h).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Shared Fubini/Tonelli double-series evaluation for partition counts decomposed into
largest-odd-part fibers `fiber k n` with weight shift `shift k`. -/
private lemma hasSum_count_of_maxFiber
    (partsSet : ∀ n : ℕ, Finset (Nat.Partition n))
    (cnt : ℕ → ℕ)
    (fiber : ℕ → ∀ n : ℕ, Finset (Nat.Partition n))
    (shift : ℕ → ℕ)
    (hcnt_def : ∀ n : ℕ, cnt n = (partsSet n).card)
    (hcnt_sum : ∀ n : ℕ, cnt n = ∑ k ∈ Finset.range n, (fiber k n).card)
    (hfiber_card : ∀ k n : ℕ,
      (fiber k n).card =
        if shift k ≤ n then
          ((evenDistinctParts (n - shift k)).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card
        else 0)
    (hshift_gt : ∀ k : ℕ, k < shift k)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (cnt n : ℂ) * q ^ n)
      (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (shift n) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1)) := by
  let F : ℕ → ℕ → ℂ := fun n k ↦ ((fiber k n).card : ℂ) * q ^ n
  have hvanish : ∀ n k : ℕ, shift k > n → (fiber k n).card = 0 := fun n k hgt ↦ by
    simp only [hfiber_card k n, not_le.mpr hgt, ↓reduceIte]
  have hrow_norm : ∀ n : ℕ, HasSum (fun k : ℕ ↦ ‖F n k‖) (((partsSet n).card : ℝ) * ‖q‖ ^ n) :=
    fun n ↦ by
      have hfin : HasSum (fun k : ℕ ↦ ‖F n k‖) (∑ k ∈ Finset.range n, ‖F n k‖) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          have hnk : n ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
          simp only [F, hvanish n k (hnk.trans_lt (hshift_gt k)), Nat.cast_zero, zero_mul,
            norm_zero]
      have hsum_eq : (∑ k ∈ Finset.range n, ‖F n k‖) = ((partsSet n).card : ℝ) * ‖q‖ ^ n := by
        calc
          (∑ k ∈ Finset.range n, ‖F n k‖)
              = ∑ k ∈ Finset.range n, ((fiber k n).card : ℝ) * ‖q‖ ^ n :=
                Finset.sum_congr rfl fun k _ ↦ by
                  simp only [F, norm_mul, norm_pow, Complex.norm_natCast]
          _ = ((∑ k ∈ Finset.range n, (fiber k n).card : ℕ) : ℝ) * ‖q‖ ^ n := by
                rw [← Finset.sum_mul, Nat.cast_sum]
          _ = ((partsSet n).card : ℝ) * ‖q‖ ^ n := by rw [← hcnt_sum n, hcnt_def n]
      exact hsum_eq ▸ hfin
  have hF_sum : Summable (Function.uncurry F) := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ (hrow_norm n).summable,
      (summable_card_subset_partition_mul_pow_real partsSet (norm_nonneg q) hq).congr fun n ↦
        (hrow_norm n).tsum_eq.symm⟩
  have hrow : ∀ n : ℕ, HasSum (fun k : ℕ ↦ F n k) ((cnt n : ℂ) * q ^ n) := fun n ↦ by
    have hfin : HasSum (fun k : ℕ ↦ F n k) (∑ k ∈ Finset.range n, F n k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hnk : n ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
        simp only [F, hvanish n k (hnk.trans_lt (hshift_gt k)), Nat.cast_zero, zero_mul]
    have hsum_eq : (∑ k ∈ Finset.range n, F n k) = (cnt n : ℂ) * q ^ n := by
      simp only [F, ← Finset.sum_mul, ← Nat.cast_sum, ← hcnt_sum n]
    exact hsum_eq ▸ hfin
  have hcol : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F n k)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k * q ^ (shift k) /
        TauCeti.qPochhammer q (q ^ 2) (k + 1)) := fun k ↦ by
    have hsh : HasSum (fun m : ℕ ↦ F (m + shift k) k)
        (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k * q ^ (shift k) /
          TauCeti.qPochhammer q (q ^ 2) (k + 1)) := by
      have hmul :=
        (hasSum_evenDistinctParts_le_two_mul_add_one k hq).mul_right (q ^ (shift k))
      rw [div_mul_eq_mul_div] at hmul
      refine hmul.congr_fun fun m ↦ ?_
      have hcard :
          ((evenDistinctParts (m + shift k - shift k)).filter
            (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card =
          ((evenDistinctParts m).filter
            (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card :=
        congrArg
          (fun r ↦ ((evenDistinctParts r).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card)
          (Nat.add_sub_cancel m (shift k))
      simp only [F, hfiber_card k (m + shift k), Nat.le_add_left, ↓reduceIte, hcard, pow_add,
        mul_assoc]
    have hrange_zero : ∑ n ∈ Finset.range (shift k), F n k = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        simp only [F, hvanish n k (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul]
    have hall := (hasSum_nat_add_iff (f := fun n ↦ F n k) (shift k)).mp hsh
    rwa [hrange_zero, add_zero] at hall
  have hcnt_sum_c : Summable (fun n : ℕ ↦ (cnt n : ℂ) * q ^ n) :=
    (summable_card_subset_partition_mul_pow partsSet hq).congr fun n ↦ by rw [← hcnt_def n]
  have hval :
      (∑' n : ℕ, (cnt n : ℂ) * q ^ n) =
        ∑' k : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k * q ^ (shift k) /
          TauCeti.qPochhammer q (q ^ 2) (k + 1) := by
    calc
      (∑' n : ℕ, (cnt n : ℂ) * q ^ n)
          = ∑' n : ℕ, ∑' k : ℕ, F n k := tsum_congr fun n ↦ (hrow n).tsum_eq.symm
      _ = ∑' k : ℕ, ∑' n : ℕ, F n k := hF_sum.tsum_comm.symm
      _ = ∑' k : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k * q ^ (shift k) /
            TauCeti.qPochhammer q (q ^ 2) (k + 1) := tsum_congr fun k ↦ (hcol k).tsum_eq
  exact hval ▸ hcnt_sum_c.hasSum

private lemma hasSum_shift_mul_pow {c : ℕ → ℂ} {q S : ℂ} (d : ℕ)
    (hc : HasSum (fun n : ℕ ↦ c n * q ^ n) S) :
    HasSum (fun n : ℕ ↦ (if d ≤ n then c (n - d) else 0) * q ^ n) (q ^ d * S) := by
  let g : ℕ → ℂ := fun n ↦ (if d ≤ n then c (n - d) else 0) * q ^ n
  have hsh : HasSum (fun m : ℕ ↦ g (m + d)) (q ^ d * S) :=
    (hc.mul_left (q ^ d)).congr_fun fun m ↦ by
      simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
  have hrange : ∑ n ∈ Finset.range d, g n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp only [g, not_le.mpr (Finset.mem_range.mp hn), ↓reduceIte, zero_mul]
  have hall := (hasSum_nat_add_iff d).mp hsh
  rwa [hrange, add_zero] at hall

private lemma hasSum_one_add_pow_mul {c : ℕ → ℂ} {q S : ℂ} (d : ℕ)
    (hc : HasSum (fun n : ℕ ↦ c n * q ^ n) S) :
    HasSum (fun n : ℕ ↦ (c n + if d ≤ n then c (n - d) else 0) * q ^ n)
      ((1 + q ^ d) * S) := by
  simpa only [add_mul, one_mul] using hc.add (hasSum_shift_mul_pow d hc)

private lemma hasSum_single_pow (k : ℕ) (a q : ℂ) :
    HasSum (fun n : ℕ ↦ (if n = k then a else 0) * q ^ n) (a * q ^ k) :=
  (hasSum_ite_eq k (a * q ^ k)).congr_fun fun n ↦ by
    split_ifs with h
    · subst h; rfl
    · exact zero_mul _

/-! ### Generating-Function Identities for `DE1`, `DE2`, and `DE3` -/

/-- For any complex `q` satisfying `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{DE1}(n) q^n`
of partitions into distinct even parts whose largest part is odd converges to
`∑_{n ≥ 0} (-q^2; q^2)_n q^{2n + 1} / (q; q^2)_{n + 1}`. -/
theorem hasSum_de1Count_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (de1Count n : ℂ) * q ^ n)
      (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1)) :=
  hasSum_count_of_maxFiber de1Parts de1Count de1MaxFiber (fun k ↦ 2 * k + 1)
    de1Count_def de1Count_eq_sum_de1MaxFiber card_de1MaxFiber (fun k ↦ by omega) hq

/-- `tsum` form of the hypergeometric $q$-series identity for `\mathrm{DE1}(n)` on the open complex
unit disk `‖q‖ < 1`. -/
theorem tsum_de1Count_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (de1Count n : ℂ) * q ^ n) =
      ∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1) :=
  (hasSum_de1Count_mul_pow hq).tsum_eq

/-- For any complex `q` satisfying `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{DE1}(n) q^n`
converges to the infinite $q$-Pochhammer quotient `((q^4; q^4)_∞ / (q; q)_∞ - 1) / (1 + q)`. -/
theorem hasSum_de1Count_mul_pow_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (de1Count n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - 1) / (1 + q)) :=
  (QSeries.hasSum_de1_qSeries hq).tsum_eq ▸ hasSum_de1Count_mul_pow hq

/-- For any complex `q` satisfying `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{DE2}(n) q^n`
of partitions into distinct even parts whose largest part is odd and appears at least twice
converges to `∑_{n ≥ 0} (-q^2; q^2)_n q^{4n + 2} / (q; q^2)_{n + 1}`. -/
theorem hasSum_de2Count_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (de2Count n : ℂ) * q ^ n)
      (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1)) :=
  hasSum_count_of_maxFiber de2Parts de2Count de2MaxFiber (fun k ↦ 4 * k + 2)
    de2Count_def de2Count_eq_sum_de2MaxFiber card_de2MaxFiber (fun k ↦ by omega) hq

/-- `tsum` form of the hypergeometric $q$-series identity for `\mathrm{DE2}(n)` on the open complex
unit disk `‖q‖ < 1`. -/
theorem tsum_de2Count_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (de2Count n : ℂ) * q ^ n) =
      ∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1) :=
  (hasSum_de2Count_mul_pow hq).tsum_eq

/-- For any complex `q` satisfying `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{DE2}(n) q^n`
converges to the infinite $q$-Pochhammer quotient
`((q^4; q^4)_∞ / (q^2; q)_∞ - 1) / (1 + q^3)`. -/
theorem hasSum_de2Count_mul_pow_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (de2Count n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q - 1) /
        (1 + q ^ 3)) :=
  (QSeries.hasSum_de2_qSeries hq).tsum_eq ▸ hasSum_de2Count_mul_pow hq

/-- For any complex `q` satisfying `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{DE3}(n) q^n`
of partitions into distinct even parts whose largest part is odd and appears with multiplicity one
converges to `∑_{n ≥ 0} (-q^2; q^2)_n q^{2n + 1} / (q; q^2)_n`. -/
theorem hasSum_de3Count_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (de3Count n : ℂ) * q ^ n)
      (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) n) := by
  have hsub : HasSum (fun n : ℕ ↦ (de3Count n : ℂ) * q ^ n)
      ((∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
          TauCeti.qPochhammer q (q ^ 2) (n + 1)) -
        (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
          TauCeti.qPochhammer q (q ^ 2) (n + 1))) :=
    ((hasSum_de1Count_mul_pow hq).sub (hasSum_de2Count_mul_pow hq)).congr_fun fun n ↦ by
      have hadd : (de1Count n : ℂ) = (de2Count n : ℂ) + (de3Count n : ℂ) := by
        exact_mod_cast de1Count_eq_add n
      rw [hadd]
      ring
  have htsum_eq :
      (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
          TauCeti.qPochhammer q (q ^ 2) (n + 1)) -
        (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
          TauCeti.qPochhammer q (q ^ 2) (n + 1)) =
      ∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) n := by
    rw [← (QSeries.hasSum_de1_qSeries hq).summable.tsum_sub
      (QSeries.hasSum_de2_qSeries hq).summable]
    refine tsum_congr fun n ↦ ?_
    have hne : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_ne_zero (2 * n))
    have hden : TauCeti.qPochhammer q (q ^ 2) (n + 1) =
        TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_mul, pow_add q (2 * n) 1, pow_one]
      ring
    have hpow : q ^ (4 * n + 2) = q ^ (2 * n + 1) * q ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hden, hpow, ← sub_div,
      show TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) -
          TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * (q ^ (2 * n + 1) * q ^ (2 * n + 1)) =
        (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 1)) by ring,
      mul_div_mul_right _ _ hne]
  exact htsum_eq ▸ hsub

/-- `tsum` form of the hypergeometric $q$-series identity for `\mathrm{DE3}(n)` on the open complex
unit disk `‖q‖ < 1`. -/
theorem tsum_de3Count_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (de3Count n : ℂ) * q ^ n) =
      ∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) n :=
  (hasSum_de3Count_mul_pow hq).tsum_eq

/-- For any complex `q` satisfying `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{DE3}(n) q^n`
converges to the infinite $q$-Pochhammer quotient
`(q^2 (q^4; q^4)_∞ / (q; q)_∞ - q^2 + q) / (1 + q^3)`. -/
theorem hasSum_de3Count_mul_pow_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (de3Count n : ℂ) * q ^ n)
      ((q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - q ^ 2 +
          q) / (1 + q ^ 3)) :=
  (QSeries.hasSum_de3_qSeries hq).tsum_eq ▸ hasSum_de3Count_mul_pow hq

/-! ### Enumerative Partition Corollaries -/

/-- For every positive integer `n`, `\mathrm{DE1}(n) + \mathrm{DE1}(n - 1)` equals the number of
$4$-regular partitions of `n` (partitions of `n` into parts not divisible by `4`). -/
theorem de1Count_add_sub_one_eq_card_fourRegular {n : ℕ} (hn : 0 < n) :
    de1Count n + de1Count (n - 1) = (restricted n (¬ 4 ∣ ·)).card := by
  have hcoeff := eq_of_hasSum_mul_pow
    (c := fun m ↦ (de1Count m : ℂ) + if 1 ≤ m then (de1Count (m - 1) : ℂ) else 0)
    (d := fun m ↦ ((restricted m (¬ 4 ∣ ·)).card : ℂ) - if m = 0 then 1 else 0)
    (F := fun q ↦ TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - 1)
    (fun {q} hq ↦ by
      have h1q : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq one_ne_zero
      have hmul := hasSum_one_add_pow_mul 1 (hasSum_de1Count_mul_pow_qPochhammerInf hq)
      rwa [pow_one, mul_div_cancel₀ _ h1q] at hmul)
    (fun {q} hq ↦ by
      have h1 := hasSum_single_pow 0 1 q
      rw [pow_zero, mul_one] at h1
      exact ((hasSum_card_fourRegular_mul_pow hq).sub h1).congr_fun fun m ↦ by ring)
    n
  have h1 : 1 ≤ n := hn
  simp only [h1, ↓reduceIte, hn.ne', sub_zero] at hcoeff
  exact_mod_cast hcoeff

private lemma extend_de2Count_sub_three (n : ℕ) :
    Function.extend (Nat.cast : ℕ → ℤ) de2Count 0 ((n : ℤ) - 3) =
      if 3 ≤ n then de2Count (n - 3) else 0 := by
  split_ifs with h3
  · have hcast : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := (Nat.cast_sub h3).symm
    rw [hcast, Nat.cast_injective.extend_apply]
  · rw [Function.extend_apply']
    · rfl
    · rintro ⟨k, hk⟩
      omega

/-- For every positive integer `n`, `\mathrm{DE2}(n) + \mathrm{DE2}(n - 3)` (with `\mathrm{DE2}`
extended by `0` to negative integers via `Function.extend (Nat.cast : ℕ → ℤ) de2Count 0`) equals
the number of $4$-regular partitions of `n` into parts strictly greater than `1`. -/
theorem de2Count_add_extend_sub_three_eq_card_fourRegularGtOne {n : ℕ} (hn : 0 < n) :
    de2Count n + Function.extend (Nat.cast : ℕ → ℤ) de2Count 0 ((n : ℤ) - 3) =
      (restricted n (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card := by
  have hcoeff := eq_of_hasSum_mul_pow
    (c := fun m ↦ (de2Count m : ℂ) + if 3 ≤ m then (de2Count (m - 3) : ℂ) else 0)
    (d := fun m ↦
      ((restricted m (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card : ℂ) - if m = 0 then 1 else 0)
    (F := fun q ↦ TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q - 1)
    (fun {q} hq ↦ by
      have hmul := hasSum_one_add_pow_mul 3 (hasSum_de2Count_mul_pow_qPochhammerInf hq)
      rwa [mul_div_cancel₀ _ (one_add_pow_ne_zero hq (by omega : 3 ≠ 0))] at hmul)
    (fun {q} hq ↦ by
      have h1 := hasSum_single_pow 0 1 q
      rw [pow_zero, mul_one] at h1
      exact ((hasSum_card_fourRegularGtOne_mul_pow hq).sub h1).congr_fun fun m ↦ by ring)
    n
  simp only [hn.ne', ↓reduceIte, sub_zero] at hcoeff
  rw [extend_de2Count_sub_three]
  have hcast :
      ((de2Count n + if 3 ≤ n then de2Count (n - 3) else 0 : ℕ) : ℂ) =
        (de2Count n : ℂ) + if 3 ≤ n then (de2Count (n - 3) : ℂ) else 0 := by
    split_ifs <;> simp
  exact Nat.cast_injective (R := ℂ) (hcast.trans hcoeff)

/-- For every integer `n ≥ 3`, `\mathrm{DE2}(n) + \mathrm{DE2}(n - 3)` equals the number of
$4$-regular partitions of `n` into parts strictly greater than `1`. -/
theorem de2Count_add_sub_three_eq_card_fourRegularGtOne {n : ℕ} (hn : 3 ≤ n) :
    de2Count n + de2Count (n - 3) =
      (restricted n (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card := by
  have h :=
    de2Count_add_extend_sub_three_eq_card_fourRegularGtOne (Nat.lt_of_lt_of_le (by omega) hn)
  rw [extend_de2Count_sub_three] at h
  simpa only [hn, ↓reduceIte] using h

/-- For every integer `n > 1`, `\mathrm{DE3}(n + 2) + \mathrm{DE3}(n - 1)` equals the number of
$4$-regular partitions of `n` (partitions of `n` into parts not divisible by `4`). -/
theorem de3Count_add_two_add_sub_one_eq_card_fourRegular {n : ℕ} (hn : 1 < n) :
    de3Count (n + 2) + de3Count (n - 1) = (restricted n (¬ 4 ∣ ·)).card := by
  have hcoeff := eq_of_hasSum_mul_pow
    (c := fun m ↦ (de3Count m : ℂ) + if 3 ≤ m then (de3Count (m - 3) : ℂ) else 0)
    (d := fun m ↦
      (if 2 ≤ m then ((restricted (m - 2) (¬ 4 ∣ ·)).card : ℂ) else 0) -
        (if m = 2 then 1 else 0) + (if m = 1 then 1 else 0))
    (F := fun q ↦
      q ^ 2 * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) - q ^ 2 + q)
    (fun {q} hq ↦ by
      have hmul := hasSum_one_add_pow_mul 3 (hasSum_de3Count_mul_pow_qPochhammerInf hq)
      rwa [mul_div_cancel₀ _ (one_add_pow_ne_zero hq (by omega : 3 ≠ 0)), mul_div_assoc] at hmul)
    (fun {q} hq ↦ by
      have hR := hasSum_shift_mul_pow 2 (hasSum_card_fourRegular_mul_pow hq)
      have hq2 := hasSum_single_pow 2 1 q
      have hq1 := hasSum_single_pow 1 1 q
      rw [one_mul] at hq2
      rw [pow_one, one_mul] at hq1
      exact ((hR.sub hq2).add hq1).congr_fun fun m ↦ by ring)
    (n + 2)
  have h3 : 3 ≤ n + 2 := Nat.add_le_add_right hn.le 2
  have hsub : n + 2 - 3 = n - 1 := by omega
  have hne2 : n + 2 ≠ 2 := (Nat.add_lt_add_right (Nat.zero_lt_of_lt hn) 2).ne'
  have hne1 : n + 2 ≠ 1 := by omega
  have hcard :
      ((restricted (n + 2 - 2) (¬ 4 ∣ ·)).card : ℂ) = ((restricted n (¬ 4 ∣ ·)).card : ℂ) :=
    congrArg (fun r ↦ ((restricted r (¬ 4 ∣ ·)).card : ℂ)) (Nat.add_sub_cancel n 2)
  simp only [h3, ↓reduceIte, hsub, Nat.le_add_left, hcard, hne2, hne1, sub_zero, add_zero]
    at hcoeff
  exact_mod_cast hcoeff

/-- For every integer `n > 1`, `\mathrm{DE3}(n + 2) + \mathrm{DE3}(n - 1)` equals
`\mathrm{DE1}(n) + \mathrm{DE1}(n - 1)`. -/
theorem de3Count_add_two_add_sub_one_eq_de1Count_add_sub_one {n : ℕ} (hn : 1 < n) :
    de3Count (n + 2) + de3Count (n - 1) = de1Count n + de1Count (n - 1) :=
  (de3Count_add_two_add_sub_one_eq_card_fourRegular hn).trans
    (de1Count_add_sub_one_eq_card_fourRegular (Nat.zero_lt_of_lt hn)).symm

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

/-- Concrete non-vacuity witness at `q = 1 / 2` in the punctured open unit disk and at `n = 8`,
`n = 10`, simultaneously witnessing convergence of the infinite-product generating series for
`\mathrm{DE1}`, `\mathrm{DE2}`, and `\mathrm{DE3}` together with positive enumerative partition
counts (`9 + 7 = 16`, `5 + 2 = 7`, and `11 + 5 = 16`). -/
theorem nonvacuity_de_identities_half :
    (0 < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1) ∧
      HasSum (fun n : ℕ ↦ (de1Count n : ℂ) * (1 / 2 : ℂ) ^ n)
        ((TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 4) ((1 / 2 : ℂ) ^ 4) /
            TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) - 1) /
          (1 + (1 / 2 : ℂ))) ∧
      HasSum (fun n : ℕ ↦ (de2Count n : ℂ) * (1 / 2 : ℂ) ^ n)
        ((TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 4) ((1 / 2 : ℂ) ^ 4) /
            TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 2) (1 / 2 : ℂ) - 1) /
          (1 + (1 / 2 : ℂ) ^ 3)) ∧
      HasSum (fun n : ℕ ↦ (de3Count n : ℂ) * (1 / 2 : ℂ) ^ n)
        (((1 / 2 : ℂ) ^ 2 *
              TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 4) ((1 / 2 : ℂ) ^ 4) /
            TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) - (1 / 2 : ℂ) ^ 2 +
          (1 / 2 : ℂ)) / (1 + (1 / 2 : ℂ) ^ 3)) ∧
      de1Count 8 + de1Count 7 = (restricted 8 (¬ 4 ∣ ·)).card ∧
      de1Count 8 + de1Count 7 = 16 ∧
      de2Count 10 + de2Count 7 = (restricted 10 (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card ∧
      de2Count 10 + de2Count 7 = 7 ∧
      de3Count 10 + de3Count 7 = (restricted 8 (¬ 4 ∣ ·)).card ∧
      de3Count 10 + de3Count 7 = 16 := by
  have hq : 0 < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨hq,
    hasSum_de1Count_mul_pow_qPochhammerInf hq.2,
    hasSum_de2Count_mul_pow_qPochhammerInf hq.2,
    hasSum_de3Count_mul_pow_qPochhammerInf hq.2,
    by
      rw [show (7 : ℕ) = 8 - 1 from rfl]
      exact de1Count_add_sub_one_eq_card_fourRegular (n := 8) (by omega),
    by rw [de1Count_eight, de1Count_seven],
    by
      rw [show (7 : ℕ) = 10 - 3 from rfl]
      exact de2Count_add_sub_three_eq_card_fourRegularGtOne (n := 10) (by omega),
    by rw [de2Count_ten, de2Count_seven],
    by
      rw [show (10 : ℕ) = 8 + 2 from rfl, show (7 : ℕ) = 8 - 1 from rfl]
      exact de3Count_add_two_add_sub_one_eq_card_fourRegular (n := 8) (by omega),
    by rw [de3Count_ten, de3Count_seven]⟩

end Nat.Partition

end Papers.arxiv_2410_02738
