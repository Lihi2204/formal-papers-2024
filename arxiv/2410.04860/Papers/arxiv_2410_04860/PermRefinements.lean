module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.CycleLemmaDyck
public import PaperLib.Combinatorics.Enumerative.Narayana

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Narayana and Kreweras Refinements of Two-Row Rectangular Tableaux

This module formalizes the Narayana and Kreweras enumerative refinements of $\alpha$ from Section 2
of `arXiv:2410.04860v1`, proved under standard Lean
axioms (while near-rectangular and skew two-row shapes `\label{cor:More shapes}` live in
`NearRectSkewTableaux.lean`).

## Main declarations

- `Papers.arxiv_2410_04860.card_dyckWord_semilength_peakFinset_eq_narayana`,
  `Papers.arxiv_2410_04860.card_dyckWord_peakUpRuns_multiset_mul_factorial`.
- `Papers.arxiv_2410_04860.card_twoRowRectFixedTotal_topRow_card_eq_narayana`,
  `Papers.arxiv_2410_04860.card_twoRowRectFixedTotal_topRow_card_mul_eq`,
  `Papers.arxiv_2410_04860.krewerasNumber`,
  `Papers.arxiv_2410_04860.card_twoRowRectFixedTotal_topRowGapMultiset_mul_factorial`,
  `Papers.arxiv_2410_04860.card_twoRowRectFixedTotal_topRowGapMultiset_eq_krewerasNumber`.
- Source discrepancy counterexamples:
  `Papers.arxiv_2410_04860.erratum_line_280_kreweras_counterexample`,
  `Papers.arxiv_2410_04860.erratum_line_288_cor321_bij2_counterexample`,
  `Papers.arxiv_2410_04860.erratum_line_293_cor321_bij2_counterexample`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`,
Section 2, lines 273–296).

## Formalization Notes

Three quantitative errata in Section 2 lines 280, 288, and 293 of `arXiv:2410.04860v1` are
documented via genuine counterexamples and repaired theorems in this module.
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Order PaperLib TauCeti DyckStep
open scoped Nat

/-! ### Narayana and Kreweras refinements -/

/-- Narayana refinement for Dyck words: for all $N, m : \mathbb{N}$, the number of Dyck words
of semilength $N$ with $m$ peaks equals `Nat.narayanaNumber N m`. -/
theorem card_dyckWord_semilength_peakFinset_eq_narayana (N m : ℕ) :
    (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
        p.1.peakFinset.card = m).card =
      Nat.narayanaNumber N m := by
  have hpk0 : (0 : DyckWord).peakFinset = ∅ := by
    ext k; simp [DyckWord.mem_peakFinset, DyckWord.isPeak_def, DyckWord.toList_eq_nil.mpr rfl]
  cases N with
  | zero =>
    have h0 : ∀ p : {p : DyckWord // p.semilength = 0}, p.1 = 0 := fun p ↦ by
      have hlen := p.1.two_mul_semilength_eq_length
      rw [p.2] at hlen
      exact DyckWord.ext (List.length_eq_zero_iff.mp (by omega))
    cases m with
    | zero =>
      have hfilt : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = 0} ↦
          p.1.peakFinset.card = 0) = Finset.univ := by
        ext p; simp [h0 p, hpk0]
      rw [hfilt, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan, catalan_zero,
        Nat.narayanaNumber_zero_zero]
    | succ m =>
      have hfilt : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = 0} ↦
          p.1.peakFinset.card = m + 1) = ∅ := by
        ext p; simp [h0 p, hpk0]
      rw [hfilt, Finset.card_empty, Nat.narayanaNumber_eq_zero_of_lt (by omega)]
  | succ N' =>
    set N := N' + 1; have hN : 1 ≤ N := by omega
    by_cases hm0 : m = 0
    · subst hm0
      have hfilt : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
          p.1.peakFinset.card = 0) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hcard
        have hlen : (peakUpRuns p.1).length = 0 := by rw [length_peakUpRuns, hcard]
        have hsum : (peakUpRuns p.1).sum = 0 := by
          rw [List.length_eq_zero_iff.mp hlen, List.sum_nil]
        rw [sum_peakUpRuns, p.2] at hsum; omega
      rw [hfilt, Finset.card_empty, Nat.narayanaNumber_eq_zero_of_zero (by omega)]
    · by_cases hmN : N < m
      · have hfilt : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
            p.1.peakFinset.card = m) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro hcard
          have hle : (peakUpRuns p.1).length ≤ (peakUpRuns p.1).sum := by
            have := card_le_sum_of_one_le (μ := Multiset.ofList (peakUpRuns p.1))
              fun c hc ↦ one_le_of_mem_peakUpRuns (Multiset.mem_coe.mp hc)
            simpa using this
          rw [length_peakUpRuns, hcard, sum_peakUpRuns, p.2] at hle; omega
        rw [hfilt, Finset.card_empty, Nat.narayanaNumber_eq_zero_of_lt hmN]
      · have hm : 1 ≤ m := by omega
        let Q (cs : List ℕ) : Prop := cs.length = m ∧ (∀ c ∈ cs, 1 ≤ c) ∧ cs.sum = N
        have : DecidablePred Q := fun cs ↦ inferInstance
        have : Fintype {bs : List Bool // bs.length = N - 1 ∧ bs.count true = m - 1} :=
          Fintype.ofInjective _ (boolListInj (N - 1) (m - 1))
        have instQ : Fintype {cs : List ℕ // Q cs} :=
          Fintype.ofEquiv _ (compEquivBoolList N m hN hm).symm
        have hfilt : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
            p.1.peakFinset.card = m) =
            Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
              Q (peakUpRuns p.1) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q]
          exact ⟨fun h ↦ ⟨by rw [length_peakUpRuns, h], fun _ hc ↦ one_le_of_mem_peakUpRuns hc,
            by rw [sum_peakUpRuns, p.2]⟩, fun h ↦ by rw [← length_peakUpRuns, h.1]⟩
        have hcyc := card_dyckWord_filter_mul_add_one N m hN Q (fun _ h ↦ h.1)
          (fun _ h ↦ h.2.1) (fun _ h ↦ h.2.2) (fun hperm h ↦ ⟨hperm.length_eq.symm.trans h.1,
            fun c hc ↦ h.2.1 c (hperm.mem_iff.mpr hc), hperm.sum_eq.symm.trans h.2.2⟩) instQ
        rw [Fintype.card_congr (compEquivBoolList N m hN hm), card_boolList_count] at hcyc
        have h1 : m * (N + 1).choose m = (N + 1) * N.choose (m - 1) := by
          simpa [show m - 1 + 1 = m by omega, mul_comm] using
            (Nat.add_one_mul_choose_eq N (m - 1)).symm
        have h2 : N * (N - 1).choose (m - 1) = m * N.choose m := by
          simpa [show N - 1 + 1 = N by omega, show m - 1 + 1 = m by omega, mul_comm] using
            Nat.add_one_mul_choose_eq (N - 1) (m - 1)
        have h3 : N * Nat.narayanaNumber N m = N.choose m * N.choose (m - 1) :=
          Nat.mul_narayanaNumber hm
        have hmul : (m * N) * ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
            Q (peakUpRuns p.1)).card * (N + 1)) =
            (m * N) * ((N + 1) * Nat.narayanaNumber N m) := by
          calc (m * N) * ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
                Q (peakUpRuns p.1)).card * (N + 1))
              = (m * (N + 1).choose m) * (N * (N - 1).choose (m - 1)) := by rw [hcyc]; ring
            _ = ((N + 1) * N.choose (m - 1)) * (m * N.choose m) := by rw [h1, h2]
            _ = m * (N + 1) * (N.choose m * N.choose (m - 1)) := by ring
            _ = m * (N + 1) * (N * Nat.narayanaNumber N m) := by rw [h3]
            _ = (m * N) * ((N + 1) * Nat.narayanaNumber N m) := by ring
        have hdiv := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) hN) hmul
        rw [hfilt]
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos N) (hdiv.trans (mul_comm _ _))

/-- Kreweras refinement for Dyck words (cleared-denominator form): for `1 ≤ N` and any positive
multiset `μ` with `μ.sum = N`, the number of Dyck words of semilength `N` whose `peakUpRuns`
multiset equals `μ`, multiplied by `∏ j ∈ μ.toFinset, (μ.count j)!`, equals
`N.descFactorial (μ.card - 1)`. -/
theorem card_dyckWord_peakUpRuns_multiset_mul_factorial {N : ℕ} (hN : 1 ≤ N)
    (μ : Multiset ℕ) (hpos : ∀ c ∈ μ, 1 ≤ c) (hsum : μ.sum = N) :
    (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
        Multiset.ofList (peakUpRuns p.1) = μ).card *
        (∏ j ∈ μ.toFinset, (μ.count j)!) =
      N.descFactorial (μ.card - 1) := by
  have hm : 1 ≤ μ.card := by
    by_contra h0; have hc0 : μ.card = 0 := by omega
    rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at hsum; omega
  have instQ : Fintype {cs : List ℕ // Multiset.ofList cs = μ} :=
    Fintype.ofInjective _ (listOfMultisetInj μ)
  have hcyc := card_dyckWord_filter_mul_add_one N μ.card hN
    (fun cs ↦ Multiset.ofList cs = μ)
    (fun cs h ↦ by rw [← Multiset.coe_card, h])
    (fun cs h c hc ↦ hpos c (h ▸ Multiset.mem_coe.mpr hc))
    (fun cs h ↦ by rw [← Multiset.sum_coe, h, hsum])
    (fun hperm h ↦ (Multiset.coe_eq_coe.mpr hperm.symm).trans h) instQ
  rw [card_list_ofList_eq_countPerms] at hcyc
  set F := (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
    Multiset.ofList (peakUpRuns p.1) = μ).card
  set P := ∏ j ∈ μ.toFinset, (μ.count j)!
  have hmul : (N + 1) * (F * P) = (N + 1) * N.descFactorial (μ.card - 1) := by
    calc (N + 1) * (F * P)
        = (F * (N + 1)) * P := by ring
      _ = ((N + 1).choose μ.card * μ.countPerms) * P := by rw [hcyc]
      _ = (N + 1).choose μ.card * (P * μ.countPerms) := by ring
      _ = (N + 1).choose μ.card * (μ.card)! := by rw [prod_factorial_mul_countPerms]
      _ = (N + 1).descFactorial μ.card := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      _ = (N + 1).descFactorial ((μ.card - 1) + 1) := by congr 1; omega
      _ = (N + 1) * N.descFactorial (μ.card - 1) := Nat.succ_descFactorial_succ N (μ.card - 1)
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) hmul

/-- Narayana refinement (`\label{cor:321_bij2}`, Eq. (290)): for $n \ge 2$ and any $m : \mathbb{N}$,
the number of `T : TwoRowRectFixedTotal n` with $m$ entries in the top row equals
`Nat.narayanaNumber (n - 1) m`. -/
theorem card_twoRowRectFixedTotal_topRow_card_eq_narayana {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal n ↦
        (topRowEntryFinset hn T).card = m).card =
      Nat.narayanaNumber (n - 1) m := by
  let e : TwoRowRectFixedTotal n ≃ {p : DyckWord // p.semilength = n - 1} :=
    (alphaEquiv n hn).trans (avoids321DyckWordEquiv (n - 1))
  rw [← card_dyckWord_semilength_peakFinset_eq_narayana (n - 1) m,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun T ↦ by
    simp only [e, Equiv.trans_apply]
    rw [card_peakFinset_avoids321DyckWordEquiv_alphaEquiv hn T])

/-- Binomial-product form of Eq. (290): for $n \ge 2$ and $1 \le m$,
`#{T : TwoRowRectFixedTotal n | #(topRowEntryFinset hn T) = m} * m = C(n-1, m-1) * C(n-2, m-1)`.
-/
theorem card_twoRowRectFixedTotal_topRow_card_mul_eq {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal n ↦
        (topRowEntryFinset hn T).card = m).card * m =
      (n - 1).choose (m - 1) * (n - 2).choose (m - 1) := by
  rw [card_twoRowRectFixedTotal_topRow_card_eq_narayana hn m, mul_comm]
  have h := Nat.mul_narayanaNumber_succ (n - 2) (m - 1)
  rw [show n - 2 + 1 = n - 1 by omega, show m - 1 + 1 = m by omega] at h
  rw [h, mul_comm]

/-- Kreweras number `Krew(N, m, μ) = N^{\underline{m - 1}} / ∏_j μ_j!`. -/
def krewerasNumber (N m : ℕ) (μ : Multiset ℕ) : ℕ :=
  N.descFactorial (m - 1) / ∏ j ∈ μ.toFinset, (μ.count j)!

theorem krewerasNumber_def (N m : ℕ) (μ : Multiset ℕ) :
    krewerasNumber N m μ = N.descFactorial (m - 1) / ∏ j ∈ μ.toFinset, (μ.count j)! := (rfl)

/-- Kreweras refinement of `TwoRowRectFixedTotal n` (cleared-denominator form): for $n \ge 2$ and
any positive multiset $\mu$ summing to $n - 1$, the number of tableaux with top-row gap multiset
$\mu$ times $\prod_j \mu_j!$ equals `(n - 1).descFactorial (μ.card - 1)`. -/
theorem card_twoRowRectFixedTotal_topRowGapMultiset_mul_factorial {n : ℕ} (hn : 2 ≤ n)
    (μ : Multiset ℕ) (hpos : ∀ c ∈ μ, 1 ≤ c) (hsum : μ.sum = n - 1) :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal n ↦ topRowGapMultiset hn T = μ).card *
        (∏ j ∈ μ.toFinset, (μ.count j)!) =
      (n - 1).descFactorial (μ.card - 1) := by
  let e : TwoRowRectFixedTotal n ≃ {p : DyckWord // p.semilength = n - 1} :=
    (alphaEquiv n hn).trans (avoids321DyckWordEquiv (n - 1))
  have hcard :
      (Finset.univ.filter fun T : TwoRowRectFixedTotal n ↦ topRowGapMultiset hn T = μ).card =
        (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n - 1} ↦
          Multiset.ofList (peakUpRuns p.1) = μ).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun T ↦ by
      simp only [e, Equiv.trans_apply, multiset_peakUpRuns_avoids321DyckWordEquiv_alphaEquiv])
  rw [hcard]
  exact card_dyckWord_peakUpRuns_multiset_mul_factorial (by omega) μ hpos hsum

/-- Factorial-quotient form of the Kreweras refinement (`(n - 1)! / (n - μ.card)!`). -/
theorem card_twoRowRectFixedTotal_topRowGapMultiset_mul_factorial_eq_div_factorial
    {n : ℕ} (hn : 2 ≤ n) (μ : Multiset ℕ) (hpos : ∀ c ∈ μ, 1 ≤ c) (hsum : μ.sum = n - 1) :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal n ↦ topRowGapMultiset hn T = μ).card *
        (∏ j ∈ μ.toFinset, (μ.count j)!) =
      (n - 1)! / (n - μ.card)! := by
  have hm : 1 ≤ μ.card := by
    by_contra h0; have hc0 : μ.card = 0 := by omega
    rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at hsum; omega
  have hle : μ.card - 1 ≤ n - 1 := by have := card_le_sum_of_one_le hpos; omega
  rw [card_twoRowRectFixedTotal_topRowGapMultiset_mul_factorial hn μ hpos hsum,
    Nat.descFactorial_eq_div hle, show n - 1 - (μ.card - 1) = n - μ.card by omega]

/-- Repaired Kreweras formula (`\label{cor:321_bij2}`, Eq. (293) repaired): for $n \ge 2$ and any
positive multiset $\mu$ summing to $n - 1$, the number of `T : TwoRowRectFixedTotal n` with
`topRowGapMultiset hn T = μ` equals `krewerasNumber (n - 1) μ.card μ`. -/
theorem card_twoRowRectFixedTotal_topRowGapMultiset_eq_krewerasNumber {n : ℕ} (hn : 2 ≤ n)
    (μ : Multiset ℕ) (hpos : ∀ c ∈ μ, 1 ≤ c) (hsum : μ.sum = n - 1) :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal n ↦ topRowGapMultiset hn T = μ).card =
      krewerasNumber (n - 1) μ.card μ := by
  rw [krewerasNumber_def]
  exact Nat.eq_div_of_mul_eq_left (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'
    (card_twoRowRectFixedTotal_topRowGapMultiset_mul_factorial hn μ hpos hsum)

/-- Counterexample to the Kreweras formula in Section 2 line 280 (`arXiv:2410.04860v1`):
at $N = 3, m = 2, \mu = \{1, 2\}$, there are $3$ Dyck paths of semilength $3$ with peak-up-run
type $\{1, 2\}$, whereas `N^{\underline{m}} / \prod_j \mu_j!` yields $3 \cdot 2 / 1 = 6$. -/
theorem erratum_line_280_kreweras_counterexample :
    (Finset.univ.filter fun p : {p : DyckWord // p.semilength = 3} ↦
        Multiset.ofList (peakUpRuns p.1) = ({1, 2} : Multiset ℕ)).card = 3 ∧
      3 ≠ (3 : ℕ).descFactorial 2 /
        ∏ j ∈ ({1, 2} : Multiset ℕ).toFinset, (({1, 2} : Multiset ℕ).count j)! := by
  have h := card_dyckWord_peakUpRuns_multiset_mul_factorial (N := 3) (by decide)
    ({1, 2} : Multiset ℕ) (by decide) (by decide)
  have hprod :
      (∏ j ∈ ({1, 2} : Multiset ℕ).toFinset, (({1, 2} : Multiset ℕ).count j)!) = 1 := by decide
  have hdesc : (3 : ℕ).descFactorial (({1, 2} : Multiset ℕ).card - 1) = 3 := by decide
  rw [hprod, hdesc, mul_one] at h
  refine ⟨h, by rw [hprod]; decide⟩

/-- Counterexample to the $k \ge 1$ restriction in `\label{cor:321_bij2}` (line 288 of
`arXiv:2410.04860v1`): at $n = 4, m = 2$, requiring $1 \le T.\mathrm{extraCount}$ leaves only $1$
tableau, whereas `Nat.narayanaNumber 3 2 = 3` (which equals the unrestricted $k \ge 0$ count). -/
theorem erratum_line_288_cor321_bij2_counterexample :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal 4 ↦
        1 ≤ T.extraCount ∧ (topRowEntryFinset (by decide) T).card = 2).card = 1 ∧
      1 ≠ Nat.narayanaNumber (4 - 1) 2 := by
  have he :
      (Finset.univ.filter fun T : TwoRowRectFixedTotal 4 ↦
          1 ≤ T.extraCount ∧ (topRowEntryFinset (by decide) T).card = 2).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin 3) ↦
          Is321Avoiding π ∧ (innerValleys π).card = 0 ∧
            (rightToLeftMinValues π).card = 2).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    let e1 : {T : TwoRowRectFixedTotal 4 //
        1 ≤ T.extraCount ∧ (topRowEntryFinset (by decide) T).card = 2} ≃
        {π : {π : Equiv.Perm (Fin 3) // Is321Avoiding π} //
          (innerValleys π.1).card = 0 ∧ (rightToLeftMinValues π.1).card = 2} :=
      (alphaEquiv 4 (by decide)).subtypeEquiv fun T ↦ by
        have hk : 1 ≤ T.extraCount ↔ T.numCols - 1 = 0 := by
          have := T.one_le_numCols; have := T.two_mul_numCols_add_extraCount; omega
        rw [hk, card_innerValleys_alphaEquiv, topRowEntries_eq_rightToLeftMinValues_alphaEquiv]
    let e2 : {π : {π : Equiv.Perm (Fin 3) // Is321Avoiding π} //
          (innerValleys π.1).card = 0 ∧ (rightToLeftMinValues π.1).card = 2} ≃
        {π : Equiv.Perm (Fin 3) //
          Is321Avoiding π ∧ (innerValleys π).card = 0 ∧ (rightToLeftMinValues π).card = 2} :=
      { toFun := fun π ↦ ⟨π.1.1, π.1.2, π.2⟩, invFun := fun π ↦ ⟨⟨π.1, π.2.1⟩, π.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr (e1.trans e2)
  let π₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) ↦
      Is321Avoiding π ∧ (innerValleys π).card = 0 ∧ (rightToLeftMinValues π).card = 2) =
      {π₀} := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hiv, hcard⟩
      have hpos : (rightToLeftMinPositions π).card = 2 := by
        simpa [card_rightToLeftMinValues] using hcard
      have h2 : (2 : Fin 3) ∈ rightToLeftMinPositions π :=
        (mem_rightToLeftMinPositions π 2).mpr (isRightToLeftMin_last (by omega) π)
      have hn1 : (1 : Fin 3) ∉ rightToLeftMinPositions π := by
        intro h1
        have h1' := (isRightToLeftMin_def π 1).mp ((mem_rightToLeftMinPositions π 1).mp h1)
        have h12 : π 1 < π 2 := h1' 2 (by decide)
        by_cases h0 : (0 : Fin 3) ∈ rightToLeftMinPositions π
        · have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ rightToLeftMinPositions π := by
            intro x hx
            fin_cases x <;> [exact h0; exact h1; exact h2]
          have := Finset.card_le_card hsub; simp at this; omega
        · have hnv : ¬ IsInnerValley π 1 := fun hv ↦ by
            have := Finset.card_pos.mpr ⟨1, (mem_innerValleys π 1).mpr hv⟩; omega
          have h01 : π 0 ≤ π 1 :=
            not_lt.mp fun hgt ↦ hnv ((isInnerValley_def π 1).mpr ⟨by decide, by decide, hgt, h12⟩)
          have h01' : π 0 < π 1 := lt_of_le_of_ne h01 fun heq ↦ by
            have := congrArg Fin.val (π.injective heq); omega
          exact h0 ((mem_rightToLeftMinPositions π 0).mpr ((isRightToLeftMin_def π 0).mpr
            fun j hj ↦ by
              fin_cases j
              · exact absurd hj (by decide)
              · exact h01'
              · exact h01'.trans h12))
      have h0 : (0 : Fin 3) ∈ rightToLeftMinPositions π := by
        by_contra hn0
        have hsub : rightToLeftMinPositions π ⊆ {2} := fun x hx ↦ by
          fin_cases x
          · exact absurd hx hn0
          · exact absurd hx hn1
          · simp
        have := Finset.card_le_card hsub; simp at this; omega
      rw [mem_rightToLeftMinPositions, isRightToLeftMin_def] at h0 hn1
      push Not at hn1; obtain ⟨j, hj, hle⟩ := hn1
      have hj2 : j = 2 := by
        fin_cases j <;> [exact absurd hj (by decide); exact absurd hj (by decide); rfl]
      subst hj2
      have h21 : π 2 < π 1 := lt_of_le_of_ne hle fun heq ↦ by
        have := congrArg Fin.val (π.injective heq); omega
      have h02 : π 0 < π 2 := h0 2 (by decide)
      have h02v := Fin.lt_def.mp h02
      have h21v := Fin.lt_def.mp h21
      have hv0 : (π 0).val = 0 := by
        have := (π 0).isLt; have := (π 1).isLt; have := (π 2).isLt; omega
      have hv2 : (π 2).val = 1 := by
        have := (π 0).isLt; have := (π 1).isLt; have := (π 2).isLt; omega
      have hv1 : (π 1).val = 2 := by
        have := (π 0).isLt; have := (π 1).isLt; have := (π 2).isLt; omega
      ext i; fin_cases i
      · exact hv0.trans (by decide : (0 : ℕ) = (π₀ 0).val)
      · exact hv1.trans (by decide : (2 : ℕ) = (π₀ 1).val)
      · exact hv2.trans (by decide : (1 : ℕ) = (π₀ 2).val)
    · rintro rfl
      have hpos : rightToLeftMinPositions π₀ = {0, 2} := by
        ext i; rw [mem_rightToLeftMinPositions, isRightToLeftMin_def]; fin_cases i <;> decide
      have hiv : innerValleys π₀ = ∅ := by
        ext i; rw [mem_innerValleys, isInnerValley_def]; fin_cases i <;> decide
      refine ⟨by rw [is321Avoiding_def]; decide, by rw [hiv, Finset.card_empty], ?_⟩
      rw [card_rightToLeftMinValues, hpos]; decide
  rw [he, hfilt, Finset.card_singleton]; exact ⟨rfl, by decide⟩

/-- Counterexample to Eq. (293) of `\label{cor:321_bij2}` (`arXiv:2410.04860v1`, lines 293–295):
at $n = 5, m = 2$, the top-row entry sets `{0, 1}` and `{0, 3}` (0-indexed) both induce gap
multiset `{1, 3}`, yet occur $3$ times and $1$ time respectively in `TwoRowRectFixedTotal 5`, while
the repaired multiset count is `krewerasNumber 4 2 {1, 3} = 4` (paper formula yields $20$). -/
theorem erratum_line_293_cor321_bij2_counterexample :
    (Finset.univ.filter fun T : TwoRowRectFixedTotal 5 ↦
        topRowEntryFinset (by decide) T = ({0, 1} : Finset (Fin 4))).card = 3 ∧
      (Finset.univ.filter fun T : TwoRowRectFixedTotal 5 ↦
        topRowEntryFinset (by decide) T = ({0, 3} : Finset (Fin 4))).card = 1 ∧
      (Finset.univ.filter fun T : TwoRowRectFixedTotal 5 ↦
        topRowGapMultiset (by decide) T = ({1, 3} : Multiset ℕ)).card = 4 ∧
      krewerasNumber 4 2 ({1, 3} : Multiset ℕ) = 4 ∧
      (5 : ℕ).descFactorial 2 /
        ∏ j ∈ ({1, 3} : Multiset ℕ).toFinset, (({1, 3} : Multiset ℕ).count j)! = 20 := by
  have hcount : ∀ S : Finset (Fin 4),
      (Finset.univ.filter fun T : TwoRowRectFixedTotal 5 ↦
          topRowEntryFinset (by decide) T = S).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦
          Is321Avoiding π ∧ rightToLeftMinValues π = S).card := fun S ↦ by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    let e1 : {T : TwoRowRectFixedTotal 5 // topRowEntryFinset (by decide) T = S} ≃
        {π : {π : Equiv.Perm (Fin 4) // Is321Avoiding π} // rightToLeftMinValues π.1 = S} :=
      (alphaEquiv 5 (by decide)).subtypeEquiv fun T ↦ by
        rw [topRowEntries_eq_rightToLeftMinValues_alphaEquiv]
    let e2 : {π : {π : Equiv.Perm (Fin 4) // Is321Avoiding π} //
          rightToLeftMinValues π.1 = S} ≃
        {π : Equiv.Perm (Fin 4) // Is321Avoiding π ∧ rightToLeftMinValues π = S} :=
      { toFun := fun π ↦ ⟨π.1.1, π.1.2, π.2⟩, invFun := fun π ↦ ⟨⟨π.1, π.2.1⟩, π.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr (e1.trans e2)
  let p1 : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
  let p2 : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
  let p3 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  let q  : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
  have hp_mem : ∀ π : Equiv.Perm (Fin 4),
      (Is321Avoiding π ∧ rightToLeftMinValues π = {0, 1}) ↔
        π = p1 ∨ π = p2 ∨ π = p3 := by
    intro π; constructor
    · rintro ⟨h321, hr⟩
      have h3 : π 3 ∈ ({0, 1} : Finset (Fin 4)) := by
        rw [← hr]
        exact (apply_mem_rightToLeftMinValues π 3).mpr (isRightToLeftMin_last (by omega) π)
      have hπ3 : π 3 = 1 := by
        rcases Finset.mem_insert.mp h3 with h30 | h31
        · have h1m : IsRightToLeftMin π (π⁻¹ 1) := by
            rw [← mem_rightToLeftMinValues, hr]; simp
          rw [isRightToLeftMin_def] at h1m
          have hne3 : π⁻¹ (1 : Fin 4) ≠ 3 := fun heq ↦ by
            have := congrArg π heq; simp [h30] at this
          have hlt3 : (π⁻¹ (1 : Fin 4)) < 3 := lt_of_le_of_ne (Fin.le_last _) hne3
          have hlt := h1m 3 hlt3
          have h1self : π (π⁻¹ (1 : Fin 4)) = 1 := by simp
          rw [h1self, h30] at hlt
          exact absurd hlt (by decide)
        · exact Finset.mem_singleton.mp h31
      have hmono := (is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions π).mp h321
      have hnot : ∀ j : Fin 4, j ≠ π⁻¹ 0 → j ≠ 3 →
          j ∈ (↑(rightToLeftMinPositions π)ᶜ : Set (Fin 4)) := fun j hj0 hj3 ↦ by
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, mem_rightToLeftMinPositions]
        intro hrm
        have hmem : π j ∈ ({0, 1} : Finset (Fin 4)) := by
          rw [← hr]; exact (apply_mem_rightToLeftMinValues π j).mpr hrm
        rcases Finset.mem_insert.mp hmem with hm0 | hm1
        · exact hj0 (π.injective (by simpa using hm0))
        · exact hj3 (π.injective (by rw [Finset.mem_singleton.mp hm1, hπ3]))
      have hval23 : ∀ j : Fin 4, j ≠ π⁻¹ 0 → j ≠ 3 → (π j).val = 2 ∨ (π j).val = 3 := by
        intro j hj0 hj3
        have hn0 : π j ≠ 0 := fun heq ↦ hj0 (π.injective (by simpa using heq))
        have hn1 : π j ≠ 1 := fun heq ↦ hj3 (π.injective (heq.trans hπ3.symm))
        have hne0 : (π j).val ≠ 0 := fun hv ↦ hn0 (Fin.ext hv)
        have hne1 : (π j).val ≠ 1 := fun hv ↦ hn1 (Fin.ext hv)
        have hjlt := (π j).isLt
        omega
      obtain ⟨i0, hi0_eq⟩ : ∃ i0 : Fin 4, π⁻¹ (0 : Fin 4) = i0 := ⟨_, rfl⟩
      have hi0 : π i0 = 0 := by rw [← hi0_eq]; simp
      rw [hi0_eq] at hnot hval23
      fin_cases i0
      · have hπ0 : π 0 = 0 := hi0
        have h12 : π 1 < π 2 :=
          hmono (hnot 1 (by decide) (by decide)) (hnot 2 (by decide) (by decide)) (by decide)
        have h1v := hval23 1 (by decide) (by decide)
        have h2v := hval23 2 (by decide) (by decide)
        have hv1 : (π 1).val = 2 := by have := Fin.lt_def.mp h12; omega
        have hv2 : (π 2).val = 3 := by have := Fin.lt_def.mp h12; omega
        left; ext k; fin_cases k <;> simp [p1, hπ0, hπ3, hv1, hv2]
      · have hπ1 : π 1 = 0 := hi0
        have h02 : π 0 < π 2 :=
          hmono (hnot 0 (by decide) (by decide)) (hnot 2 (by decide) (by decide)) (by decide)
        have h0v := hval23 0 (by decide) (by decide)
        have h2v := hval23 2 (by decide) (by decide)
        have hv0 : (π 0).val = 2 := by have := Fin.lt_def.mp h02; omega
        have hv2 : (π 2).val = 3 := by have := Fin.lt_def.mp h02; omega
        right; left; ext k; fin_cases k <;> simp [p2, hπ1, hπ3, hv0, hv2]
      · have hπ2 : π 2 = 0 := hi0
        have h01 : π 0 < π 1 :=
          hmono (hnot 0 (by decide) (by decide)) (hnot 1 (by decide) (by decide)) (by decide)
        have h0v := hval23 0 (by decide) (by decide)
        have h1v := hval23 1 (by decide) (by decide)
        have hv0 : (π 0).val = 2 := by have := Fin.lt_def.mp h01; omega
        have hv1 : (π 1).val = 3 := by have := Fin.lt_def.mp h01; omega
        right; right; ext k; fin_cases k <;> simp [p3, hπ2, hπ3, hv0, hv1]
      · have hπ3' : π 3 = 0 := hi0
        rw [hπ3'] at hπ3; cases hπ3
    · rintro (rfl | rfl | rfl) <;>
        exact ⟨by rw [is321Avoiding_def]; decide, by
          ext x; rw [mem_rightToLeftMinValues, isRightToLeftMin_def]; fin_cases x <;> decide⟩
  have hq_mem : ∀ π : Equiv.Perm (Fin 4),
      (Is321Avoiding π ∧ rightToLeftMinValues π = {0, 3}) ↔ π = q := by
    intro π; constructor
    · rintro ⟨h321, hr⟩
      have h3 : π 3 ∈ ({0, 3} : Finset (Fin 4)) := by
        rw [← hr]
        exact (apply_mem_rightToLeftMinValues π 3).mpr (isRightToLeftMin_last (by omega) π)
      have hπ3 : π 3 = 3 := by
        rcases Finset.mem_insert.mp h3 with h30 | h33
        · have h3m : IsRightToLeftMin π (π⁻¹ 3) := by
            rw [← mem_rightToLeftMinValues, hr]; simp
          rw [isRightToLeftMin_def] at h3m
          have hne3 : π⁻¹ (3 : Fin 4) ≠ 3 := fun heq ↦ by
            have := congrArg π heq; simp [h30] at this
          have hlt := h3m 3 (lt_of_le_of_ne (Fin.le_last _) hne3)
          have h3self : π (π⁻¹ (3 : Fin 4)) = 3 := by simp
          rw [h3self, h30] at hlt
          exact absurd hlt (by decide)
        · exact Finset.mem_singleton.mp h33
      have h2m : IsRightToLeftMin π 2 := (isRightToLeftMin_def π 2).mpr fun j hj ↦ by
        have hj3 : j = 3 := by
          fin_cases j <;> first | exact absurd hj (by decide) | rfl
        subst hj3; rw [hπ3]
        exact lt_of_le_of_ne (Fin.le_last _) fun h ↦ by
          have := congrArg Fin.val (π.injective (h.trans hπ3.symm)); omega
      have h2v : π 2 ∈ ({0, 3} : Finset (Fin 4)) := by
        rw [← hr]; exact (apply_mem_rightToLeftMinValues π 2).mpr h2m
      have hπ2 : π 2 = 0 := by
        rcases Finset.mem_insert.mp h2v with h20 | h23
        · exact h20
        · have := π.injective ((Finset.mem_singleton.mp h23).trans hπ3.symm); cases this
      have hmono := (is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions π).mp h321
      have hnot : ∀ j : Fin 4, j < 2 → j ∈ (↑(rightToLeftMinPositions π)ᶜ : Set (Fin 4)) := by
        intro j hj
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, mem_rightToLeftMinPositions]
        intro hrm
        have hmem : π j ∈ ({0, 3} : Finset (Fin 4)) := by
          rw [← hr]; exact (apply_mem_rightToLeftMinValues π j).mpr hrm
        rcases Finset.mem_insert.mp hmem with hm0 | hm3
        · have := π.injective (hm0.trans hπ2.symm); rw [this] at hj; exact absurd hj (by decide)
        · have := π.injective ((Finset.mem_singleton.mp hm3).trans hπ3.symm)
          rw [this] at hj; exact absurd hj (by decide)
      have h01 : π 0 < π 1 := hmono (hnot 0 (by decide)) (hnot 1 (by decide)) (by decide)
      have hval12 : ∀ j : Fin 4, j < 2 → (π j).val = 1 ∨ (π j).val = 2 := by
        intro j hj
        have hn0 : π j ≠ 0 := fun heq ↦ by
          have := π.injective (heq.trans hπ2.symm); rw [this] at hj; exact absurd hj (by decide)
        have hn3 : π j ≠ 3 := fun heq ↦ by
          have := π.injective (heq.trans hπ3.symm); rw [this] at hj; exact absurd hj (by decide)
        have hne0 : (π j).val ≠ 0 := fun hv ↦ hn0 (Fin.ext hv)
        have hne3 : (π j).val ≠ 3 := fun hv ↦ hn3 (Fin.ext hv)
        have := (π j).isLt; omega
      have h0v := hval12 0 (by decide); have h1v := hval12 1 (by decide)
      have hv0 : (π 0).val = 1 := by have := Fin.lt_def.mp h01; omega
      have hv1 : (π 1).val = 2 := by have := Fin.lt_def.mp h01; omega
      ext k; fin_cases k <;> simp [q, hv0, hv1, hπ2, hπ3]
    · rintro rfl; exact ⟨by rw [is321Avoiding_def]; decide, by
        ext x; rw [mem_rightToLeftMinValues, isRightToLeftMin_def]; fin_cases x <;> decide⟩
  have hc1 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦
      Is321Avoiding π ∧ rightToLeftMinValues π = {0, 1}).card = 3 := by
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦
        Is321Avoiding π ∧ rightToLeftMinValues π = {0, 1}) = {p1, p2, p3} := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hp_mem]
    rw [hfilt, Finset.card_eq_three]
    exact ⟨p1, p2, p3, by decide, by decide, by decide, rfl⟩
  have hc2 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦
      Is321Avoiding π ∧ rightToLeftMinValues π = {0, 3}).card = 1 := by
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦
        Is321Avoiding π ∧ rightToLeftMinValues π = {0, 3}) = {q} := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hq_mem]
    rw [hfilt, Finset.card_singleton]
  have h4 := card_twoRowRectFixedTotal_topRowGapMultiset_eq_krewerasNumber (n := 5) (by decide)
    ({1, 3} : Multiset ℕ) (by decide) (by decide)
  have hk4 : krewerasNumber 4 2 ({1, 3} : Multiset ℕ) = 4 := by
    rw [krewerasNumber_def]; decide
  rw [show ({1, 3} : Multiset ℕ).card = 2 by decide, hk4] at h4
  exact ⟨(hcount {0, 1}).trans hc1, (hcount {0, 3}).trans hc2, h4, hk4, by decide⟩

end Papers.arxiv_2410_04860
