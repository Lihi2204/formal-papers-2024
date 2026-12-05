module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Capitelli, Francisco Somma, "On
   sequences arising from randomizing subtraction games", arXiv:2405.19593,
   https://arxiv.org/abs/2405.19593. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19593.General
public import Papers.arxiv_2405_19593.TwoElement

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Randomized Subtraction Games: Closing Remarks, Bridges, and Source Discrepancy Witnesses

This module formalizes the remaining remarks from Section 1 (`1 / 2` limit uniqueness), the
consistency bridge between the Section 2 and Section 3 `α₁` formulas, Section 4 (dynamic
subtraction sets, one-pile Nim, and multi-pile randomized subtraction games) of Capitelli and
Somma, *"On sequences arising from randomizing subtraction games"* (`arXiv:2405.19593`), and
explicit counterexamples documenting the statement discrepancies identified during formalization.

## Main declarations

* `eq_half_of_tendsto_subtractionSeq`, `tendsto_subtractionSeq_half_of_tendsto`: direct proof that
  if `subtractionSeq S` converges to `L`, then `L = 1 / 2`.
* `alphaOneGeneral_pair_eq_alphaOnePair`: equality of `alphaOneGeneral {k, l}` and
  `alphaOnePair k l` for `0 < k < l` with both `k` and `l` odd.
* `dynamicWinProb`, `dynamicWinProb_const_eq`: stochastic winning probability for a pile-size
  dependent subtraction rule `S : ℕ → Finset ℕ`.
* `removeOneOrAllSeq`, `dynamicWinProb_pair_one_self_eq`,
  `isSolution_removeOneOrAllSeq_sub_two_thirds`, `removeOneOrAllSeq_eq`,
  `tendsto_removeOneOrAllSeq`: dynamic game `S(n) = {1, n}` (remove 1 chip or entire pile),
  explicit closed form `-(2 / 3) * (-1 / 2)^n + 2 / 3`, and limit `2 / 3`.
* `nimOnePileSeq`, `dynamicWinProb_Icc_one_eq`, `nimOnePileSeq_eq_half`,
  `dynamicWinProb_Icc_one_eq_half`, `tendsto_nimOnePileSeq`: one-pile Nim `S(n) = {1, ..., n}` and
  proof that `a_n = 1 / 2` for all `n ≥ 2`.
* `multiPileWinProb`, `multiPileWinProb_nonneg`, `multiPileWinProb_le_one`,
  `multiPileWinProb_ge_max'`, `multiPileWinProb_one_pile`, `multiPileWinProb_nim_ge`:
  multi-pile randomized subtraction game winning probabilities and uniform `r`-pile Nim formula.
* `paperLemma2RHS`, `paperAlphaOne`, `erratum_lemma2_counterexample`, `paperLemma2RHS_lt_zero`,
  `erratum_coro2_counterexample`, `erratum_main2_counterexample`,
  `erratum_general_diff_sum_counterexample`, `erratum_dynamic_sign_counterexample`: verified
  counterexamples for source discrepancies.
* `not_tendsto_pair_two_six`, `not_tendsto_pair_even_three_nine`: sharpness witnesses showing why
  Section 2's standing `gcd(k, l) = 1` assumption cannot be omitted.

## Source correspondence

* Section 1, l. 153 (convergence implies limit `1 / 2`): `eq_half_of_tendsto_subtractionSeq`,
  `tendsto_subtractionSeq_half_of_tendsto`.
* Sections 2 & 3 consistency: `alphaOneGeneral_pair_eq_alphaOnePair`.
* Section 4.2, `S = {1, n}` (ll. 380--387): `dynamicWinProb`, `removeOneOrAllSeq`,
  `dynamicWinProb_pair_one_self_eq`, `isSolution_removeOneOrAllSeq_sub_two_thirds`,
  `removeOneOrAllSeq_eq`, `tendsto_removeOneOrAllSeq`, `erratum_dynamic_sign_counterexample`.
* Section 4.2, `S = {1, ..., n}` (ll. 388--392): `nimOnePileSeq`,
  `dynamicWinProb_Icc_one_eq`, `nimOnePileSeq_eq_half`, `dynamicWinProb_Icc_one_eq_half`,
  `tendsto_nimOnePileSeq`.
* Section 4.3, several piles and `r`-pile Nim (ll. 394--405): `multiPileWinProb`,
  `multiPileWinProb_ge_max'`, `multiPileWinProb_one_pile`, `multiPileWinProb_nim_ge`.
* Section 2 errata witnesses (ll. 284--321): `paperLemma2RHS`, `paperAlphaOne`,
  `erratum_lemma2_counterexample`, `erratum_coro2_counterexample`, `erratum_main2_counterexample`;
  coprimality sharpness examples: `not_tendsto_pair_two_six`, `not_tendsto_pair_even_three_nine`.
* Section 3 intermediate equality witness (l. 355): `erratum_general_diff_sum_counterexample`.

## Formalization notes

* In Section 4.2 (`S = {1, n}`, l. 386), the characteristic polynomial of the homogeneous shifted
  recurrence is written as `x - 1 / 2` and the closed form as `α₁ (1 / 2)^n + 2 / 3`; the true
  characteristic polynomial is `x + 1 / 2` and the true closed form is
  `-(2 / 3) (-1 / 2)^n + 2 / 3` (`erratum_dynamic_sign_counterexample`). The limit `2 / 3` holds.
* In Section 3 (l. 355), the intermediate equality `t d_t - ∑_{i=1}^{t-1} d_i = ∑_{i=1}^t d_i`
  fails in general (e.g. `S = {1, 5}` gives `9 ≠ 6`, `erratum_general_diff_sum_counterexample`),
  while the outer equality `χ'_S(-1) = ∑_{i=1}^t k_i` holds (`derivative_charPolyS_eval_neg_one`).
* Section 2 errata from `TwoElement.lean` are accompanied by explicit verified counterexamples on
  `{3, 5}` (`erratum_lemma2_counterexample`, `erratum_coro2_counterexample`,
  `erratum_main2_counterexample`), together with coprimality-sharpness witnesses `{2, 6}` and
  `{3, 9}` (`not_tendsto_pair_two_six`, `not_tendsto_pair_even_three_nine`).
-/

public section

open Filter Finset Polynomial Topology

namespace Papers.arxiv_2405_19593

/-! ### 1. Section 1 limit uniqueness and Section 2/3 consistency -/

/-- Any convergent sequence `subtractionSeq S` for a subtraction set `S` must converge to `1 / 2`.
-/
theorem eq_half_of_tendsto_subtractionSeq {S : Finset ℕ} (hS : IsSubtractionSet S) {L : ℝ}
    (hL : Tendsto (subtractionSeq S) atTop (nhds L)) : L = 1 / 2 := by
  set kt := S.max' hS.nonempty
  have hlhs : Tendsto (fun n : ℕ ↦ subtractionSeq S (n + kt)) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat kt).mpr hL
  have hterm : ∀ k ∈ S,
      Tendsto (fun n : ℕ ↦ subtractionSeq S (n + kt - k)) atTop (nhds L) := by
    intro k hk
    have hle : k ≤ kt := Finset.le_max' S k hk
    have hshift : Tendsto (fun n : ℕ ↦ subtractionSeq S (n + (kt - k))) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat (kt - k)).mpr hL
    refine hshift.congr fun n ↦ ?_
    rw [Nat.add_sub_assoc hle n]
  have hsum_gen : ∀ s : Finset ℕ,
      (∀ k ∈ s, Tendsto (fun n : ℕ ↦ subtractionSeq S (n + kt - k)) atTop (nhds L)) →
      Tendsto (fun n : ℕ ↦ ∑ k ∈ s, subtractionSeq S (n + kt - k)) atTop (nhds (∑ _ ∈ s, L)) := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun n : ℕ ↦ ∑ k ∈ insert a s, subtractionSeq S (n + kt - k)) =
          fun n : ℕ ↦ subtractionSeq S (n + kt - a) +
            ∑ k ∈ s, subtractionSeq S (n + kt - k) := by
        ext n
        exact Finset.sum_insert ha
      rw [Finset.sum_insert ha]
      have ha_t := hs a (Finset.mem_insert_self a s)
      have ih_t := ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
      simpa only [heq] using ha_t.add ih_t
  have hsum : Tendsto (fun n : ℕ ↦ ∑ k ∈ S, subtractionSeq S (n + kt - k)) atTop
      (nhds (∑ _ ∈ S, L)) :=
    hsum_gen S hterm
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hrhs : Tendsto
      (fun n : ℕ ↦ 1 - (1 / (S.card : ℝ)) * ∑ k ∈ S, subtractionSeq S (n + kt - k))
      atTop (nhds (1 - L)) := by
    have hconst : 1 - (1 / (S.card : ℝ)) * (∑ _ ∈ S, L) = 1 - L := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_ne, one_mul]
    rw [← hconst]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum)
  have hrec : (fun n : ℕ ↦ subtractionSeq S (n + kt)) =
      fun n : ℕ ↦ 1 - (1 / (S.card : ℝ)) * ∑ k ∈ S, subtractionSeq S (n + kt - k) := by
    ext n
    exact subtractionSeq_eq_sub_sum_of_ge_max' hS (Nat.le_add_left kt n)
  rw [← hrec] at hrhs
  have heq : L = 1 - L := tendsto_nhds_unique hlhs hrhs
  linarith

/-- If `subtractionSeq S` converges to some limit `L`, then it converges to `1 / 2`. -/
theorem tendsto_subtractionSeq_half_of_tendsto {S : Finset ℕ} (hS : IsSubtractionSet S) {L : ℝ}
    (hL : Tendsto (subtractionSeq S) atTop (nhds L)) :
    Tendsto (subtractionSeq S) atTop (nhds (1 / 2)) :=
  (eq_half_of_tendsto_subtractionSeq hS hL) ▸ hL

/-- For every odd pair `0 < k < l`, the general alternating-limit formula `alphaOneGeneral {k, l}`
agrees identically with the explicit two-element formula `alphaOnePair k l`. -/
theorem alphaOneGeneral_pair_eq_alphaOnePair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    alphaOneGeneral ({k, l} : Finset ℕ) = alphaOnePair k l := by
  have hne : ({k, l} : Finset ℕ).Nonempty := ⟨k, Finset.mem_insert_self k {l}⟩
  have hmax : ({k, l} : Finset ℕ).max' hne = l := pair_max' hkl hne
  have hden : ∑ x ∈ ({k, l} : Finset ℕ), (x : ℝ) = ((l + k : ℕ) : ℝ) := by
    rw [Finset.sum_pair hkl.ne]
    push_cast
    ring
  have hfilt1 : ∀ i ∈ Finset.range (l - k),
      ({k, l} : Finset ℕ).filter (fun x ↦ l - x ≤ i) = {l} := by
    intro i hi
    have hi_lt : i < l - k := Finset.mem_range.mp hi
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by omega⟩
  have hfilt2 : ∀ i ∈ Finset.Ico (l - k) l,
      ({k, l} : Finset ℕ).filter (fun x ↦ l - x ≤ i) = {k, l} := by
    intro i hi
    have hi_lo : l - k ≤ i := (Finset.mem_Ico.mp hi).1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, _⟩; exact hx
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hi_lo⟩
      · exact ⟨Or.inr rfl, by omega⟩
  rw [alphaOneGeneral_def hne, hmax, hden, alphaOnePair_eq_sum hk hkl hk_odd hl_odd,
    div_eq_inv_mul, ← one_div]
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le l k)]
  have hs1 : ∑ i ∈ Finset.range (l - k),
        ((({k, l} : Finset ℕ).filter (fun x ↦ l - x ≤ i)).card : ℝ) * (-1 : ℝ) ^ i *
          (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) =
      ∑ i ∈ Finset.range (l - k),
        (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hfilt1 i hi, Finset.card_singleton, Nat.cast_one, one_mul]
  have hs2 : ∑ i ∈ Finset.Ico (l - k) l,
        ((({k, l} : Finset ℕ).filter (fun x ↦ l - x ≤ i)).card : ℝ) * (-1 : ℝ) ^ i *
          (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) =
      2 * ∑ i ∈ Finset.Ico (l - k) l,
        (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hfilt2 i hi, Finset.card_pair hkl.ne, Nat.cast_ofNat]
    ring
  rw [hs1, hs2]

/-! ### 2. Dynamic one-pile subtraction games (Section 4.2) -/

/-- Winning probability for the next player in a randomized one-pile subtraction game with
position-dependent subtraction set `S : ℕ → Finset ℕ`. At pile size `n`, a move `k` is chosen
uniformly from `(S n).filter (fun k ↦ 0 < k ∧ k ≤ n)`; if none exists, the next player loses (`0`).
-/
noncomputable def dynamicWinProb (S : ℕ → Finset ℕ) (n : ℕ) : ℝ :=
  let valid := (S n).filter (fun k ↦ 0 < k ∧ k ≤ n)
  if valid = ∅ then 0
  else 1 - (1 / (valid.card : ℝ)) * ∑ k ∈ valid.attach, dynamicWinProb S (n - k.1)
termination_by n
decreasing_by
  have hk := (Finset.mem_filter.mp k.2).2
  omega

/-- Unfolding equation for `dynamicWinProb`. -/
theorem dynamicWinProb_eq (S : ℕ → Finset ℕ) (n : ℕ) :
    dynamicWinProb S n =
      let valid := (S n).filter (fun k ↦ 0 < k ∧ k ≤ n)
      if valid = ∅ then 0
      else 1 - (1 / (valid.card : ℝ)) * ∑ k ∈ valid, dynamicWinProb S (n - k) := by
  rw [dynamicWinProb]
  dsimp only
  split_ifs with h
  · rfl
  · congr 2
    exact Finset.sum_attach _ (fun k ↦ dynamicWinProb S (n - k))

private lemma dynamicWinProb_bounds (S : ℕ → Finset ℕ) :
    ∀ n : ℕ, 0 ≤ dynamicWinProb S n ∧ dynamicWinProb S n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [dynamicWinProb_eq]
    dsimp only
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · set valid := (S n).filter (fun k ↦ 0 < k ∧ k ≤ n)
      have hcard_pos : (0 : ℝ) < valid.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
      have hmem : ∀ k ∈ valid, 0 ≤ dynamicWinProb S (n - k) ∧ dynamicWinProb S (n - k) ≤ 1 := by
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        exact ih (n - k) (by omega)
      have hsum_nonneg : 0 ≤ ∑ k ∈ valid, dynamicWinProb S (n - k) :=
        Finset.sum_nonneg fun k hk ↦ (hmem k hk).1
      have hsum_le : ∑ k ∈ valid, dynamicWinProb S (n - k) ≤ valid.card := by
        calc
          ∑ k ∈ valid, dynamicWinProb S (n - k) ≤ ∑ _ ∈ valid, (1 : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ (hmem k hk).2
          _ = valid.card := by simp
      have havg_nonneg : 0 ≤ (1 / (valid.card : ℝ)) * ∑ k ∈ valid, dynamicWinProb S (n - k) :=
        mul_nonneg (one_div_nonneg.mpr hcard_pos.le) hsum_nonneg
      have havg_le : (1 / (valid.card : ℝ)) * ∑ k ∈ valid, dynamicWinProb S (n - k) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hcard_pos]
        exact hsum_le
      exact ⟨sub_nonneg.mpr havg_le, sub_le_self 1 havg_nonneg⟩

/-- `dynamicWinProb S n` is always nonnegative. -/
theorem dynamicWinProb_nonneg (S : ℕ → Finset ℕ) (n : ℕ) : 0 ≤ dynamicWinProb S n :=
  (dynamicWinProb_bounds S n).1

/-- `dynamicWinProb S n` never exceeds `1`. -/
theorem dynamicWinProb_le_one (S : ℕ → Finset ℕ) (n : ℕ) : dynamicWinProb S n ≤ 1 :=
  (dynamicWinProb_bounds S n).2

/-- At pile size `0`, there are no valid positive moves, so `dynamicWinProb S 0 = 0`. -/
theorem dynamicWinProb_zero (S : ℕ → Finset ℕ) : dynamicWinProb S 0 = 0 := by
  rw [dynamicWinProb_eq]
  dsimp only
  have hempty : (S 0).filter (fun k ↦ 0 < k ∧ k ≤ 0) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hk0 hle
    omega
  rw [ite_eq_left hempty]

/-- When the subtraction set `fun _ ↦ S` is constant, `dynamicWinProb` agrees identically with
`subtractionWinProb S`. -/
theorem dynamicWinProb_const_eq (S : Finset ℕ) (n : ℕ) :
    dynamicWinProb (fun _ ↦ S) n = subtractionWinProb S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [dynamicWinProb_eq, subtractionWinProb_eq]
    dsimp only
    split_ifs with h
    · rfl
    · congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := (Finset.mem_filter.mp hk).2
      exact ih (n - k) (by omega)

/-- Recurrence sequence for the dynamic subtraction game with `S(n) = {1, n}` (remove `1` chip or
the entire pile): `a_0 = 0`, `a_{n+1} = 1 - (1 / 2) * a_n`. -/
noncomputable def removeOneOrAllSeq : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 - (1 / 2 : ℝ) * removeOneOrAllSeq n

/-- Base value `removeOneOrAllSeq 0 = 0`. -/
@[simp, grind =]
theorem removeOneOrAllSeq_zero : removeOneOrAllSeq 0 = 0 := by
  rw [removeOneOrAllSeq]

/-- Recurrence step `removeOneOrAllSeq (n + 1) = 1 - (1 / 2) * removeOneOrAllSeq n`. -/
@[simp, grind =]
theorem removeOneOrAllSeq_succ (n : ℕ) :
    removeOneOrAllSeq (n + 1) = 1 - (1 / 2 : ℝ) * removeOneOrAllSeq n := by
  rw [removeOneOrAllSeq]

/-- Exact bridge between the dynamic game probability with `S(n) = {1, n}` and
`removeOneOrAllSeq`. -/
theorem dynamicWinProb_pair_one_self_eq (n : ℕ) :
    dynamicWinProb (fun m ↦ ({1, m} : Finset ℕ)) n = removeOneOrAllSeq n := by
  induction n with
  | zero => rw [dynamicWinProb_zero, removeOneOrAllSeq_zero]
  | succ n ih =>
    cases n with
    | zero =>
      rw [dynamicWinProb_eq]
      dsimp only
      have hvalid : (({1, 1} : Finset ℕ).filter (fun k ↦ 0 < k ∧ k ≤ 1)) = {1} := by decide
      rw [hvalid, ite_eq_right (Finset.singleton_ne_empty 1), Finset.card_singleton,
        Finset.sum_singleton, Nat.sub_self, dynamicWinProb_zero, removeOneOrAllSeq_succ,
        removeOneOrAllSeq_zero]
      norm_num
    | succ m =>
      rw [dynamicWinProb_eq]
      dsimp only
      have hne : (1 : ℕ) ≠ m + 2 := by omega
      have hvalid : (({1, m + 2} : Finset ℕ).filter (fun k ↦ 0 < k ∧ k ≤ m + 2)) = {1, m + 2} := by
        rw [Finset.filter_eq_self]
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · omega
        · rw [Finset.mem_singleton.mp hk']; omega
      have hne_empty : ({1, m + 2} : Finset ℕ) ≠ ∅ := Finset.insert_ne_empty 1 {m + 2}
      rw [hvalid, ite_eq_right hne_empty, Finset.card_pair hne, Finset.sum_pair hne, Nat.sub_self,
        dynamicWinProb_zero, show m + 2 - 1 = m + 1 by omega, ih, add_zero,
        removeOneOrAllSeq_succ (m + 1)]
      norm_num

/-- The shifted sequence `n ↦ (removeOneOrAllSeq n - 2 / 3 : ℂ)` solves the first-order monic
linear recurrence with characteristic polynomial `X + C (1 / 2 : ℂ)`. -/
theorem isSolution_removeOneOrAllSeq_sub_two_thirds :
    (LinearRecurrence.ofMonic (X + C (1 / 2 : ℂ))).IsSolution
      (fun n : ℕ ↦ ((removeOneOrAllSeq n - 2 / 3 : ℝ) : ℂ)) := by
  have hmonic : (X + C (1 / 2 : ℂ)).Monic := Polynomial.monic_X_add_C (1 / 2 : ℂ)
  rw [LinearRecurrence.isSolution_ofMonic_iff hmonic]
  ext n
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.add_apply,
    Module.algebraMap_end_apply, Pi.add_apply, LinearMap.funLeft_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  have hstep : removeOneOrAllSeq (n + 1) - 2 / 3 + (1 / 2 : ℝ) * (removeOneOrAllSeq n - 2 / 3) =
      0 := by
    rw [removeOneOrAllSeq_succ]
    ring
  have hC := congrArg Complex.ofReal hstep
  simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero] using hC

/-- Exact closed form `removeOneOrAllSeq n = -(2 / 3) * (-1 / 2)^n + 2 / 3`. -/
theorem removeOneOrAllSeq_eq (n : ℕ) :
    removeOneOrAllSeq n = -(2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ n + 2 / 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [removeOneOrAllSeq_succ, ih, pow_succ]
    ring

/-- The dynamic sequence `removeOneOrAllSeq` converges to `2 / 3`. -/
theorem tendsto_removeOneOrAllSeq :
    Tendsto removeOneOrAllSeq atTop (nhds (2 / 3 : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hmul : Tendsto (fun n : ℕ ↦ -(2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ n + 2 / 3) atTop
      (nhds (-(2 / 3 : ℝ) * 0 + 2 / 3)) :=
    (tendsto_const_nhds.mul hpow).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hmul
  exact hmul.congr fun n ↦ (removeOneOrAllSeq_eq n).symm

/-- Recurrence sequence for one-pile randomized Nim (`S(n) = {1, ..., n}`): `a_0 = 0`, `a_1 = 1`,
and `a_n = 1 - (1 / n) * ∑ j < n, a_j` for `n ≥ 2`. -/
noncomputable def nimOnePileSeq (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then 1
  else 1 - (1 / (n : ℝ)) * ∑ j ∈ (Finset.range n).attach, nimOnePileSeq j.1
termination_by n
decreasing_by
  have hj := Finset.mem_range.mp j.2
  omega

/-- Base value `nimOnePileSeq 0 = 0`. -/
@[simp, grind =]
theorem nimOnePileSeq_zero : nimOnePileSeq 0 = 0 := by
  rw [nimOnePileSeq]
  norm_num

/-- Base value `nimOnePileSeq 1 = 1`. -/
@[simp, grind =]
theorem nimOnePileSeq_one : nimOnePileSeq 1 = 1 := by
  rw [nimOnePileSeq]
  norm_num

/-- Recurrence step for `nimOnePileSeq` at `n ≥ 2`. -/
theorem nimOnePileSeq_ge_two {n : ℕ} (hn : 2 ≤ n) :
    nimOnePileSeq n = 1 - (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, nimOnePileSeq j := by
  rw [nimOnePileSeq, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2
  exact Finset.sum_attach (Finset.range n) nimOnePileSeq

/-- Exact bridge between `dynamicWinProb (fun m ↦ Finset.Icc 1 m)` and `nimOnePileSeq`. -/
theorem dynamicWinProb_Icc_one_eq (n : ℕ) :
    dynamicWinProb (fun m ↦ Finset.Icc 1 m) n = nimOnePileSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [dynamicWinProb_zero, nimOnePileSeq_zero]
    · rw [dynamicWinProb_eq]
      dsimp only
      have hvalid : (Finset.Icc 1 1).filter (fun k ↦ 0 < k ∧ k ≤ 1) = {1} := by decide
      rw [hvalid, ite_eq_right (Finset.singleton_ne_empty 1), Finset.card_singleton,
        Finset.sum_singleton, Nat.sub_self, dynamicWinProb_zero, nimOnePileSeq_one]
      norm_num
    · rw [dynamicWinProb_eq]
      dsimp only
      have hvalid : (Finset.Icc 1 (m + 2)).filter (fun k ↦ 0 < k ∧ k ≤ m + 2) =
          Finset.Icc 1 (m + 2) := by
        rw [Finset.filter_eq_self]
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      have hne : Finset.Icc 1 (m + 2) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [hvalid, ite_eq_right hne, Nat.card_Icc, show m + 2 + 1 - 1 = m + 2 by omega,
        nimOnePileSeq_ge_two (by omega)]
      congr 2
      have hih : ∑ k ∈ Finset.Icc 1 (m + 2), dynamicWinProb (fun j ↦ Finset.Icc 1 j) (m + 2 - k) =
          ∑ k ∈ Finset.Icc 1 (m + 2), nimOnePileSeq (m + 2 - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
        exact ih (m + 2 - k) (by omega)
      rw [hih]
      refine Finset.sum_bij (fun k _ ↦ m + 2 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
        rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
        omega
      · intro j hj
        have hj_lt : j < m + 2 := Finset.mem_range.mp hj
        exact ⟨m + 2 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _
        rfl

/-- For every `n ≥ 2`, one-pile randomized Nim is exactly balanced: `nimOnePileSeq n = 1 / 2`. -/
theorem nimOnePileSeq_eq_half {n : ℕ} (hn : 2 ≤ n) : nimOnePileSeq n = 1 / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [nimOnePileSeq_ge_two hn, ← Finset.sum_range_add_sum_Ico _ hn,
      Finset.sum_range_succ, Finset.sum_range_one, nimOnePileSeq_zero, nimOnePileSeq_one,
      zero_add]
    have hconst : ∑ j ∈ Finset.Ico 2 n, nimOnePileSeq j =
        ∑ _ ∈ Finset.Ico 2 n, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Ico.mp hj with ⟨hj2, hjn⟩
      exact ih j hjn hj2
    rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
    ring

/-- One-pile randomized Nim converges trivially to `1 / 2`. -/
theorem tendsto_nimOnePileSeq : Tendsto nimOnePileSeq atTop (nhds (1 / 2 : ℝ)) :=
  tendsto_atTop_of_eventually_const fun _ hn ↦ nimOnePileSeq_eq_half hn

/-- For every `n ≥ 2`, the dynamic winning probability for one-pile randomized Nim is `1 / 2`. -/
theorem dynamicWinProb_Icc_one_eq_half {n : ℕ} (hn : 2 ≤ n) :
    dynamicWinProb (fun m ↦ Finset.Icc 1 m) n = 1 / 2 :=
  (dynamicWinProb_Icc_one_eq n).trans (nimOnePileSeq_eq_half hn)

/-! ### 3. Multi-pile randomized subtraction games (Section 4.3) -/

private lemma sum_update_lt_of_pos_le {r : ℕ} (pos : Fin r → ℕ) (j : Fin r) {k : ℕ}
    (hk_pos : 0 < k) (hk_le : k ≤ pos j) :
    ∑ m : Fin r, Function.update pos j (pos j - k) m < ∑ m : Fin r, pos m := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ pos (Finset.mem_univ j)]
  have hother : ∑ m ∈ Finset.univ.erase j, Function.update pos j (pos j - k) m =
      ∑ m ∈ Finset.univ.erase j, pos m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hm) _ pos
  rw [Function.update_self, hother]
  omega

/-- Exact winning probability for the next player in an `r`-pile randomized subtraction game with
pile-wise subtraction sets `S : Fin r → Finset ℕ` and pile configuration `pos : Fin r → ℕ`. At
each turn, an active pile `j` (one with at least one valid move `0 < k ≤ pos j`, `k ∈ S j`) is
selected uniformly at random, then a valid move `k` in `S j` is selected uniformly at random. If
no pile has a valid move, the next player loses (`0`). -/
noncomputable def multiPileWinProb {r : ℕ} (S : Fin r → Finset ℕ) (pos : Fin r → ℕ) : ℝ :=
  let validMoves := fun j : Fin r ↦ (S j).filter (fun k ↦ 0 < k ∧ k ≤ pos j)
  let activePiles := Finset.univ.filter (fun j : Fin r ↦ (validMoves j).Nonempty)
  if activePiles = ∅ then 0
  else
    1 - (1 / (activePiles.card : ℝ)) *
      ∑ j ∈ activePiles.attach,
        (1 / ((validMoves j.1).card : ℝ)) *
          ∑ k ∈ (validMoves j.1).attach,
            multiPileWinProb S (Function.update pos j.1 (pos j.1 - k.1))
termination_by ∑ m : Fin r, pos m
decreasing_by
  have hk := (Finset.mem_filter.mp k.2).2
  exact sum_update_lt_of_pos_le pos j.1 hk.1 hk.2

/-- Unfolding equation for `multiPileWinProb`. -/
theorem multiPileWinProb_eq {r : ℕ} (S : Fin r → Finset ℕ) (pos : Fin r → ℕ) :
    multiPileWinProb S pos =
      let validMoves := fun j : Fin r ↦ (S j).filter (fun k ↦ 0 < k ∧ k ≤ pos j)
      let activePiles := Finset.univ.filter (fun j : Fin r ↦ (validMoves j).Nonempty)
      if activePiles = ∅ then 0
      else
        1 - (1 / (activePiles.card : ℝ)) *
          ∑ j ∈ activePiles,
            (1 / ((validMoves j).card : ℝ)) *
              ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) := by
  rw [multiPileWinProb]
  dsimp only
  split_ifs with h
  · rfl
  · congr 2
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_attach _ _)
    congr 1
    exact Finset.sum_attach _ (fun k ↦ multiPileWinProb S (Function.update pos j.1 (pos j.1 - k)))

private lemma multiPileWinProb_bounds {r : ℕ} (S : Fin r → Finset ℕ) :
    ∀ n : ℕ, ∀ pos : Fin r → ℕ, ∑ m : Fin r, pos m = n →
      0 ≤ multiPileWinProb S pos ∧ multiPileWinProb S pos ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos hsum
    rw [multiPileWinProb_eq]
    dsimp only
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · set validMoves := fun j : Fin r ↦ (S j).filter (fun k ↦ 0 < k ∧ k ≤ pos j)
      set activePiles := Finset.univ.filter (fun j : Fin r ↦ (validMoves j).Nonempty)
      have hp_pos : (0 : ℝ) < activePiles.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
      have hinner : ∀ j ∈ activePiles,
          0 ≤ (1 / ((validMoves j).card : ℝ)) *
              ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) ∧
            (1 / ((validMoves j).card : ℝ)) *
              ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) ≤ 1 := by
        intro j hj
        have hj_ne : (validMoves j).Nonempty := (Finset.mem_filter.mp hj).2
        have hvc_pos : (0 : ℝ) < (validMoves j).card :=
          Nat.cast_pos.mpr hj_ne.card_pos
        have hk_bounds : ∀ k ∈ validMoves j,
            0 ≤ multiPileWinProb S (Function.update pos j (pos j - k)) ∧
              multiPileWinProb S (Function.update pos j (pos j - k)) ≤ 1 := by
          intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          have hlt := sum_update_lt_of_pos_le pos j hk'.1 hk'.2
          exact ih _ (hsum ▸ hlt) _ rfl
        have hs0 : 0 ≤ ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) :=
          Finset.sum_nonneg fun k hk ↦ (hk_bounds k hk).1
        have hs1 : ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) ≤
            (validMoves j).card := by
          calc
            ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k))
                ≤ ∑ _ ∈ validMoves j, (1 : ℝ) := Finset.sum_le_sum fun k hk ↦ (hk_bounds k hk).2
            _ = (validMoves j).card := by simp
        refine ⟨mul_nonneg (one_div_nonneg.mpr hvc_pos.le) hs0, ?_⟩
        rw [one_div_mul_eq_div, div_le_one hvc_pos]
        exact hs1
      have houter0 : 0 ≤ (1 / (activePiles.card : ℝ)) *
          ∑ j ∈ activePiles, (1 / ((validMoves j).card : ℝ)) *
            ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) :=
        mul_nonneg (one_div_nonneg.mpr hp_pos.le) (Finset.sum_nonneg fun j hj ↦ (hinner j hj).1)
      have houter1 : (1 / (activePiles.card : ℝ)) *
          ∑ j ∈ activePiles, (1 / ((validMoves j).card : ℝ)) *
            ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k)) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hp_pos]
        calc
          ∑ j ∈ activePiles, (1 / ((validMoves j).card : ℝ)) *
              ∑ k ∈ validMoves j, multiPileWinProb S (Function.update pos j (pos j - k))
              ≤ ∑ _ ∈ activePiles, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ (hinner j hj).2
          _ = activePiles.card := by simp
      exact ⟨sub_nonneg.mpr houter1, sub_le_self 1 houter0⟩

/-- `multiPileWinProb S pos` is always nonnegative. -/
theorem multiPileWinProb_nonneg {r : ℕ} (S : Fin r → Finset ℕ) (pos : Fin r → ℕ) :
    0 ≤ multiPileWinProb S pos :=
  (multiPileWinProb_bounds S _ pos rfl).1

/-- `multiPileWinProb S pos` never exceeds `1`. -/
theorem multiPileWinProb_le_one {r : ℕ} (S : Fin r → Finset ℕ) (pos : Fin r → ℕ) :
    multiPileWinProb S pos ≤ 1 :=
  (multiPileWinProb_bounds S _ pos rfl).2

/-- When `0 < r`, each `S j` is a subtraction set, and every pile satisfies
`pos j ≥ (S j).max'`, `multiPileWinProb S pos` satisfies the full multi-pile recurrence formula.
-/
theorem multiPileWinProb_ge_max' {r : ℕ} (hr : 0 < r) {S : Fin r → Finset ℕ}
    (hS : ∀ j : Fin r, IsSubtractionSet (S j)) {pos : Fin r → ℕ}
    (hpos : ∀ j : Fin r, (S j).max' (hS j).nonempty ≤ pos j) :
    multiPileWinProb S pos =
      1 - (1 / (r : ℝ)) * ∑ j : Fin r,
        (1 / ((S j).card : ℝ)) * ∑ k ∈ S j,
          multiPileWinProb S (Function.update pos j (pos j - k)) := by
  have hvalid : ∀ j : Fin r, (S j).filter (fun k ↦ 0 < k ∧ k ≤ pos j) = S j := by
    intro j
    rw [Finset.filter_eq_self]
    intro k hk
    exact ⟨(hS j).pos_of_mem hk, (Finset.le_max' (S j) k hk).trans (hpos j)⟩
  have hactive : Finset.univ.filter
      (fun j : Fin r ↦ ((S j).filter (fun k ↦ 0 < k ∧ k ≤ pos j)).Nonempty) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro j _
    rw [hvalid j]
    exact (hS j).nonempty
  have huniv_ne : (Finset.univ : Finset (Fin r)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [multiPileWinProb_eq]
  dsimp only
  simp only [hactive, ite_eq_right huniv_ne, Finset.card_univ, Fintype.card_fin]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hvalid j]

/-- In the single-pile case `r = 1`, `multiPileWinProb` reduces to `subtractionWinProb`. -/
theorem multiPileWinProb_one_pile (S : Finset ℕ) (n : ℕ) :
    multiPileWinProb (fun _ : Fin 1 ↦ S) (fun _ ↦ n) = subtractionWinProb S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set valid := S.filter (fun k ↦ 0 < k ∧ k ≤ n)
    have hupd : ∀ k : ℕ, Function.update (fun _ : Fin 1 ↦ n) 0 (n - k) = fun _ ↦ n - k := by
      intro k
      ext i
      fin_cases i
      simp
    rw [multiPileWinProb_eq, subtractionWinProb_eq]
    dsimp only
    change (if Finset.univ.filter (fun _ : Fin 1 ↦ valid.Nonempty) = ∅ then 0
        else 1 - (1 / ((Finset.univ.filter (fun _ : Fin 1 ↦ valid.Nonempty)).card : ℝ)) *
          ∑ j ∈ Finset.univ.filter (fun _ : Fin 1 ↦ valid.Nonempty),
            (1 / (valid.card : ℝ)) *
              ∑ k ∈ valid, multiPileWinProb (fun _ : Fin 1 ↦ S)
                (Function.update (fun _ : Fin 1 ↦ n) j (n - k))) =
      if valid = ∅ then 0
      else 1 - (1 / (valid.card : ℝ)) * ∑ k ∈ valid, subtractionWinProb S (n - k)
    by_cases hv : valid = ∅
    · have hact : Finset.univ.filter (fun _ : Fin 1 ↦ valid.Nonempty) = ∅ := by
        ext j
        simp [hv]
      rw [ite_eq_left hact, ite_eq_left hv]
    · have hv_ne : valid.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
      have hact : Finset.univ.filter (fun _ : Fin 1 ↦ valid.Nonempty) = Finset.univ := by
        ext j
        simp [hv_ne]
      have huniv_ne : (Finset.univ : Finset (Fin 1)) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨0, Finset.mem_univ _⟩
      rw [hact, ite_eq_right huniv_ne, ite_eq_right hv, Finset.card_univ, Fintype.card_fin,
        Fin.sum_univ_one, Nat.cast_one, div_one, one_mul]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hupd k]
      have hk' := (Finset.mem_filter.mp hk).2
      exact ih (n - k) (by omega)

/-- For `r`-pile Nim with uniform move set `S_j = {1, ..., n}` (`0 < r`, `0 < n`) and
`∀ j, n ≤ pos j`, `multiPileWinProb` satisfies the `1 / (r * n)` recurrence formula. -/
theorem multiPileWinProb_nim_ge {r n : ℕ} (hr : 0 < r) (hn : 0 < n) {pos : Fin r → ℕ}
    (hpos : ∀ j : Fin r, n ≤ pos j) :
    multiPileWinProb (fun _ : Fin r ↦ Finset.Icc 1 n) pos =
      1 - (1 / ((r * n : ℕ) : ℝ)) * ∑ j : Fin r, ∑ k ∈ Finset.Icc 1 n,
        multiPileWinProb (fun _ : Fin r ↦ Finset.Icc 1 n) (Function.update pos j (pos j - k)) := by
  have hS : ∀ _ : Fin r, IsSubtractionSet (Finset.Icc 1 n) := fun _ ↦
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩, fun k hk ↦ (Finset.mem_Icc.mp hk).1⟩
  have hmax : (Finset.Icc 1 n).max' (hS ⟨0, hr⟩).nonempty = n := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun k hk ↦ (Finset.mem_Icc.mp hk).2
    · exact Finset.le_max' _ n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hpos' : ∀ j : Fin r, (Finset.Icc 1 n).max' (hS j).nonempty ≤ pos j := fun j ↦ by
    rw [hmax]
    exact hpos j
  rw [multiPileWinProb_ge_max' hr hS hpos']
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  simp_rw [hcard, ← Finset.mul_sum]
  push_cast
  congr 1
  ring

/-! ### 4. Verified counterexamples for source discrepancies -/

/-- Uncorrected piecewise formula for `∑ i ∈ Ico (l - k) l, (-1)^i * a_i` formed by negating
the count of nonzero `±1` summands rather than summing the alternating signs. -/
@[expose]
def paperLemma2RHS (k l : ℕ) : ℝ :=
  if Even (l / k) then -((k * (l / k + 1) : ℕ) : ℝ) + (l : ℝ)
  else -(l : ℝ) + ((k * (l / k) : ℕ) : ℝ)

/-- Uncorrected piecewise formula for `α₁` obtained by substituting `paperLemma2RHS k l` into
the alternating initial-condition sum for odd `k` and `l`. -/
@[expose]
noncomputable def paperAlphaOne (k l : ℕ) : ℝ :=
  if Even (l / k) then
    (-((l / k : ℕ) : ℝ) / 2 - ((k * (l / k + 1) : ℕ) : ℝ) + (l : ℝ) - 1) / ((l + k : ℕ) : ℝ)
  else
    (-(((l / k : ℕ) - 1 : ℕ) : ℝ) / 2 - (l : ℝ) + ((k * (l / k) : ℕ) : ℝ) - 1) /
      ((l + k : ℕ) : ℝ)

/-- For all `0 < k < l` with `¬ k ∣ l` (which holds whenever `k ≥ 3` is odd and `Nat.Coprime k l`),
`paperLemma2RHS k l` is strictly negative, whereas the true alternating sum vanishes identically.
-/
theorem paperLemma2RHS_lt_zero {k l : ℕ} (hk : 0 < k) (hndvd : ¬ k ∣ l) :
    paperLemma2RHS k l < 0 := by
  have hdiv := Nat.div_add_mod l k
  have hmod_pos : 0 < l % k := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : l % k < k := Nat.mod_lt l hk
  rw [paperLemma2RHS]
  split_ifs
  · have hlt : l < k * (l / k + 1) := by nlinarith
    have hltR : (l : ℝ) < ((k * (l / k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  · have hlt : k * (l / k) < l := by omega
    have hltR : ((k * (l / k) : ℕ) : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hlt
    linarith

/-- Explicit counterexample comparing `paperLemma2RHS` with the true alternating sum over
`Ico (l - k) l`: `{3, 5}` satisfies `0 < 3 < 5`, `Nat.Coprime 3 5`, `Odd 3`, and `Odd 5`, the
true sum over `Ico (5 - 3) 5` is `0`, while `paperLemma2RHS 3 5 = -2`. -/
theorem erratum_lemma2_counterexample :
    0 < (3 : ℕ) ∧ (3 : ℕ) < 5 ∧ Nat.Coprime 3 5 ∧ Odd 3 ∧ Odd 5 ∧
      ∑ i ∈ Finset.Ico (5 - 3) 5, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / 3 + 1)) / 2) = 0 ∧
      paperLemma2RHS 3 5 = -2 ∧
      paperLemma2RHS 3 5 ≠
        ∑ i ∈ Finset.Ico (5 - 3) 5, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / 3 + 1)) / 2) := by
  have hsum :
      ∑ i ∈ Finset.Ico (5 - 3) 5, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / 3 + 1)) / 2) = 0 :=
    sum_neg_one_pow_mul_singleton_Ico (by decide) (by decide) (by decide) (by decide)
  have hpaper : paperLemma2RHS 3 5 = -2 := by
    rw [paperLemma2RHS, ite_eq_right (by decide : ¬ Even (5 / 3))]
    norm_num
  refine ⟨by decide, by decide, by decide, by decide, by decide, hsum, hpaper, ?_⟩
  rw [hsum, hpaper]
  norm_num

/-- Explicit counterexample comparing `alphaOnePair` and `paperAlphaOne`: for `{3, 5}`, the true
Binet coefficient is `alphaOnePair 3 5 = -(1 / 8)`, while `paperAlphaOne 3 5 = -(3 / 8)`. -/
theorem erratum_coro2_counterexample :
    alphaOnePair 3 5 = -(1 / 8 : ℝ) ∧
      paperAlphaOne 3 5 = -(3 / 8 : ℝ) ∧
      alphaOnePair 3 5 ≠ paperAlphaOne 3 5 := by
  have htrue : alphaOnePair 3 5 = -(1 / 8 : ℝ) := by
    rw [alphaOnePair_eq_nat_div]
    norm_num
  have hpaper : paperAlphaOne 3 5 = -(3 / 8 : ℝ) := by
    rw [paperAlphaOne, ite_eq_right (by decide : ¬ Even (5 / 3))]
    norm_num
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-- Explicit counterexample showing that `paperAlphaOne` does not give the odd-odd subsequence
limits: for `S = {3, 5}`, the even subsequence converges to `3 / 8` and the odd subsequence to
`5 / 8`, rather than `1 / 2 ± paperAlphaOne 3 5` (`1 / 8` and `7 / 8`). -/
theorem erratum_main2_counterexample :
    Tendsto (fun n : ℕ ↦ subtractionSeq ({3, 5} : Finset ℕ) (2 * n)) atTop (nhds (3 / 8 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ subtractionSeq ({3, 5} : Finset ℕ) (2 * n - 1)) atTop
        (nhds (5 / 8 : ℝ)) ∧
      ¬ Tendsto (fun n : ℕ ↦ subtractionSeq ({3, 5} : Finset ℕ) (2 * n)) atTop
        (nhds (1 / 2 + paperAlphaOne 3 5)) ∧
      ¬ Tendsto (fun n : ℕ ↦ subtractionSeq ({3, 5} : Finset ℕ) (2 * n - 1)) atTop
        (nhds (1 / 2 - paperAlphaOne 3 5)) := by
  have hev := tendsto_subtractionSeq_pair_even_of_odd (by decide : 0 < 3) (by decide : 3 < 5)
    (by decide : Nat.Coprime 3 5) (by decide : Odd 3) (by decide : Odd 5)
  have hodd := tendsto_subtractionSeq_pair_two_mul_sub_one_of_odd (by decide : 0 < 3)
    (by decide : 3 < 5) (by decide : Nat.Coprime 3 5) (by decide : Odd 3) (by decide : Odd 5)
  have hα := erratum_coro2_counterexample.1
  have hp := erratum_coro2_counterexample.2.1
  rw [hα] at hev hodd
  norm_num at hev hodd
  refine ⟨hev, hodd, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have hEq := tendsto_nhds_unique hev hbad
    rw [hp] at hEq
    norm_num at hEq
  · have hEq := tendsto_nhds_unique hodd hbad
    rw [hp] at hEq
    norm_num at hEq

/-- Without coprimality `gcd(k, l) = 1`, `Even (k * l)` does not imply convergence: for
`S = {2, 6}`, `Even (2 * 6)` holds while `subtractionSeq {2, 6}` diverges. -/
theorem not_tendsto_pair_two_six :
    Even (2 * 6) ∧ ¬ ∃ L : ℝ, Tendsto (subtractionSeq ({2, 6} : Finset ℕ)) atTop (nhds L) :=
  ⟨⟨6, by ring⟩, not_tendsto_subtractionSeq_pair_of_divGcd_odd (by decide) (by decide)
    (by decide) (by decide)⟩

/-- Without coprimality `gcd(k, l) = 1`, odd pairs need not have convergent even-index
subsequences: for `S = {3, 9}`, the subsequence `n ↦ subtractionSeq {3, 9} (2 * n)` diverges
(its `3m` and `3m + 2` terms converge to `0` and `1` respectively). -/
theorem not_tendsto_pair_even_three_nine :
    Odd 3 ∧ Odd 9 ∧
      ¬ ∃ L : ℝ,
        Tendsto (fun n : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * n)) atTop (nhds L) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨L, hL⟩
  have hstr0 := tendsto_subtractionSeq_pair_even_stride_of_divGcd_odd (r := 0)
    (by decide : 0 < 3) (by decide : 3 < 9) (by decide : 0 < Nat.gcd 3 9)
    (by decide) (by decide)
  have hstr1 := tendsto_subtractionSeq_pair_odd_stride_of_divGcd_odd (r := 1)
    (by decide : 0 < 3) (by decide : 3 < 9) (by decide : 1 < Nat.gcd 3 9)
    (by decide) (by decide)
  have hdiv : Nat.gcd 3 9 = 3 := by decide
  rw [hdiv] at hstr0 hstr1
  have hα : alphaOnePair (3 / 3) (9 / 3) = -(1 / 2 : ℝ) := by
    rw [alphaOnePair_eq_nat_div]
    norm_num
  rw [hα] at hstr0 hstr1
  norm_num at hstr0 hstr1
  have hmul3 : Tendsto (fun m : ℕ ↦ 3 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have hmul3p2 : Tendsto (fun m : ℕ ↦ 3 * m + 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have hsub0 : Tendsto (fun m : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * (3 * m))) atTop
      (nhds L) := hL.comp hmul3
  have hsub1 : Tendsto (fun m : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * (3 * m + 2))) atTop
      (nhds L) := hL.comp hmul3p2
  have heq0 : (fun m : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * (3 * m))) =
      fun m : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * 3 * m + 0) := by
    ext m; congr 1; omega
  have heq1 : (fun m : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * (3 * m + 2))) =
      fun m : ℕ ↦ subtractionSeq ({3, 9} : Finset ℕ) (2 * 3 * m + 3 + 1) := by
    ext m; congr 1; omega
  rw [heq0] at hsub0
  rw [heq1] at hsub1
  have hL0 := tendsto_nhds_unique hsub0 hstr0
  have hL1 := tendsto_nhds_unique hsub1 hstr1
  linarith

/-- Explicit counterexample showing that the sum of complement differences need not equal the sum
of moves: for `S = {1, 5}` (satisfying `IsSubtractionSet S`, `gcdS S = 1`, and `∀ k ∈ S, Odd k`),
`diffSetS {1, 5} = {4, 5}`, so `∑ d ∈ diffSetS {1, 5}, d = 9` whereas
`∑ k ∈ {1, 5}, k = 6`. -/
theorem erratum_general_diff_sum_counterexample :
    IsSubtractionSet ({1, 5} : Finset ℕ) ∧ gcdS ({1, 5} : Finset ℕ) = 1 ∧
      (∀ k ∈ ({1, 5} : Finset ℕ), Odd k) ∧
      ∑ d ∈ diffSetS ({1, 5} : Finset ℕ), (d : ℝ) = 9 ∧
      ∑ k ∈ ({1, 5} : Finset ℕ), (k : ℝ) = 6 ∧
      ∑ d ∈ diffSetS ({1, 5} : Finset ℕ), (d : ℝ) ≠ ∑ k ∈ ({1, 5} : Finset ℕ), (k : ℝ) := by
  have hS : IsSubtractionSet ({1, 5} : Finset ℕ) := isSubtractionSet_pair one_pos (by decide)
  have hodd : ∀ k ∈ ({1, 5} : Finset ℕ), Odd k := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact ⟨0, rfl⟩
    · rw [Finset.mem_singleton.mp hk']
      exact ⟨2, rfl⟩
  have hdiff : diffSetS ({1, 5} : Finset ℕ) = {5, 4} := by
    rw [diffSetS_def hS.nonempty, pair_max' (by decide) hS.nonempty]
    decide
  refine ⟨hS, by decide, hodd, ?_, ?_, ?_⟩
  · rw [hdiff, Finset.sum_pair (by decide)]
    norm_num
  · rw [Finset.sum_pair (by decide)]
    norm_num
  · rw [hdiff, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num

/-- Explicit counterexample for the dynamic `{1, n}` sign discrepancy: no constant `α₁ : ℝ`
satisfies `removeOneOrAllSeq n = α₁ * (1 / 2)^n + 2 / 3` for all `n`, and `X - C (1 / 2 : ℂ)`
does not annihilate `n ↦ (removeOneOrAllSeq n - 2 / 3 : ℂ)`. -/
theorem erratum_dynamic_sign_counterexample :
    (¬ ∃ α₁ : ℝ, ∀ n : ℕ, removeOneOrAllSeq n = α₁ * (1 / 2 : ℝ) ^ n + 2 / 3) ∧
      ¬ (LinearRecurrence.ofMonic (X - C (1 / 2 : ℂ))).IsSolution
        (fun n : ℕ ↦ ((removeOneOrAllSeq n - 2 / 3 : ℝ) : ℂ)) := by
  constructor
  · rintro ⟨α₁, hα⟩
    have h0 := hα 0
    have h1 := hα 1
    rw [removeOneOrAllSeq_zero] at h0
    rw [removeOneOrAllSeq_succ, removeOneOrAllSeq_zero] at h1
    norm_num at h0 h1
    linarith
  · intro hsol
    rw [LinearRecurrence.isSolution_ofMonic_iff (Polynomial.monic_X_sub_C (1 / 2 : ℂ))] at hsol
    have h0 := congrArg (fun f : ℕ → ℂ ↦ f 0) hsol
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, Pi.sub_apply, LinearMap.funLeft_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h0
    rw [show Nat.succ 0 = 0 + 1 from rfl, removeOneOrAllSeq_succ,
      removeOneOrAllSeq_zero] at h0
    norm_num at h0

end Papers.arxiv_2405_19593
