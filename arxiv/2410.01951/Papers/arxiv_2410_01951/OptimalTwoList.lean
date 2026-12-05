module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "List
   Decoding Bounds for Binary Codes with Noiseless Feedback", arXiv:2410.01951 (v1),
   https://arxiv.org/abs/2410.01951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2410_01951.QuadruplePotential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Two-List Decodability of the Spencer-Winkler Feedback Protocol

This module proves that the Spencer-Winkler (`SW`) feedback code achieves `(2, 3 / 7 - ε)`-list
decodability with linear blocklength `n = O_ε(k)`, matching the `ℓ = 2` list-decoding upper bound.
It establishes the conditional unit increment of `posc_t(2) + posc_t(3)` when
`posc_t(3) < posc_t(4)`, derives the three intermediate bounds on `posc_{n-f}(2) + posc_{n-f}(3)`,
proves `posc_n(3) > (3 / 7 - 2ε) n`, lifts this bound to `swFeedbackCode`, and constructs a
counterexample to the unamended Case 5 formula in the paper's quadruple bijection.

## Main declarations

* `Papers.arxiv_2410_01951.posc_one_add_two_swStep_ge`,
  `Papers.arxiv_2410_01951.posc_one_add_two_swTrajectory_ge`: single-round and multi-round lower
  bounds on `posc(2) + posc(3)` whenever `posc(3) < posc(4)`.
* `Papers.arxiv_2410_01951.eqn_x2_add_x3_one_sharp`,
  `Papers.arxiv_2410_01951.eqn_x2_add_x3_one`,
  `Papers.arxiv_2410_01951.eqn_x2_add_x3_two`,
  `Papers.arxiv_2410_01951.eqn_x2_add_x3_three`: intermediate lower bounds on
  `posc_{n-f}(2) + posc_{n-f}(3)` at the first round where `posc(4) > (3 / 7 - 2ε) n`.
* `Papers.arxiv_2410_01951.thm_list2`, `Papers.arxiv_2410_01951.thm_list2_ceil`,
  `Papers.arxiv_2410_01951.thm_list2_playCoinGame`,
  `Papers.arxiv_2410_01951.bobWinsCoinGame_sw_two_list`,
  `Papers.arxiv_2410_01951.isListFeedbackCode_sw_two_list`,
  `Papers.arxiv_2410_01951.isListFeedbackCode_sw_two_list_two_sevenths`: coin-game and
  feedback-code `(2, 3 / 7 - 2ε)`-list decodability (and literal `(2, 2 / 7 - 2ε)` weakening).
* `Papers.arxiv_2410_01951.swTwoListRounds`,
  `Papers.arxiv_2410_01951.isListFeedbackCode_swTwoListRounds`,
  `Papers.arxiv_2410_01951.thm_sw_3_7`: existence of a `(2, 3 / 7 - ε)`-list feedback code with
  linear blocklength `O_ε(k)`.
* `Papers.arxiv_2410_01951.counterexample_unamended_quad_bijection_case5`: genuine-carrier
  counterexample showing failure of the unamended Case 5 bijection rule.

## Source correspondence

* `SW-3.7.tex:23-30, 240-274` → `thm_list2`, `thm_list2_ceil`,
  `thm_list2_playCoinGame`, `bobWinsCoinGame_sw_two_list`, `isListFeedbackCode_sw_two_list`,
  `isListFeedbackCode_sw_two_list_two_sevenths`
* `SW-3.7.tex:246-262` → `eqn_x2_add_x3_one_sharp`, `eqn_x2_add_x3_one`,
  `eqn_x2_add_x3_two`, `eqn_x2_add_x3_three`
* `SW-3.7.tex:264-270` → `posc_one_add_two_swStep_ge`, `posc_one_add_two_swTrajectory_ge`
* `introduction.tex:30-33` → `swTwoListRounds`,
  `isListFeedbackCode_swTwoListRounds`, `thm_sw_3_7`
* `SW-3.7.tex:115, 132` → `counterexample_unamended_quad_bijection_case5`

## Formalization Notes

* `SW-3.7.tex:115, 132` (in the proof of Lemma 4.5, Claim 4.6) asserts that the unamended image
  `(i_1, i_2, i_3, i_4 - 1)` in Case 5 yields paired quadruple movement `1 + 2 = 3`, whereas
  `counterexample_unamended_quad_bijection_case5` exhibits a reachable board with
  `1 / 2 + 3 / 2 < 3`.
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Conditional Increment of `posc(2) + posc(3)` -/

private lemma posc_swTrajectory_mono {K : ℕ} (moveOdd : ℕ → Bool) {t t' : ℕ} (htt' : t ≤ t')
    (i : Fin K) :
    posc (swTrajectory K moveOdd t) i ≤ posc (swTrajectory K moveOdd t') i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  clear htt'
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, swTrajectory_succ, swStep_def]
    exact ih.trans (claim_posc (swTrajectory K moveOdd (t + d))
      (swOddRankedCoins (swTrajectory K moveOdd (t + d))) (moveOdd (t + d)) i).1

/-- In one round of the Spencer-Winkler coin game on `K ≥ 4` coins, if the third smallest coin
position is strictly less than the fourth (`posc pos 2 < posc pos 3`), then the sum of the second
and third smallest coin positions increases by at least `1`. -/
theorem posc_one_add_two_swStep_ge {K : ℕ} (hK : 4 ≤ K) (pos : Fin K → ℕ) (moveOdd : Bool)
    (hlt : posc pos ⟨2, by omega⟩ < posc pos ⟨3, by omega⟩) :
    posc pos ⟨1, by omega⟩ + posc pos ⟨2, by omega⟩ + 1 ≤
      posc (swStep pos moveOdd) ⟨1, by omega⟩ + posc (swStep pos moveOdd) ⟨2, by omega⟩ := by
  set pos' := swStep pos moveOdd
  set i0 : Fin K := ⟨0, by omega⟩; set i1 : Fin K := ⟨1, by omega⟩
  set i2 : Fin K := ⟨2, by omega⟩; set i3 : Fin K := ⟨3, by omega⟩
  have h1_le : posc pos i1 ≤ posc pos' i1 := by
    simpa [pos', swStep_def] using (claim_posc pos (swOddRankedCoins pos) moveOdd i1).1
  have h2_le : posc pos i2 ≤ posc pos' i2 := by
    simpa [pos', swStep_def] using (claim_posc pos (swOddRankedCoins pos) moveOdd i2).1
  by_contra! hnot
  have h1'_le : posc pos' i1 ≤ posc pos i1 := by omega
  have h2'_le : posc pos' i2 ≤ posc pos i2 := by omega
  cases moveOdd with
  | true =>
    have hcard := (posc_le_iff_lt_card_filter pos' i2 (posc pos i2)).mp h2'_le
    have hsub : (univ.filter fun x : Fin K ↦ pos' x ≤ posc pos i2) ⊆
        ({coinAt pos i0, coinAt pos i1} : Finset (Fin K)) := by
      intro x hx; rw [mem_filter] at hx
      set j := (coinAt pos).symm x
      have hxj : coinAt pos j = x := Equiv.apply_symm_apply (coinAt pos) x
      have hs := hx.2; change swStep pos true x ≤ posc pos i2 at hs
      rw [← hxj, swStep_coinAt_true] at hs
      have hcases : j = i0 ∨ j = i1 ∨ j = i2 ∨ 3 ≤ j.val := by
        simp only [Fin.ext_iff, i0, i1, i2]; omega
      rcases hcases with hj0 | hj1 | hj2 | hj3
      · simp [← hxj, hj0]
      · simp [← hxj, hj1]
      · have he2 : Even i2.val := by simp [i2]
        simp [hj2, he2] at hs
      · have := posc_monotone pos (Fin.le_def.mpr (by simpa [i3] using hj3) : i3 ≤ j); omega
    have hle : #{x : Fin K | pos' x ≤ posc pos i2} ≤ 2 :=
      (card_le_card hsub).trans (by simpa using card_insert_le (coinAt pos i0) {coinAt pos i1})
    change 2 < #{x : Fin K | pos' x ≤ posc pos i2} at hcard; omega
  | false =>
    by_cases h12 : posc pos i1 < posc pos i2
    · have hcard := (posc_le_iff_lt_card_filter pos' i1 (posc pos i1)).mp h1'_le
      have hsub : (univ.filter fun x : Fin K ↦ pos' x ≤ posc pos i1) ⊆
          ({coinAt pos i0} : Finset (Fin K)) := by
        intro x hx; rw [mem_filter] at hx
        set j := (coinAt pos).symm x
        have hxj : coinAt pos j = x := Equiv.apply_symm_apply (coinAt pos) x
        have hs := hx.2; change swStep pos false x ≤ posc pos i1 at hs
        rw [← hxj, swStep_coinAt_false] at hs
        have hcases : j = i0 ∨ j = i1 ∨ 2 ≤ j.val := by
          simp only [Fin.ext_iff, i0, i1]; omega
        rcases hcases with hj0 | hj1 | hj2
        · simp [← hxj, hj0]
        · have ho1 : ¬ Even i1.val := by simp [i1]
          simp [hj1, ho1] at hs
        · have := posc_monotone pos (Fin.le_def.mpr (by simpa [i2] using hj2) : i2 ≤ j); omega
      have hle : #{x : Fin K | pos' x ≤ posc pos i1} ≤ 1 := (card_le_card hsub).trans (by simp)
      change 1 < #{x : Fin K | pos' x ≤ posc pos i1} at hcard; omega
    · have h12_eq : posc pos i1 = posc pos i2 :=
        le_antisymm (posc_monotone pos (Fin.mk_le_mk.mpr (by omega))) (not_lt.mp h12)
      have hcard := (posc_le_iff_lt_card_filter pos' i2 (posc pos i2)).mp h2'_le
      have hsub : (univ.filter fun x : Fin K ↦ pos' x ≤ posc pos i2) ⊆
          ({coinAt pos i0, coinAt pos i2} : Finset (Fin K)) := by
        intro x hx; rw [mem_filter] at hx
        set j := (coinAt pos).symm x
        have hxj : coinAt pos j = x := Equiv.apply_symm_apply (coinAt pos) x
        have hs := hx.2; change swStep pos false x ≤ posc pos i2 at hs
        rw [← hxj, swStep_coinAt_false] at hs
        have hcases : j = i0 ∨ j = i1 ∨ j = i2 ∨ 3 ≤ j.val := by
          simp only [Fin.ext_iff, i0, i1, i2]; omega
        rcases hcases with hj0 | hj1 | hj2 | hj3
        · simp [← hxj, hj0]
        · have ho1 : ¬ Even i1.val := by simp [i1]
          simp [hj1, ho1, h12_eq] at hs
        · simp [← hxj, hj2]
        · have := posc_monotone pos (Fin.le_def.mpr (by simpa [i3] using hj3) : i3 ≤ j); omega
      have hle : #{x : Fin K | pos' x ≤ posc pos i2} ≤ 2 :=
        (card_le_card hsub).trans (by simpa using card_insert_le (coinAt pos i0) {coinAt pos i2})
      change 2 < #{x : Fin K | pos' x ≤ posc pos i2} at hcard; omega

/-- Multi-round accumulation of `posc_one_add_two_swStep_ge`: if `posc_s(3) < posc_s(4)` holds
for all `s` in `[t₀, t₀ + f)`, then `posc(2) + posc(3)` increases by at least `f` from round `t₀`
to round `t₀ + f`. -/
theorem posc_one_add_two_swTrajectory_ge {K : ℕ} (hK : 4 ≤ K) (moveOdd : ℕ → Bool) (t₀ f : ℕ)
    (hlt : ∀ s, t₀ ≤ s → s < t₀ + f →
      posc (swTrajectory K moveOdd s) ⟨2, by omega⟩ <
        posc (swTrajectory K moveOdd s) ⟨3, by omega⟩) :
    posc (swTrajectory K moveOdd t₀) ⟨1, by omega⟩ +
        posc (swTrajectory K moveOdd t₀) ⟨2, by omega⟩ + f ≤
      posc (swTrajectory K moveOdd (t₀ + f)) ⟨1, by omega⟩ +
        posc (swTrajectory K moveOdd (t₀ + f)) ⟨2, by omega⟩ := by
  induction f with
  | zero => simp
  | succ f ih =>
    have ih' := ih (fun s hs1 hs2 ↦ hlt s hs1 (by omega))
    have hstep := posc_one_add_two_swStep_ge hK (swTrajectory K moveOdd (t₀ + f))
      (moveOdd (t₀ + f)) (hlt (t₀ + f) (by omega) (by omega))
    rw [show t₀ + (f + 1) = (t₀ + f) + 1 by omega, swTrajectory_succ]
    omega

/-! ### Section 2: Intermediate Bounds on `posc_{n-f}(2) + posc_{n-f}(3)` -/

private lemma one_le_third_eps_mul_n {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε)
    (hε_le : ε ≤ 3 / 14) (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) :
    1 ≤ (1 / 3 : ℝ) * ε * (n : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε_sq : ε ^ 2 ≤ (3 / 14 : ℝ) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hn hε.le
  have hpow : ε * (24 * (k : ℝ) / ε ^ 3) = 24 * (k : ℝ) / ε ^ 2 := by field_simp
  have h48 : (48 : ℝ) ≤ 24 * (k : ℝ) / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- Sharp gap-based lower bound on `posc_{n-f}(2) + posc_{n-f}(3)` obtained directly from
`lem_x2_sub_x1` when `posc_{n-f}(4) ≥ (3 / 7 - 2ε) n`. -/
theorem eqn_x2_add_x3_one_sharp {k n f : ℕ} {ε : ℝ} (hk : 2 ≤ k) (moveOdd : ℕ → Bool) :
    let p := swTrajectory (2 ^ k) moveOdd (n - f)
    let R : ℝ := (3 / 7 - 2 * ε) * (n : ℝ)
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    R ≤ (posc p ⟨3, by omega⟩ : ℝ) →
      6 / 7 * (n : ℝ) - (R - (posc p ⟨0, by omega⟩ : ℝ)) - 4 * ε * (n : ℝ) - 1 ≤
        (posc p ⟨1, by omega⟩ : ℝ) + (posc p ⟨2, by omega⟩ : ℝ) := by
  intro p R h4 hR
  have hgap : (posc p ⟨3, by omega⟩ : ℝ) - (posc p ⟨2, by omega⟩ : ℝ) ≤
      (posc p ⟨1, by omega⟩ : ℝ) - (posc p ⟨0, by omega⟩ : ℝ) + 1 := by
    exact_mod_cast lem_x2_sub_x1 h4 moveOdd (n - f)
  dsimp only [R] at *
  linarith

/-- Gap-based lower bound on `posc_{n-f}(2) + posc_{n-f}(3)` with `- 5εn` error term when
`posc_{n-f}(4) ≥ (3 / 7 - 2ε) n` and `ε ≤ 3 / 14`. -/
theorem eqn_x2_add_x3_one {k n f : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hε_le : ε ≤ 3 / 14)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (moveOdd : ℕ → Bool) :
    let p := swTrajectory (2 ^ k) moveOdd (n - f)
    let R : ℝ := (3 / 7 - 2 * ε) * (n : ℝ)
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    let p0_gap : ℝ := R - (posc p ⟨0, by omega⟩ : ℝ)
    R ≤ (posc p ⟨3, by omega⟩ : ℝ) →
      6 / 7 * (n : ℝ) - p0_gap - 5 * ε * (n : ℝ) ≤
        (posc p ⟨1, by omega⟩ : ℝ) + (posc p ⟨2, by omega⟩ : ℝ) := by
  intro p R h4 p0_gap hR
  have hsharp := eqn_x2_add_x3_one_sharp (f := f) (ε := ε) hk moveOdd hR
  have h1 := one_le_third_eps_mul_n hk hε hε_le hn
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  dsimp only [p, R, p0_gap] at *
  linarith

/-- Potential-based lower bound on `posc_{n-f}(2) + posc_{n-f}(3)` obtained from
`lem_quadruple_sharp` at round `n - f` when `posc_{n-f}(4) ≤ (3 / 7 - 2ε) n + 1` and
`0 < ε ≤ 3 / 14`, matching Equation (4) without `- 1` slack loss. -/
theorem eqn_x2_add_x3_two {k n f : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hε_le : ε ≤ 3 / 14)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (hf : f ≤ n) (moveOdd : ℕ → Bool) :
    let p := swTrajectory (2 ^ k) moveOdd (n - f)
    let R : ℝ := (3 / 7 - 2 * ε) * (n : ℝ)
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    let p0_gap : ℝ := R - (posc p ⟨0, by omega⟩ : ℝ)
    (posc p ⟨3, by omega⟩ : ℝ) ≤ R + 1 →
      6 / 7 * (n : ℝ) - 3 / 2 * (f : ℝ) + p0_gap / 2 - 2 * ε * (n : ℝ) ≤
        (posc p ⟨1, by omega⟩ : ℝ) + (posc p ⟨2, by omega⟩ : ℝ) := by
  intro p R h4 p0_gap hR
  have hq := lem_quadruple_sharp hk hε hε_le hn moveOdd (Nat.sub_le n f)
  change 3 * ((n - f : ℕ) : ℝ) / 2 - 4 * ε * (n : ℝ) ≤
      (posc p ⟨0, by omega⟩ : ℝ) / 2 + (posc p ⟨1, by omega⟩ : ℝ) +
        (posc p ⟨2, by omega⟩ : ℝ) + (posc p ⟨3, by omega⟩ : ℝ) at hq
  rw [Nat.cast_sub hf] at hq
  have h1 := one_le_third_eps_mul_n hk hε hε_le hn
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  dsimp only [R, p0_gap] at *
  linarith

/-- Convex combination (`1 / 3` and `2 / 3`) cancelling `p0_gap` to yield
`posc_{n-f}(2) + posc_{n-f}(3) ≥ 6 / 7 n - f - 3εn`. -/
theorem eqn_x2_add_x3_three {k n f : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hε_le : ε ≤ 3 / 14)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (hf : f ≤ n) (moveOdd : ℕ → Bool) :
    let p := swTrajectory (2 ^ k) moveOdd (n - f)
    let R : ℝ := (3 / 7 - 2 * ε) * (n : ℝ)
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    R ≤ (posc p ⟨3, by omega⟩ : ℝ) →
      (posc p ⟨3, by omega⟩ : ℝ) ≤ R + 1 →
        6 / 7 * (n : ℝ) - (f : ℝ) - 3 * ε * (n : ℝ) ≤
          (posc p ⟨1, by omega⟩ : ℝ) + (posc p ⟨2, by omega⟩ : ℝ) := by
  intro p R h4 hR_ge hR_le
  have h1 := eqn_x2_add_x3_one_sharp (f := f) (ε := ε) hk moveOdd hR_ge
  have h2 := eqn_x2_add_x3_two hk hε hε_le hn hf moveOdd hR_le
  have hthird := one_le_third_eps_mul_n hk hε hε_le hn
  linarith

/-! ### Section 3: Two-List Decodability of the Spencer-Winkler Protocol -/

/-- After `n ≥ 24k / ε^3` rounds of the Spencer-Winkler coin game on `2^k` coins (`2 ≤ k`), the
third smallest coin position satisfies `posc_n(3) > (3 / 7 - 2ε) n`. -/
theorem thm_list2 {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hn1 : 1 ≤ n)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (moveOdd : ℕ → Bool) :
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    (3 / 7 - 2 * ε) * (n : ℝ) < (posc (swTrajectory (2 ^ k) moveOdd n) ⟨2, by omega⟩ : ℝ) := by
  intro h4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  by_cases hε_le : ε ≤ 3 / 14
  · let R : ℝ := (3 / 7 - 2 * ε) * (n : ℝ)
    have hR_nonneg : 0 ≤ R := mul_nonneg (by linarith) hn_pos.le
    have hR_lt_n : R < (posc (swTrajectory (2 ^ k) moveOdd n) ⟨3, by omega⟩ : ℝ) := by
      have hq := lem_quadruple hk hε hn moveOdd le_rfl; dsimp only at hq
      have hmono (a : ℕ) (ha : a ≤ 3) :
          (posc (swTrajectory (2 ^ k) moveOdd n) ⟨a, by omega⟩ : ℝ) ≤
            (posc (swTrajectory (2 ^ k) moveOdd n) ⟨3, by omega⟩ : ℝ) :=
        Nat.cast_le.mpr (posc_monotone _ (Fin.mk_le_mk.mpr ha))
      have h03 := hmono 0 (by omega)
      have h13 := hmono 1 (by omega)
      have h23 := hmono 2 (by omega)
      have hεn : 0 < ε * (n : ℝ) := mul_pos hε hn_pos
      dsimp only [R]; linarith
    classical
    let P : ℕ → Prop := fun t ↦
      t ≤ n ∧ R < (posc (swTrajectory (2 ^ k) moveOdd t) ⟨3, by omega⟩ : ℝ)
    have hex : ∃ t, P t := ⟨n, le_rfl, hR_lt_n⟩
    let t₀ := Nat.find hex
    obtain ⟨ht₀_le, ht₀_gt⟩ := Nat.find_spec hex
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra! ht0
      have h0 : posc (swTrajectory (2 ^ k) moveOdd t₀) ⟨3, by omega⟩ = 0 := by
        rw [show t₀ = 0 by omega, swTrajectory_zero, posc_initPos]
      rw [h0, Nat.cast_zero] at ht₀_gt; linarith
    have ht₀_prev_le :
        (posc (swTrajectory (2 ^ k) moveOdd (t₀ - 1)) ⟨3, by omega⟩ : ℝ) ≤ R := by
      have hmin := Nat.find_min hex (show t₀ - 1 < t₀ by omega)
      by_contra! hgt; exact hmin ⟨by omega, hgt⟩
    have ht₀_le_add1 :
        (posc (swTrajectory (2 ^ k) moveOdd t₀) ⟨3, by omega⟩ : ℝ) ≤ R + 1 := by
      have hsucc : swTrajectory (2 ^ k) moveOdd t₀ =
          swStep (swTrajectory (2 ^ k) moveOdd (t₀ - 1)) (moveOdd (t₀ - 1)) := by
        conv_lhs => rw [show t₀ = (t₀ - 1) + 1 by omega, swTrajectory_succ]
      rw [hsucc, swStep_def]
      have hc : (posc (stepPos (swTrajectory (2 ^ k) moveOdd (t₀ - 1))
          (swOddRankedCoins (swTrajectory (2 ^ k) moveOdd (t₀ - 1)))
          (moveOdd (t₀ - 1))) ⟨3, by omega⟩ : ℝ) ≤
          (posc (swTrajectory (2 ^ k) moveOdd (t₀ - 1)) ⟨3, by omega⟩ : ℝ) + 1 := by
        exact_mod_cast (claim_posc (swTrajectory (2 ^ k) moveOdd (t₀ - 1))
          (swOddRankedCoins (swTrajectory (2 ^ k) moveOdd (t₀ - 1))) (moveOdd (t₀ - 1))
          ⟨3, by omega⟩).2
      linarith
    let f : ℕ := n - t₀
    have hnf : n - f = t₀ := Nat.sub_sub_self ht₀_le
    have htf : t₀ + f = n := Nat.add_sub_of_le ht₀_le
    have hsum_t0 := eqn_x2_add_x3_three hk hε hε_le hn (Nat.sub_le n t₀) moveOdd
      (by change R ≤ _; rw [hnf]; exact ht₀_gt.le)
      (by change _ ≤ R + 1; rw [hnf]; exact ht₀_le_add1)
    rw [hnf] at hsum_t0
    by_contra! hnot
    have hstep_lt : ∀ s, t₀ ≤ s → s < t₀ + f →
        posc (swTrajectory (2 ^ k) moveOdd s) ⟨2, by omega⟩ <
          posc (swTrajectory (2 ^ k) moveOdd s) ⟨3, by omega⟩ := by
      intro s hs1 hs2
      have h2_le : (posc (swTrajectory (2 ^ k) moveOdd s) ⟨2, by omega⟩ : ℝ) ≤ R :=
        (Nat.cast_le.mpr (posc_swTrajectory_mono moveOdd (by omega) ⟨2, by omega⟩)).trans hnot
      have h3_gt : R < (posc (swTrajectory (2 ^ k) moveOdd s) ⟨3, by omega⟩ : ℝ) :=
        ht₀_gt.trans_le (Nat.cast_le.mpr (posc_swTrajectory_mono moveOdd hs1 ⟨3, by omega⟩))
      exact_mod_cast h2_le.trans_lt h3_gt
    have hacc := posc_one_add_two_swTrajectory_ge h4 moveOdd t₀ f hstep_lt
    rw [htf] at hacc
    have hacc_real :
        (posc (swTrajectory (2 ^ k) moveOdd t₀) ⟨1, by omega⟩ : ℝ) +
            (posc (swTrajectory (2 ^ k) moveOdd t₀) ⟨2, by omega⟩ : ℝ) + (f : ℝ) ≤
          (posc (swTrajectory (2 ^ k) moveOdd n) ⟨1, by omega⟩ : ℝ) +
            (posc (swTrajectory (2 ^ k) moveOdd n) ⟨2, by omega⟩ : ℝ) := by
      exact_mod_cast hacc
    have h12 : (posc (swTrajectory (2 ^ k) moveOdd n) ⟨1, by omega⟩ : ℝ) ≤
        (posc (swTrajectory (2 ^ k) moveOdd n) ⟨2, by omega⟩ : ℝ) :=
      Nat.cast_le.mpr (posc_monotone _ (Fin.mk_le_mk.mpr (by omega)))
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε hn_pos
    linarith
  · push Not at hε_le
    have hneg : (3 / 7 - 2 * ε) * (n : ℝ) < 0 := mul_neg_of_neg_of_pos (by linarith) hn_pos
    have hnonneg : (0 : ℝ) ≤ (posc (swTrajectory (2 ^ k) moveOdd n) ⟨2, by omega⟩ : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- Specialization of `thm_list2` at `n = ⌈24k / ε^3⌉₊`. -/
theorem thm_list2_ceil {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (moveOdd : ℕ → Bool) :
    let n := ⌈24 * (k : ℝ) / ε ^ 3⌉₊
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    (3 / 7 - 2 * ε) * (n : ℝ) < (posc (swTrajectory (2 ^ k) moveOdd n) ⟨2, by omega⟩ : ℝ) := by
  intro n h4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact thm_list2 hk hε (Nat.ceil_pos.mpr (by positivity)) (Nat.le_ceil _) moveOdd

/-- Formulation of `thm_list2` along `playCoinGame (swBobStrategy (2 ^ k) n) choices
(Fin.last n)`. -/
theorem thm_list2_playCoinGame {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hn1 : 1 ≤ n)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (choices : Fin n → Bool) :
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    (3 / 7 - 2 * ε) * (n : ℝ) <
      (posc (playCoinGame (swBobStrategy (2 ^ k) n) choices (Fin.last n))
        ⟨2, by omega⟩ : ℝ) := by
  intro h4
  rw [playCoinGame_swBobStrategy]
  exact thm_list2 hk hε hn1 hn _

/-- Bob wins the `(2, 3 / 7 - 2ε; 2^k, ⌈24k / ε^3⌉₊)` Spencer-Winkler coin game for every
`k : ℕ` (including `k = 0, 1`, where `2 ^ k ≤ 2`). -/
theorem bobWinsCoinGame_sw_two_list (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    BobWinsCoinGame 2 (3 / 7 - 2 * ε) (swBobStrategy (2 ^ k) ⌈24 * (k : ℝ) / ε ^ 3⌉₊) := by
  rw [bobWinsCoinGame_def]
  intro choices
  by_cases hk : 2 ≤ k
  · have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    rw [bobWinsAtEnd_iff_lt_posc (by omega : 2 < 2 ^ k)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact thm_list2_playCoinGame hk hε (Nat.ceil_pos.mpr (by positivity)) (Nat.le_ceil _) choices
  · rw [bobWinsAtEnd_def]
    have hle : 2 ^ k ≤ 2 := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> decide
    exact (card_filter_le _ _).trans (by simpa using hle)

/-- For every `ε > 0`, the Spencer-Winkler feedback code with blocklength `⌈24k / ε^3⌉₊` is
`(2, 3 / 7 - 2ε)`-list decodable. -/
theorem isListFeedbackCode_sw_two_list {ε : ℝ} (hε : 0 < ε) :
    IsListFeedbackCode 2 (3 / 7 - 2 * ε)
      (swFeedbackCode 2 (fun k ↦ ⌈24 * (k : ℝ) / ε ^ 3⌉₊)) := by
  rw [isListFeedbackCode_iff]
  intro k
  rw [isListDecodableProtocol_swFeedbackCode_iff]
  exact bobWinsCoinGame_sw_two_list k hε

/-- Literal `(2, 2 / 7 - 2ε)` weakening via radius monotonicity. -/
theorem isListFeedbackCode_sw_two_list_two_sevenths {ε : ℝ} (hε : 0 < ε) :
    IsListFeedbackCode 2 (2 / 7 - 2 * ε)
      (swFeedbackCode 2 (fun k ↦ ⌈24 * (k : ℝ) / ε ^ 3⌉₊)) := by
  rw [isListFeedbackCode_iff]
  intro k
  exact (isListFeedbackCode_iff.mp (isListFeedbackCode_sw_two_list hε) k).mono_radius
    (by linarith)

/-! ### Section 4: Optimal `(2, 3 / 7 - ε)`-List Feedback Code with Linear Blocklength -/

/-- Blocklength schedule `⌈24k / (ε / 2)^3⌉₊` giving a `(2, 3 / 7 - ε)`-list decodable
Spencer-Winkler feedback code. -/
noncomputable def swTwoListRounds (ε : ℝ) (k : ℕ) : ℕ :=
  ⌈24 * (k : ℝ) / (ε / 2) ^ 3⌉₊

/-- Definitional unfolding of `swTwoListRounds`. -/
theorem swTwoListRounds_def (ε : ℝ) (k : ℕ) :
    swTwoListRounds ε k = ⌈24 * (k : ℝ) / (ε / 2) ^ 3⌉₊ := by rfl

@[simp]
theorem swTwoListRounds_zero (ε : ℝ) : swTwoListRounds ε 0 = 0 := by
  simp [swTwoListRounds]

/-- For every `ε > 0`, `swFeedbackCode 2 (swTwoListRounds ε)` is `(2, 3 / 7 - ε)`-list
decodable. -/
theorem isListFeedbackCode_swTwoListRounds {ε : ℝ} (hε : 0 < ε) :
    IsListFeedbackCode 2 (3 / 7 - ε) (swFeedbackCode 2 (swTwoListRounds ε)) := by
  rw [isListFeedbackCode_iff]
  intro k
  rw [isListDecodableProtocol_swFeedbackCode_iff, swTwoListRounds_def]
  have h := bobWinsCoinGame_sw_two_list k (half_pos hε)
  rwa [show (3 / 7 - 2 * (ε / 2) : ℝ) = 3 / 7 - ε by ring] at h

/-- For every `ε > 0`, there exists a `(2, 3 / 7 - ε)`-list feedback code whose blocklength is
linearly bounded in `k` (`n(k) ≤ M * k` for some constant `M > 0`). -/
theorem thm_sw_3_7 {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : FeedbackCode) (M : ℝ), 0 < M ∧ IsListFeedbackCode 2 (3 / 7 - ε) C ∧
      ∀ k : ℕ, ((C.protocol k).rounds : ℝ) ≤ M * (k : ℝ) := by
  refine ⟨swFeedbackCode 2 (swTwoListRounds ε), 24 / (ε / 2) ^ 3 + 1, by positivity,
    isListFeedbackCode_swTwoListRounds hε, fun k ↦ ?_⟩
  rw [swFeedbackCode_rounds]
  cases k with
  | zero => simp
  | succ k =>
    rw [swTwoListRounds_def]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hlt := Nat.ceil_lt_add_one (a := 24 * ((k + 1 : ℕ) : ℝ) / (ε / 2) ^ 3) (by positivity)
    have hle : 24 * ((k + 1 : ℕ) : ℝ) / (ε / 2) ^ 3 + 1 ≤
        (24 / (ε / 2) ^ 3 + 1) * ((k + 1 : ℕ) : ℝ) := by
      have : 24 * ((k + 1 : ℕ) : ℝ) / (ε / 2) ^ 3 + 1 =
          (24 / (ε / 2) ^ 3) * ((k + 1 : ℕ) : ℝ) + 1 := by ring
      linarith
    exact hlt.le.trans hle

/-! ### Section 5: Counterexample to the Unamended Bijection Rule -/

private lemma card_filter_swStep_false (pos : Fin 8 → ℕ) (f : Fin 8 → ℕ)
    (hf : ∀ i, swStep pos false (coinAt pos i) = f i) (v : ℕ) :
    #{x : Fin 8 | swStep pos false x ≤ v} = #{i : Fin 8 | f i ≤ v} := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    ⟨fun ⟨x, hx⟩ ↦ ⟨(coinAt pos).symm x, by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rwa [← hf, Equiv.apply_symm_apply]⟩,
     fun ⟨i, hi⟩ ↦ ⟨coinAt pos i, by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; rwa [hf]⟩,
     fun ⟨x, _⟩ ↦ by simp, fun ⟨i, _⟩ ↦ by simp⟩

private lemma posc_swTrajectory_false_two (j : Fin 8) :
    posc (swTrajectory 8 (fun _ ↦ false) 2) j =
      if j.val < 2 then 0 else if j.val < 6 then 1 else 2 := by
  let pos₀ := swTrajectory 8 (fun _ ↦ false) 0
  let pos₁ := swTrajectory 8 (fun _ ↦ false) 1
  let pos₂ := swTrajectory 8 (fun _ ↦ false) 2
  have hstep1 : pos₁ = swStep pos₀ false := swTrajectory_succ 8 (fun _ ↦ false) 0
  have hstep2 : pos₂ = swStep pos₁ false := swTrajectory_succ 8 (fun _ ↦ false) 1
  have h1_eval : ∀ i : Fin 8,
      swStep pos₀ false (coinAt pos₀ i) = if ¬ Even i.val then 1 else 0 := fun i ↦ by
    rw [swStep_coinAt_false, show posc pos₀ i = 0 from by
      change posc (swTrajectory 8 (fun _ ↦ false) 0) i = 0
      rw [swTrajectory_zero, posc_initPos], Nat.zero_add]
  have hcard1 (v : ℕ) : #{x : Fin 8 | pos₁ x ≤ v} =
      #{i : Fin 8 | (if ¬ Even i.val then 1 else 0) ≤ v} := by
    rw [hstep1]; exact card_filter_swStep_false pos₀ _ h1_eval v
  have hpos1 : ∀ i : Fin 8, posc pos₁ i = if i.val < 4 then 0 else 1 := fun i ↦ by
    have h0 : posc pos₁ i ≤ 0 ↔ i.val < 4 := by
      rw [posc_le_iff_lt_card_filter, hcard1 0,
        show #{i : Fin 8 | (if ¬ Even i.val then 1 else 0) ≤ 0} = 4 from by decide]
    have h1 : posc pos₁ i ≤ 1 ↔ i.val < 8 := by
      rw [posc_le_iff_lt_card_filter, hcard1 1,
        show #{i : Fin 8 | (if ¬ Even i.val then 1 else 0) ≤ 1} = 8 from by decide]
    have := i.isLt; split_ifs <;> omega
  have h2_eval : ∀ i : Fin 8, swStep pos₁ false (coinAt pos₁ i) =
      (if i.val < 4 then 0 else 1) + (if ¬ Even i.val then 1 else 0) := fun i ↦ by
    rw [swStep_coinAt_false, hpos1 i]
  have hcard2 (v : ℕ) : #{x : Fin 8 | pos₂ x ≤ v} =
      #{i : Fin 8 | (if i.val < 4 then 0 else 1) + (if ¬ Even i.val then 1 else 0) ≤ v} := by
    rw [hstep2]; exact card_filter_swStep_false pos₁ _ h2_eval v
  have hle0 : posc pos₂ j ≤ 0 ↔ j.val < 2 := by
    rw [posc_le_iff_lt_card_filter, hcard2 0,
      show #{i : Fin 8 | (if i.val < 4 then 0 else 1) +
        (if ¬ Even i.val then 1 else 0) ≤ 0} = 2 from by decide]
  have hle1 : posc pos₂ j ≤ 1 ↔ j.val < 6 := by
    rw [posc_le_iff_lt_card_filter, hcard2 1,
      show #{i : Fin 8 | (if i.val < 4 then 0 else 1) +
        (if ¬ Even i.val then 1 else 0) ≤ 1} = 6 from by decide]
  have hle2 : posc pos₂ j ≤ 2 ↔ j.val < 8 := by
    rw [posc_le_iff_lt_card_filter, hcard2 2,
      show #{i : Fin 8 | (if i.val < 4 then 0 else 1) +
        (if ¬ Even i.val then 1 else 0) ≤ 2} = 8 from by decide]
  have hj8 : j.val < 8 := j.isLt
  change posc pos₂ j = if j.val < 2 then 0 else if j.val < 6 then 1 else 2
  split_ifs <;> omega

private lemma quadPos_swStep_false_sorted {K : ℕ} (pos : Fin K → ℕ)
    (Q : {q : Fin 4 → Fin K // StrictMono q}) {b₀ b₁ b₂ b₃ : ℕ}
    (hb0 : swStep pos false (coinAt pos (Q.1 0)) = b₀)
    (hb1 : swStep pos false (coinAt pos (Q.1 1)) = b₁)
    (hb2 : swStep pos false (coinAt pos (Q.1 2)) = b₂)
    (hb3 : swStep pos false (coinAt pos (Q.1 3)) = b₃)
    (h01 : b₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ b₃) :
    quadPos (swStep pos false) (quadTupleAt pos Q) =
      (b₀ : ℝ) / 2 + (b₁ : ℝ) + (b₂ : ℝ) + (b₃ : ℝ) := by
  have hQ : (quadTupleAt pos Q).1 =
      {coinAt pos (Q.1 0), coinAt pos (Q.1 1), coinAt pos (Q.1 2), coinAt pos (Q.1 3)} := by
    ext x
    simp only [quadTupleAt_def, mem_image, mem_univ, true_and, Function.comp_apply,
      mem_insert, mem_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ by subst hr; fin_cases r <;> simp, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩;
      exact ⟨3, rfl⟩]
  have hpos := quadPos_eq_weighted_sorted (swStep pos false) (quadTupleAt pos Q)
    (x₀ := coinAt pos (Q.1 0)) (x₁ := coinAt pos (Q.1 1))
    (x₂ := coinAt pos (Q.1 2)) (x₃ := coinAt pos (Q.1 3))
    hQ (by omega) (by omega) (by omega)
  rw [hpos, hb0, hb1, hb2, hb3]

/-- Genuine-carrier counterexample showing that the unamended pairing `(i₁, i₂, i₃, i₄) ↦
(i₁, i₂, i₃, i₄ - 1)` when only the first coin `i₁` moves yields paired quadruple displacement
`1 / 2 + 3 / 2 < 3` on a reachable `8`-coin board after `2` rounds, whereas `quadInvolution`
restores paired displacement `≥ 3`. -/
theorem counterexample_unamended_quad_bijection_case5 :
    let pos := swTrajectory 8 (fun _ ↦ false) 2
    let I : {q : Fin 4 → Fin 8 // StrictMono q} := ⟨![1, 2, 4, 6], by decide⟩
    let J_unamended : {q : Fin 4 → Fin 8 // StrictMono q} := ⟨![1, 2, 4, 5], by decide⟩
    quadStepMove pos false I = 1 / 2 ∧
      quadStepMove pos false J_unamended = 3 / 2 ∧
      quadStepMove pos false I + quadStepMove pos false J_unamended < 3 ∧
      3 ≤ quadStepMove pos false I + quadStepMove pos false (quadInvolution false I) := by
  intro pos I J_unamended
  have hp1 : posc pos 1 = 0 := by simpa [pos] using posc_swTrajectory_false_two 1
  have hp2 : posc pos 2 = 1 := by simpa [pos] using posc_swTrajectory_false_two 2
  have hp4 : posc pos 4 = 1 := by simpa [pos] using posc_swTrajectory_false_two 4
  have hp5 : posc pos 5 = 1 := by simpa [pos] using posc_swTrajectory_false_two 5
  have hp6 : posc pos 6 = 2 := by simpa [pos] using posc_swTrajectory_false_two 6
  have hI_before : quadPos pos (quadTupleAt pos I) = 4 := by
    rw [quadPos_quadTupleAt]
    change (posc pos 1 : ℝ) / 2 + (posc pos 2 : ℝ) + (posc pos 4 : ℝ) + (posc pos 6 : ℝ) = 4
    rw [hp1, hp2, hp4, hp6]; norm_num
  have hJ_before : quadPos pos (quadTupleAt pos J_unamended) = 3 := by
    rw [quadPos_quadTupleAt]
    change (posc pos 1 : ℝ) / 2 + (posc pos 2 : ℝ) + (posc pos 4 : ℝ) + (posc pos 5 : ℝ) = 3
    rw [hp1, hp2, hp4, hp5]; norm_num
  have hI_after : quadPos (swStep pos false) (quadTupleAt pos I) = 9 / 2 := by
    have hpos := quadPos_swStep_false_sorted pos I
      (b₀ := 1) (b₁ := 1) (b₂ := 1) (b₃ := 2)
      (by change swStep pos false (coinAt pos 1) = 1; rw [swStep_coinAt_false, hp1]; decide)
      (by change swStep pos false (coinAt pos 2) = 1; rw [swStep_coinAt_false, hp2]; decide)
      (by change swStep pos false (coinAt pos 4) = 1; rw [swStep_coinAt_false, hp4]; decide)
      (by change swStep pos false (coinAt pos 6) = 2; rw [swStep_coinAt_false, hp6]; decide)
      (by omega) (by omega) (by omega)
    rw [hpos]; norm_num
  have hJ_after : quadPos (swStep pos false) (quadTupleAt pos J_unamended) = 9 / 2 := by
    have hpos := quadPos_swStep_false_sorted pos J_unamended
      (b₀ := 1) (b₁ := 1) (b₂ := 1) (b₃ := 2)
      (by change swStep pos false (coinAt pos 1) = 1; rw [swStep_coinAt_false, hp1]; decide)
      (by change swStep pos false (coinAt pos 2) = 1; rw [swStep_coinAt_false, hp2]; decide)
      (by change swStep pos false (coinAt pos 4) = 1; rw [swStep_coinAt_false, hp4]; decide)
      (by change swStep pos false (coinAt pos 5) = 2; rw [swStep_coinAt_false, hp5]; decide)
      (by omega) (by omega) (by omega)
    rw [hpos]; norm_num
  refine ⟨by rw [quadStepMove_def, hI_after, hI_before]; norm_num,
    by rw [quadStepMove_def, hJ_after, hJ_before]; norm_num,
    ?_, (quadInvolution_spec pos false I).1⟩
  rw [quadStepMove_def, hI_after, hI_before, quadStepMove_def, hJ_after, hJ_before]
  norm_num

end Papers.arxiv_2410_01951
