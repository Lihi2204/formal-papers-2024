module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.Defs
public import Papers.arxiv_2403_03464.Sl4StringFunctions

import PaperLib.Analysis.QCalculus.QGauss
import Papers.arxiv_2403_03464.EtaDissections
import Papers.arxiv_2403_03464.QSeriesPrereqs
import Papers.arxiv_2403_03464.Transforms

/-!
# Level-2 $\mathfrak{sl}_4$ UCPF Identities and Appendix C Theorem `\ref{th:G4-1}`

This module formalizes Section 3.4 (Theorem `\ref{th:sl4UCPF}` and `\eqref{eq:VOA-1-1}`,
`\eqref{eq:VOA-1-2}`, `\eqref{eq:VOA-2}`) and Appendix C, Theorem `\ref{th:G4-1}`
(`\eqref{eq:VOA-1-1-T}`, `\eqref{eq:VOA-1-2-T}`, `\eqref{eq:VOA-1-2-T-T}`) of Bouwknegt, Chern,
and Han, *"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), over $\mathbb{C}$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.voa_1_1`, `Papers.arxiv_2403_03464.voa_1_1_T`,
  `Papers.arxiv_2403_03464.voa_1_2`, `Papers.arxiv_2403_03464.voa_1_2_T`,
  `Papers.arxiv_2403_03464.voa_1_2_T_T`: Appendix C, Theorem `\ref{th:G4-1}`
  (`\eqref{eq:VOA-1-1}`, `\eqref{eq:VOA-1-1-T}`, `\eqref{eq:VOA-1-2}`, `\eqref{eq:VOA-1-2-T}`,
  `\eqref{eq:VOA-1-2-T-T}`).
* `Papers.arxiv_2403_03464.voa_2`: Section 3.4 `\eqref{eq:VOA-2}`.
* `Papers.arxiv_2403_03464.theorem_sl4UCPF_untwisted`,
  `Papers.arxiv_2403_03464.theorem_sl4UCPF_twisted1`,
  `Papers.arxiv_2403_03464.theorem_sl4UCPF_twisted2`: Section 3.4, Theorem `\ref{th:sl4UCPF}`
  (`\eqref{eq:sl4untwi}`, `\eqref{eq:sl4twi-1}`, `\eqref{eq:sl4twi-2}`).
* `Papers.arxiv_2403_03464.theorem_sl4UCPF_untwisted_pf2Sl4Char`,
  `Papers.arxiv_2403_03464.theorem_sl4UCPF_twisted1_pf2Sl4Char`,
  `Papers.arxiv_2403_03464.theorem_sl4UCPF_twisted2_pf2Sl4Char`: canonical
  `AffineKacMoody.stringFunction`-based (`pf2Sl4Char`) statements of Theorem `\ref{th:sl4UCPF}`.

## Source correspondence

* Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4untwi}`, `\eqref{eq:sl4twi-1}`,
  `\eqref{eq:sl4twi-2}`): `theorem_sl4UCPF_untwisted`, `theorem_sl4UCPF_twisted1`,
  `theorem_sl4UCPF_twisted2`, and their canonical string-function counterparts
  `theorem_sl4UCPF_untwisted_pf2Sl4Char`, `theorem_sl4UCPF_twisted1_pf2Sl4Char`,
  `theorem_sl4UCPF_twisted2_pf2Sl4Char`.
* Section 3.4 (`\eqref{eq:VOA-1-1}`, `\eqref{eq:VOA-1-2}`, `\eqref{eq:VOA-2}`) and Appendix C,
  Theorem `\ref{th:G4-1}` (`\eqref{eq:VOA-1-1-T}`, `\eqref{eq:VOA-1-2-T}`,
  `\eqref{eq:VOA-1-2-T-T}`): `voa_1_1`, `voa_1_1_T`, `voa_1_2`, `voa_1_2_T`, `voa_1_2_T_T`,
  `voa_2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

open PaperLib

/-! ### Private infinite-product and support helpers -/

section Helpers

private lemma norm_pow_lt_one_sl4 {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma eulerE_zero_sl4 : eulerE 0 = 1 := by
  simp [eulerE_def]

private lemma qPochhammerInf_neg_self_sl4 {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = eulerE (q ^ 2) / eulerE q := by
  have h := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  simp only [eulerE_def] at hE1 ⊢
  exact eq_div_of_mul_eq hE1 (by rw [mul_comm]; exact h.symm)

private lemma qPochhammerInf_odd_sl4 {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) = eulerE q / eulerE (q ^ 2) := by
  have h := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [show q * q = q ^ 2 by ring] at h
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  simp only [eulerE_def] at hE2 ⊢
  exact eq_div_of_mul_eq hE2 h.symm

private lemma qPochhammerInf_neg_odd_sl4 {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = eulerE (q ^ 2) ^ 2 / (eulerE q * eulerE (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_sl4 hq two_ne_zero
  have h1 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h1
  have h2 := qPochhammerInf_odd_sl4 hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have h3 := qPochhammerInf_odd_sl4 hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hodd_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 := by
    rw [h3]; exact div_ne_zero hE1 hE2
  have h4 : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) / TauCeti.qPochhammerInf q (q ^ 2) :=
    eq_div_of_mul_eq hodd_ne (by rw [mul_comm]; exact h1.symm)
  rw [h4, h2, h3]
  field_simp [hE1, hE2, hE4]

private lemma qPochhammerInf_neg_one_sl4 {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-1) q = 2 * eulerE (q ^ 2) / eulerE q := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (-1), show (1 : ℂ) - -1 = 2 by ring,
    neg_one_mul, qPochhammerInf_neg_self_sl4 hq]
  ring

private lemma qPochhammerInf_mod6_pos {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) * eulerE (q ^ 6) =
      eulerE q * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) * eulerE (q ^ 3)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_sl4 hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
  have hc1 := QCalculus.qPochhammerInf_eq_mul_cube q hq
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hc1
  have hc2 := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 2) hq2
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
    show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring] at hc2
  have he1 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq3
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show q * q ^ 3 = q ^ 4 by ring] at he1
  have he2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq3
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show q ^ 2 * q ^ 3 = q ^ 5 by ring] at he2
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
  have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_ne_zero hq3
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_ne_zero hq6
  have hp2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq2
  have hp4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 (norm_pow_lt_one_sl4 hq (by norm_num))
  simp only [eulerE_def] at hE2 hE3 hE6 ⊢
  rw [hc1, hc2, he1, he2]
  field_simp [hE2, hE3, hE6, hp2, hp4]

private lemma qPochhammerInf_mod6_neg {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 6) * TauCeti.qPochhammerInf (-(q ^ 5)) (q ^ 6) *
        eulerE (q ^ 6) =
      eulerE (q ^ 2) ^ 2 * eulerE (q ^ 3) * eulerE (q ^ 12) /
        (eulerE q * eulerE (q ^ 4) * eulerE (q ^ 6)) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
  have h := qPochhammerInf_mod6_pos hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -(q ^ 3) by ring,
    show (-q) ^ 5 = -(q ^ 5) by ring, show (-q) ^ 6 = q ^ 6 by ring,
    eulerE_neg_eq hq, eulerE_neg_eq hq3,
    show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [h]; field_simp [hE1, hE2, hE3, hE4, hE6, hE12]

private lemma qPochhammerInf_mod6_even_neg {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 6) * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 6) *
        eulerE (q ^ 6) =
      eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) * eulerE (q ^ 12)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_sl4 hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
  have hs2 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq6
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring] at hs2
  have hs4 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 4) hq6
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring] at hs4
  have hc2 := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 2) hq2
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
    show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring] at hc2
  have hc4 := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 4) hq4
  rw [show (q ^ 4) ^ 3 = q ^ 12 by ring, show q ^ 4 * q ^ 4 = q ^ 8 by ring,
    show q ^ 4 * (q ^ 4) ^ 2 = q ^ 12 by ring] at hc4
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_ne_zero hq6
  have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_ne_zero hq12
  have hp2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq2
  have hp4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq4
  simp only [eulerE_def] at hE2 hE6 hE12 ⊢
  rw [hc2, hc4, hs2, hs4]
  field_simp [hE2, hE6, hE12, hp2, hp4]

private lemma neg_one_zpow_eq_pow_of_even_sub {a : ℤ} {b : ℕ} (h : Even (a - (b : ℤ))) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have ha : a = (b : ℤ) + 2 * k := by omega
  rw [ha, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_mul]
  norm_num

private lemma quadFormG4_eq_zero_iff (N : Fin 6 → ℕ) :
    quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) = 0 ↔ N = 0 := by
  constructor
  · intro hz
    simp only [quadFormG4_def, add_eq_zero, sq_eq_zero_iff] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  · rintro rfl; simp [quadFormG4_def]

private def voa12ZeroSupp : Finset (Fin 6 → ℕ) :=
  {![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
   ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0]}

private lemma nat_le_sq (n : ℕ) : n ≤ n ^ 2 := by nlinarith

private lemma nat_add_two_le_sq {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ n ^ 2 := by nlinarith

private lemma quadFormG4_sub_1346_eq_zero_iff (N : Fin 6 → ℕ) :
    quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5) = 0 ↔
      N ∈ voa12ZeroSupp := by
  have hle0 := nat_le_sq (N 0)
  have hle2 := nat_le_sq (N 2)
  have hle3 := nat_le_sq (N 3)
  have hle5 := nat_le_sq (N 5)
  constructor
  · intro hz
    simp only [quadFormG4_def] at hz
    have heq :
        N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 + N 3 ^ 2 + N 4 ^ 2 + N 5 ^ 2 +
          N 0 * N 1 + N 0 * N 2 + N 0 * N 4 + N 0 * N 5 +
          N 1 * N 2 + N 1 * N 3 + N 1 * N 5 +
          N 2 * N 3 + N 2 * N 4 + 2 * N 2 * N 5 +
          N 3 * N 4 + N 3 * N 5 + N 4 * N 5 = N 0 + N 2 + N 3 + N 5 := by omega
    have h1 : N 1 = 0 := by
      have : N 1 ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp this
    have h4 : N 4 = 0 := by
      have : N 4 ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp this
    have h0 : N 0 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 0); omega
    have h2 : N 2 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 2); omega
    have h3 : N 3 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 3); omega
    have h5 : N 5 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 5); omega
    have h02 : N 0 * N 2 = 0 := by omega
    have h05 : N 0 * N 5 = 0 := by omega
    have h23 : N 2 * N 3 = 0 := by omega
    have h25 : 2 * N 2 * N 5 = 0 := by omega
    have h35 : N 3 * N 5 = 0 := by omega
    have hvec : N = ![N 0, N 1, N 2, N 3, N 4, N 5] := by ext i; fin_cases i <;> rfl
    rw [hvec, h1, h4]
    interval_cases (N 0) <;> interval_cases (N 2) <;>
      interval_cases (N 3) <;> interval_cases (N 5) <;>
      first | omega | decide
  · intro hN
    simp only [voa12ZeroSupp, Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [quadFormG4_def]

private lemma tsum_voa12_at_zero (c : (Fin 6 → ℕ) → ℂ) :
    (∑' N : Fin 6 → ℕ,
        c N * (0 : ℂ) ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) -
          (N 0 + N 2 + N 3 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) (N i))) =
      c ![0, 0, 0, 0, 0, 0] + c ![1, 0, 0, 0, 0, 0] + c ![0, 0, 1, 0, 0, 0] +
        c ![0, 0, 0, 1, 0, 0] + c ![0, 0, 0, 0, 0, 1] + c ![1, 0, 0, 1, 0, 0] := by
  rw [tsum_eq_sum (s := voa12ZeroSupp)]
  · have hq0 : ∀ N : Fin 6 → ℕ,
        (∏ i : Fin 6, TauCeti.qPochhammer ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) (N i)) = 1 := fun N ↦ by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [zero_pow two_ne_zero]; exact TauCeti.qPochhammer_zero_left 0 (N i)
    have hterm : ∀ N ∈ voa12ZeroSupp,
        c N * (0 : ℂ) ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) -
          (N 0 + N 2 + N 3 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) (N i)) = c N := by
      intro N hN
      rw [hq0, div_one, (quadFormG4_sub_1346_eq_zero_iff N).mpr hN, pow_zero, mul_one]
    rw [Finset.sum_congr rfl hterm]
    unfold voa12ZeroSupp
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  · intro N hN
    have hpos : quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5) ≠ 0 :=
      mt (quadFormG4_sub_1346_eq_zero_iff N).mp hN
    rw [zero_pow hpos, mul_zero, zero_div]

private lemma tsum_voa_z_delta1 {q z₁ z₂ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁_inv : (z₁ * q ^ 2)⁻¹ = z₁) (hz₂_inv : z₂⁻¹ = z₂) :
    (∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) *
        (1 + ((1 : ℕ) : ℂ) * q ^ (2 * p.1)) * (1 + ((0 : ℕ) : ℂ) * q ^ (2 * p.2))) =
      2 * ∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) := by
  have hs1 := summable_double_sum_rep hq0 hq hz₁ hz₂
  have hs2 := summable_double_sum_rep hq0 hq (mul_ne_zero hz₁ (pow_ne_zero 2 hq0)) hz₂
  have hsplit :
      (∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) *
          (1 + ((1 : ℕ) : ℂ) * q ^ (2 * p.1)) * (1 + ((0 : ℕ) : ℂ) * q ^ (2 * p.2))) =
        (∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) +
          (∑' p : ℤ × ℤ, (z₁ * q ^ 2) ^ p.1 * z₂ ^ p.2 *
            q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun p ↦ ?_
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, mul_one, mul_zpow]
    rw [show (q ^ 2) ^ p.1 = q ^ (2 * p.1) by rw [← zpow_natCast q 2, ← zpow_mul]; rfl]
    ring
  have hneg :
      (∑' p : ℤ × ℤ, (z₁ * q ^ 2) ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
        ∑' p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) := by
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, zpow_neg, ← inv_zpow,
      hz₁_inv, hz₂_inv]
    congr 2; ring
  rw [hsplit, hneg]; ring

private lemma voa12_lhs_rewrite {q z₁ z₂ : ℂ} (hq0 : q ≠ 0) (c : (Fin 6 → ℕ) → ℂ)
    (hcoeff : ∀ N : Fin 6 → ℕ,
      c N = z₁ ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) * z₂ ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
        q ^ ((N 0 : ℤ) + N 2 - N 3 - N 5)) :
    (∑' N : Fin 6 → ℕ,
        c N * q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      ∑' N : Fin 6 → ℕ,
        z₁ ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) * z₂ ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
          q ^ ((quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
            2 * ((1 : ℕ) : ℤ) * ((N 3 : ℤ) + N 5) - 2 * ((0 : ℕ) : ℤ) * ((N 4 : ℤ) + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
  refine tsum_congr fun N ↦ ?_
  congr 1
  have hle : N 0 + N 2 + N 3 + N 5 ≤ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) := by
    have := nat_le_sq (N 0); have := nat_le_sq (N 2)
    have := nat_le_sq (N 3); have := nat_le_sq (N 5)
    simp only [quadFormG4_def]; omega
  rw [hcoeff N, mul_assoc, ← zpow_natCast q, ← zpow_add₀ hq0]
  congr 2; omega

end Helpers

/-! ### Appendix C Theorem `\ref{th:G4-1}` and Section 3.4 Sextuple Identities -/

section VOAIdentities

/-- Section 3.4 (`\eqref{eq:VOA-1-1}`) and Appendix C, Theorem `\ref{th:G4-1}`(a): untwisted
sextuple $\mathbf{G}_4$ identity for $\lVert q \rVert < 1$. -/
theorem voa_1_1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ, q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)) /
        (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 5 /
          (eulerE q ^ 2 * eulerE (q ^ 3) ^ 2 * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2) +
        4 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2 /
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : Fin 6 → ℕ)]
    · simp [quadFormG4_def, eulerE_zero_sl4]
    · intro N hN
      simp [zero_pow (mt (quadFormG4_eq_zero_iff N).mp hN)]
  · have htr := transform_VOA_z (z₁ := 1) (z₂ := 1) (δ₁ := 0) (δ₂ := 0) hq0 hq
      one_ne_zero one_ne_zero (Or.inl rfl) (Or.inl rfl)
    have hd := double_sum_rep hq0 hq one_ne_zero one_ne_zero
    simp only [one_zpow, one_mul, mul_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_zero,
      zpow_natCast, inv_one, one_pow, neg_one_mul] at htr hd
    have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_sl4 hq two_ne_zero
    have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
    have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
    rw [htr, hd, qPochhammerInf_neg_odd_sl4 hq,
      show (q ^ 6 : ℂ) = (q ^ 3) ^ 2 by ring, qPochhammerInf_neg_odd_sl4 hq3,
      show ((q ^ 3) ^ 2 : ℂ) = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring,
      qPochhammerInf_neg_self_sl4 hq6, qPochhammerInf_neg_one_sl4 hq6,
      qPochhammerInf_neg_one_sl4 hq2, qPochhammerInf_neg_self_sl4 hq2,
      show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      ← eulerE_def (q ^ 2), ← eulerE_def (q ^ 6)]
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
    have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_ne_zero hq3
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_ne_zero hq6
    have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    field_simp [hE1, hE2, hE3, hE4, hE6, hE12]; ring

/-- Appendix C, Theorem `\ref{th:G4-1}`(b) (`\eqref{eq:VOA-1-1-T}`): alternating sextuple
$\mathbf{G}_4$ identity for $\lVert q \rVert < 1$. -/
theorem voa_1_1_T {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      eulerE q ^ 2 * eulerE (q ^ 3) ^ 2 / (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : Fin 6 → ℕ)]
    · simp [quadFormG4_def, eulerE_zero_sl4]
    · intro N hN
      simp [zero_pow (mt (quadFormG4_eq_zero_iff N).mp hN)]
  · have htr := transform_VOA_z (z₁ := -1) (z₂ := -1) (δ₁ := 0) (δ₂ := 0) hq0 hq
      (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl)
    have hd := double_sum_rep hq0 hq (by norm_num : (-1 : ℂ) ≠ 0) (by norm_num : (-1 : ℂ) ≠ 0)
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zpow_natCast] at htr
    have hlhs :
        (∑' N : Fin 6 → ℕ,
            (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4) *
              q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)) /
              (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
          ∑' N : Fin 6 → ℕ,
            (-1 : ℂ) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
              (-1 : ℂ) ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
              q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)) /
              (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
      refine tsum_congr fun N ↦ ?_
      congr 2
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact (neg_one_zpow_eq_pow_of_even_sub ⟨(N 2 : ℤ) - N 3 - N 4 - N 5, by push_cast; ring⟩).symm
    have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_sl4 hq (by norm_num)
    rw [hlhs, htr, hd]
    norm_num only [inv_neg, inv_one, neg_neg, neg_sq, one_mul, mul_one, neg_one_mul]
    simp only [TauCeti.qPochhammerInf_one_left, mul_zero, zero_mul, add_zero]
    rw [qPochhammerInf_odd_sl4 hq, show (q ^ 6 : ℂ) = (q ^ 3) ^ 2 by ring,
      qPochhammerInf_odd_sl4 hq3, show ((q ^ 3) ^ 2 : ℂ) = q ^ 6 by ring,
      ← eulerE_def (q ^ 2), ← eulerE_def (q ^ 6)]
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    field_simp [hE2, hE6]

/-- Section 3.4 (`\eqref{eq:VOA-1-2}`) and Appendix C, Theorem `\ref{th:G4-1}`(c): first
twisted sextuple $\mathbf{G}_4$ identity for $\lVert q \rVert < 1$. -/
theorem voa_1_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ,
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      6 * eulerE (q ^ 3) ^ 3 / (eulerE q * eulerE (q ^ 2) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h := tsum_voa12_at_zero (fun _ ↦ (1 : ℂ))
    simp only [one_mul] at h
    rw [h, eulerE_zero_sl4, zero_pow (by norm_num : 3 ≠ 0), zero_pow two_ne_zero, eulerE_zero_sl4]
    norm_num
  · have hlhs := voa12_lhs_rewrite (z₁ := q⁻¹) (z₂ := 1) hq0 (fun _ ↦ 1) fun N ↦ by
      rw [one_zpow, mul_one, inv_zpow, ← zpow_neg, ← zpow_add₀ hq0]; simp
    simp only [one_mul] at hlhs
    have htr := transform_VOA_z (z₁ := q⁻¹) (z₂ := 1) (δ₁ := 1) (δ₂ := 0) hq0 hq
      (inv_ne_zero hq0) one_ne_zero (Or.inr rfl) (Or.inl rfl)
    have hdoub := tsum_voa_z_delta1 hq0 hq (inv_ne_zero hq0) one_ne_zero
      (by field_simp [hq0]) inv_one
    have hd := double_sum_rep hq0 hq (inv_ne_zero hq0) one_ne_zero
    have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_sl4 hq two_ne_zero
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hsum_eval :
        (∑' p : ℤ × ℤ, (q⁻¹) ^ p.1 * (1 : ℂ) ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
          eulerE (q ^ 2) ^ 7 * eulerE (q ^ 3) * eulerE (q ^ 12) /
              (eulerE q ^ 3 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6)) +
            2 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 /
              (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12)) := by
      rw [hd]
      rw [show -(q⁻¹) ^ 2 * 1 * q ^ 3 = -q by field_simp [hq0],
        show -(q⁻¹)⁻¹ ^ 2 * (1 : ℂ)⁻¹ * q ^ 3 = -(q ^ 5) by simp; ring,
        show -(1 : ℂ) * q = -q by ring, show -(1 : ℂ)⁻¹ * q = -q by simp,
        show q⁻¹ * q = 1 by exact inv_mul_cancel₀ hq0,
        show -(q⁻¹) ^ 2 * 1 * q ^ 6 = -(q ^ 4) by field_simp [hq0],
        show -(q⁻¹)⁻¹ ^ 2 * (1 : ℂ)⁻¹ = -(q ^ 2) by simp,
        show -(1 : ℂ)⁻¹ * q ^ 2 = -(q ^ 2) by simp,
        ← eulerE_def (q ^ 6), ← eulerE_def (q ^ 2),
        qPochhammerInf_mod6_neg hq, qPochhammerInf_mod6_even_neg hq,
        qPochhammerInf_neg_odd_sl4 hq, qPochhammerInf_neg_one_sl4 hq2,
        qPochhammerInf_neg_self_sl4 hq2, show (q ^ 2) ^ 2 = q ^ 4 by ring]
      field_simp [hE1, hE2, hE4, hE6, hE12]
    rw [hlhs, htr, hdoub, hsum_eval, cubic_eta_identity_add hq, ← eulerE_def (q ^ 2)]
    field_simp [hE1, hE2]; ring

/-- Appendix C, Theorem `\ref{th:G4-1}`(d) (`\eqref{eq:VOA-1-2-T}`): alternating twisted
sextuple $\mathbf{G}_4$ identity for $\lVert q \rVert < 1$. -/
theorem voa_1_2_T {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      -(2 * eulerE q ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 3))) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_voa12_at_zero (fun N ↦ (-1 : ℂ) ^ (N 0 + N 2 + N 3 + N 5))]
    simp [eulerE_zero_sl4]; norm_num
  · have hlhs := voa12_lhs_rewrite (z₁ := -q⁻¹) (z₂ := 1) hq0
      (fun N ↦ (-1 : ℂ) ^ (N 0 + N 2 + N 3 + N 5)) fun N ↦ by
      rw [one_zpow, mul_one, neg_eq_neg_one_mul (q⁻¹), mul_zpow, inv_zpow, mul_assoc,
        ← zpow_neg, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
      exact (neg_one_zpow_eq_pow_of_even_sub ⟨-(N 3 : ℤ) - N 5, by push_cast; ring⟩).symm
    have htr := transform_VOA_z (z₁ := -q⁻¹) (z₂ := 1) (δ₁ := 1) (δ₂ := 0) hq0 hq
      (neg_ne_zero.mpr (inv_ne_zero hq0)) one_ne_zero (Or.inr rfl) (Or.inl rfl)
    have hdoub := tsum_voa_z_delta1 hq0 hq (neg_ne_zero.mpr (inv_ne_zero hq0)) one_ne_zero
      (by field_simp [hq0]) inv_one
    have hd := double_sum_rep hq0 hq (neg_ne_zero.mpr (inv_ne_zero hq0)) one_ne_zero
    have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_sl4 hq two_ne_zero
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
    have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hsum_eval :
        (∑' p : ℤ × ℤ, (-q⁻¹) ^ p.1 * (1 : ℂ) ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
          eulerE (q ^ 2) ^ 7 * eulerE (q ^ 3) * eulerE (q ^ 12) /
              (eulerE q ^ 3 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6)) -
            2 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 /
              (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12)) := by
      rw [hd]
      rw [show -(-q⁻¹) ^ 2 * 1 * q ^ 3 = -q by field_simp [hq0],
        show -(-q⁻¹)⁻¹ ^ 2 * (1 : ℂ)⁻¹ * q ^ 3 = -(q ^ 5) by simp; ring,
        show -(1 : ℂ) * q = -q by ring, show -(1 : ℂ)⁻¹ * q = -q by simp,
        show -q⁻¹ * q = -1 by field_simp [hq0],
        show -(-q⁻¹) ^ 2 * 1 * q ^ 6 = -(q ^ 4) by field_simp [hq0],
        show -(-q⁻¹)⁻¹ ^ 2 * (1 : ℂ)⁻¹ = -(q ^ 2) by simp,
        show -(1 : ℂ)⁻¹ * q ^ 2 = -(q ^ 2) by simp,
        ← eulerE_def (q ^ 6), ← eulerE_def (q ^ 2),
        qPochhammerInf_mod6_neg hq, qPochhammerInf_mod6_even_neg hq,
        qPochhammerInf_neg_odd_sl4 hq, qPochhammerInf_neg_one_sl4 hq2,
        qPochhammerInf_neg_self_sl4 hq2, show (q ^ 2) ^ 2 = q ^ 4 by ring]
      field_simp [hE1, hE2, hE4, hE6, hE12]; ring
    rw [hlhs, htr, hdoub, hsum_eval, cubic_eta_identity_sub hq, ← eulerE_def (q ^ 2)]
    field_simp [hE2, hE3]

/-- Appendix C, Theorem `\ref{th:G4-1}`(e) (`\eqref{eq:VOA-1-2-T-T}`): doubly alternating
twisted sextuple $\mathbf{G}_4$ identity for $\lVert q \rVert < 1$. -/
theorem voa_1_2_T_T {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      2 * eulerE q ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 3)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_voa12_at_zero (fun N ↦ (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4))]
    simp [eulerE_zero_sl4]; norm_num
  · have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hlhs := voa12_lhs_rewrite (z₁ := -q⁻¹) (z₂ := -1) hq0
      (fun N ↦ (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4)) fun N ↦ by
      have hqcan : (q⁻¹) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) * q ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) = 1 :=
        by rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      have hsign : (-1 : ℂ) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
          (-1 : ℂ) ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) = (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4) := by
        rw [← zpow_add₀ hm1]
        exact neg_one_zpow_eq_pow_of_even_sub ⟨(N 2 : ℤ) - N 3 - N 4 - N 5, by push_cast; ring⟩
      calc
        (-1 : ℂ) ^ (N 0 + N 1 + N 3 + N 4)
          = (-1 : ℂ) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
              (-1 : ℂ) ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) * 1 := by rw [hsign, mul_one]
        _ = (-1 : ℂ) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
              (-1 : ℂ) ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
              ((q⁻¹) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) * q ^ ((N 0 : ℤ) + N 2 - N 3 - N 5)) := by
            rw [hqcan]
        _ = (-q⁻¹) ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) * (-1 : ℂ) ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
              q ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) := by
            rw [neg_eq_neg_one_mul (q⁻¹), mul_zpow]; ring
    have htr := transform_VOA_z (z₁ := -q⁻¹) (z₂ := -1) (δ₁ := 1) (δ₂ := 0) hq0 hq
      (neg_ne_zero.mpr (inv_ne_zero hq0)) hm1 (Or.inr rfl) (Or.inl rfl)
    have hdoub := tsum_voa_z_delta1 hq0 hq (neg_ne_zero.mpr (inv_ne_zero hq0)) hm1
      (by field_simp [hq0]) (by norm_num)
    have hd := double_sum_rep hq0 hq (neg_ne_zero.mpr (inv_ne_zero hq0)) hm1
    rw [hlhs, htr, hdoub, hd]
    rw [show -(-q⁻¹) ^ 2 * (-1) * q ^ 3 = q by field_simp [hq0],
      show -(-q⁻¹)⁻¹ ^ 2 * (-1 : ℂ)⁻¹ * q ^ 3 = q ^ 5 by simp; ring,
      show -(-1 : ℂ) * q = q by ring, show -(-1 : ℂ)⁻¹ * q = q by simp,
      show -(-1 : ℂ) = 1 by ring, TauCeti.qPochhammerInf_one_left, zero_mul, zero_mul,
      mul_zero, add_zero, ← eulerE_def (q ^ 6), ← eulerE_def (q ^ 2),
      qPochhammerInf_mod6_pos hq, qPochhammerInf_odd_sl4 hq]
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    field_simp [hE2, hE3]

/-- Section 3.4 (`\eqref{eq:VOA-2}`): second twisted sextuple $\mathbf{G}_4$ identity for
$\lVert q \rVert < 1$. -/
theorem voa_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 6 → ℕ,
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      4 * eulerE (q ^ 2) ^ 2 / eulerE q ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    let S : Finset (Fin 6 → ℕ) :=
      {![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]}
    rw [tsum_eq_sum (s := S)]
    · have hq0 : ∀ N : Fin 6 → ℕ,
          (∏ i : Fin 6, TauCeti.qPochhammer ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) (N i)) = 1 := fun N ↦ by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [zero_pow two_ne_zero]; exact TauCeti.qPochhammer_zero_left 0 (N i)
      have hterm : ∀ N ∈ S,
          (0 : ℂ) ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
            (∏ i : Fin 6, TauCeti.qPochhammer ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) (N i)) = 1 := by
        intro N hN
        rw [hq0, div_one]
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hN
        rcases hN with rfl | rfl | rfl | rfl <;> simp [quadFormG4_def]
      rw [Finset.sum_congr rfl hterm]
      dsimp only [S]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [eulerE_zero_sl4]; norm_num
    · intro N hN
      have hpos : quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5) ≠ 0 := by
        intro hz
        have hle0 := nat_le_sq (N 0)
        have hle1 := nat_le_sq (N 1)
        have hle5 := nat_le_sq (N 5)
        simp only [quadFormG4_def] at hz
        have heq :
            N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 + N 3 ^ 2 + N 4 ^ 2 + N 5 ^ 2 +
              N 0 * N 1 + N 0 * N 2 + N 0 * N 4 + N 0 * N 5 +
              N 1 * N 2 + N 1 * N 3 + N 1 * N 5 +
              N 2 * N 3 + N 2 * N 4 + 2 * N 2 * N 5 +
              N 3 * N 4 + N 3 * N 5 + N 4 * N 5 = N 0 + N 1 + N 5 := by omega
        have h2 : N 2 = 0 := sq_eq_zero_iff.mp (by omega)
        have h3 : N 3 = 0 := sq_eq_zero_iff.mp (by omega)
        have h4 : N 4 = 0 := sq_eq_zero_iff.mp (by omega)
        have h0 : N 0 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 0); omega
        have h1 : N 1 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 1); omega
        have h5 : N 5 ≤ 1 := by by_contra h; have := nat_add_two_le_sq (by omega : 2 ≤ N 5); omega
        have h01 : N 0 * N 1 = 0 := by omega
        have h05 : N 0 * N 5 = 0 := by omega
        have h15 : N 1 * N 5 = 0 := by omega
        apply hN
        have hvec : N = ![N 0, N 1, N 2, N 3, N 4, N 5] := by ext i; fin_cases i <;> rfl
        rw [hvec, h2, h3, h4]
        interval_cases (N 0) <;> interval_cases (N 1) <;> interval_cases (N 5) <;>
          first | omega | decide
      rw [zero_pow hpos, zero_div]
  · have hsp := transform_G4_2_sp1 hq0 hq 1
    simp only [one_pow, one_mul] at hsp
    rw [hsp, qPochhammerInf_neg_one_sl4 hq, qPochhammerInf_odd_sl4 hq]
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    field_simp [hE1, hE2]; ring

end VOAIdentities

/-! ### Section 3.4: Theorem `\ref{th:sl4UCPF}` -/

section Sl4UCPFTheorems

/-- Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4untwi}`): untwisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
theorem theorem_sl4UCPF_untwisted {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG4 0 (-1 / 12) τ =
      bSl4_2000_2000 τ + bSl4_2000_0020 τ + 6 * bSl4_2000_0101 τ := by
  set q := qPow (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq4 : q ^ 4 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hq6 : q ^ 6 = qPow 3 τ := by rw [qPow_pow]; norm_num
  have hq8 : q ^ 8 = qPow 4 τ := by rw [qPow_pow]; norm_num
  have hq12 : q ^ 12 = qPow 6 τ := by rw [qPow_pow]; norm_num
  have hq24 : q ^ 24 = qPow 12 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 6 → ℕ,
          qPow (ucpfExponent matrixG4 0 N) τ /
            ∏ i : Fin 6, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        ∑' N : Fin 6 → ℕ, q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    refine tsum_congr fun N ↦ ?_
    rw [hq2, ucpfExponent_def, sum_matrixG4_eq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [qPow_pow, mul_comm (1 / 2 : ℚ)]
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (q ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE24 : eulerE (q ^ 24) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hdis :
      eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 5 /
          (eulerE q ^ 2 * eulerE (q ^ 3) ^ 2 * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2) +
        4 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2 /
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6)) =
        eulerE (q ^ 8) ^ 4 * eulerE (q ^ 12) ^ 8 /
            (eulerE (q ^ 2) * eulerE (q ^ 4) ^ 4 * eulerE (q ^ 6) ^ 3 * eulerE (q ^ 24) ^ 4) +
          q ^ 2 * eulerE (q ^ 4) ^ 8 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 4 /
            (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8) ^ 4 * eulerE (q ^ 12) ^ 4) +
          6 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2 /
            (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6)) := by
    have h2 := two_dissection_inv_eulerE_mul_cube hq
    have hsq :
        eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 5 /
            (eulerE q ^ 2 * eulerE (q ^ 3) ^ 2 * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2) =
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 5 / (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2)) *
            (1 / (eulerE q * eulerE (q ^ 3))) ^ 2 := by
      field_simp [hE1, hE3, hE4, hE12]
    rw [hsq, h2]
    field_simp [hE2, hE4, hE6, hE8, hE12, hE24]; ring
  rw [ucpf_def, hsum, voa_1_1 hq, hdis, bSl4_2000_2000_add_0020, bSl4_2000_sum_def,
    bSl4_2000_0101_def,
    show (2 : ℂ) * τ = ((2 : ℚ) : ℂ) * τ by norm_num,
    show (3 : ℂ) * τ = ((3 : ℚ) : ℂ) * τ by norm_num,
    show (4 : ℂ) * τ = ((4 : ℚ) : ℂ) * τ by norm_num,
    show (6 : ℂ) * τ = ((6 : ℚ) : ℂ) * τ by norm_num,
    show (12 : ℂ) * τ = ((12 : ℚ) : ℂ) * τ by norm_num,
    eta_eq_qPow_mul_eulerE hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 3) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 4) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 6) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 12) (by norm_num) hτ,
    ← hq2, ← hq4, ← hq6, ← hq8, ← hq12, ← hq24]
  have hp1 : qPow (-1 / 12) τ =
      qPow (4 / 24) τ ^ 4 * qPow (6 / 24) τ ^ 8 /
        (qPow (1 / 24) τ * qPow (2 / 24) τ ^ 4 * qPow (3 / 24) τ ^ 3 * qPow (12 / 24) τ ^ 4) := by
    simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have hp2 : qPow (-1 / 12) τ * q ^ 2 =
      qPow (2 / 24) τ ^ 8 * qPow (3 / 24) τ * qPow (12 / 24) τ ^ 4 /
        (qPow (1 / 24) τ ^ 5 * qPow (4 / 24) τ ^ 4 * qPow (6 / 24) τ ^ 4) := by
    rw [hq2]; simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have hp3 : qPow (-1 / 12) τ * q =
      qPow (2 / 24) τ ^ 2 * qPow (6 / 24) τ ^ 2 /
        (qPow (1 / 24) τ ^ 3 * qPow (3 / 24) τ) := by
    dsimp only [q]; simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have ht1 : qPow (-1 / 12) τ * (eulerE (q ^ 8) ^ 4 * eulerE (q ^ 12) ^ 8 /
        (eulerE (q ^ 2) * eulerE (q ^ 4) ^ 4 * eulerE (q ^ 6) ^ 3 * eulerE (q ^ 24) ^ 4)) =
      (qPow (4 / 24) τ * eulerE (q ^ 8)) ^ 4 * (qPow (6 / 24) τ * eulerE (q ^ 12)) ^ 8 /
        (qPow (1 / 24) τ * eulerE (q ^ 2) * (qPow (2 / 24) τ * eulerE (q ^ 4)) ^ 4 *
          (qPow (3 / 24) τ * eulerE (q ^ 6)) ^ 3 *
          (qPow (12 / 24) τ * eulerE (q ^ 24)) ^ 4) := by
    rw [hp1]; field_simp [hE2, hE4, hE6, hE8, hE12, hE24, qPow_ne_zero]
  have ht2 : qPow (-1 / 12) τ * (q ^ 2 * eulerE (q ^ 4) ^ 8 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 4 /
        (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8) ^ 4 * eulerE (q ^ 12) ^ 4)) =
      (qPow (2 / 24) τ * eulerE (q ^ 4)) ^ 8 * (qPow (3 / 24) τ * eulerE (q ^ 6)) *
          (qPow (12 / 24) τ * eulerE (q ^ 24)) ^ 4 /
        ((qPow (1 / 24) τ * eulerE (q ^ 2)) ^ 5 * (qPow (4 / 24) τ * eulerE (q ^ 8)) ^ 4 *
          (qPow (6 / 24) τ * eulerE (q ^ 12)) ^ 4) := by
    rw [show qPow (-1 / 12) τ * (q ^ 2 * eulerE (q ^ 4) ^ 8 * eulerE (q ^ 6) *
          eulerE (q ^ 24) ^ 4 / (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8) ^ 4 * eulerE (q ^ 12) ^ 4)) =
        (qPow (-1 / 12) τ * q ^ 2) * (eulerE (q ^ 4) ^ 8 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 4 /
          (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8) ^ 4 * eulerE (q ^ 12) ^ 4)) by ring, hp2]
    field_simp [hE2, hE4, hE6, hE8, hE12, hE24, qPow_ne_zero]
  have ht3 : qPow (-1 / 12) τ * (6 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2 /
        (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6))) =
      6 * ((qPow (2 / 24) τ * eulerE (q ^ 4)) ^ 2 * (qPow (6 / 24) τ * eulerE (q ^ 12)) ^ 2 /
        ((qPow (1 / 24) τ * eulerE (q ^ 2)) ^ 3 * (qPow (3 / 24) τ * eulerE (q ^ 6)))) := by
    rw [show qPow (-1 / 12) τ * (6 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2 /
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6))) =
        6 * (qPow (-1 / 12) τ * q) * (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 12) ^ 2 /
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6))) by ring, hp3]
    field_simp [hE2, hE4, hE6, hE12, qPow_ne_zero]
  rw [mul_add, mul_add, ht1, ht2, ht3]

/-- Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4twi-1}`): first twisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
theorem theorem_sl4UCPF_twisted1 {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG4 ![(1 / 2 : ℚ), 0, 1 / 2, 1 / 2, 0, 1 / 2] (1 / 6 - 1 / 12) τ =
      2 * (bSl4_0101_2000 τ + 3 * bSl4_0101_0101 τ) := by
  set q := qPow (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq4 : q ^ 4 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hq6 : q ^ 6 = qPow 3 τ := by rw [qPow_pow]; norm_num
  have hq12 : q ^ 12 = qPow 6 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 6 → ℕ,
          qPow (ucpfExponent matrixG4 ![(1 / 2 : ℚ), 0, 1 / 2, 1 / 2, 0, 1 / 2] N) τ /
            ∏ i : Fin 6, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        ∑' N : Fin 6 → ℕ,
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 2 + N 3 + N 5)) /
            (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    refine tsum_congr fun N ↦ ?_
    rw [hq2, ucpfExponent_def, sum_matrixG4_eq, qPow_pow]
    congr 2
    have hle : N 0 + N 2 + N 3 + N 5 ≤ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) := by
      have := nat_le_sq (N 0); have := nat_le_sq (N 2)
      have := nat_le_sq (N 3); have := nat_le_sq (N 5)
      simp only [quadFormG4_def]; omega
    rw [Nat.cast_sub hle, Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hdis :
      6 * eulerE (q ^ 3) ^ 3 / (eulerE q * eulerE (q ^ 2) ^ 2) =
        6 * (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 12)) +
          q * eulerE (q ^ 12) ^ 3 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4))) := by
    have h := two_dissection_eulerE_cube_pow_three_div hq
    calc
      6 * eulerE (q ^ 3) ^ 3 / (eulerE q * eulerE (q ^ 2) ^ 2)
        = 6 / eulerE (q ^ 2) ^ 2 * (eulerE (q ^ 3) ^ 3 / eulerE q) := by field_simp [hE1, hE2]
      _ = 6 * (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 12)) +
            q * eulerE (q ^ 12) ^ 3 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4))) := by
        rw [h]; field_simp [hE2, hE4, hE12]
  rw [ucpf_def, hsum, voa_1_2 hq, hdis, bSl4_0101_2000_def, bSl4_0101_0101_def,
    show (2 : ℂ) * τ = ((2 : ℚ) : ℂ) * τ by norm_num,
    show (3 : ℂ) * τ = ((3 : ℚ) : ℂ) * τ by norm_num,
    show (6 : ℂ) * τ = ((6 : ℚ) : ℂ) * τ by norm_num,
    eta_eq_qPow_mul_eulerE hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 3) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 6) (by norm_num) hτ,
    ← hq2, ← hq4, ← hq6, ← hq12]
  have hp1 : qPow (1 / 6 - 1 / 12) τ =
      qPow (2 / 24) τ ^ 3 * qPow (3 / 24) τ ^ 2 /
        (qPow (1 / 24) τ ^ 4 * qPow (6 / 24) τ) := by
    simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have hp2 : qPow (1 / 6 - 1 / 12) τ * q =
      qPow (6 / 24) τ ^ 3 / (qPow (1 / 24) τ ^ 2 * qPow (2 / 24) τ) := by
    dsimp only [q]; simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have ht1 : qPow (1 / 6 - 1 / 12) τ * (6 * (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 /
        (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 12)))) =
      2 * (3 * ((qPow (2 / 24) τ * eulerE (q ^ 4)) ^ 3 * (qPow (3 / 24) τ * eulerE (q ^ 6)) ^ 2 /
        ((qPow (1 / 24) τ * eulerE (q ^ 2)) ^ 4 * (qPow (6 / 24) τ * eulerE (q ^ 12))))) := by
    rw [hp1]; field_simp [hE2, hE4, hE6, hE12, qPow_ne_zero]; ring
  have ht2 : qPow (1 / 6 - 1 / 12) τ * (6 * (q * eulerE (q ^ 12) ^ 3 /
        (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4)))) =
      2 * (3 * (qPow (6 / 24) τ * eulerE (q ^ 12)) ^ 3 /
        ((qPow (1 / 24) τ * eulerE (q ^ 2)) ^ 2 * (qPow (2 / 24) τ * eulerE (q ^ 4)))) := by
    rw [show qPow (1 / 6 - 1 / 12) τ * (6 * (q * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4)))) =
        6 * (qPow (1 / 6 - 1 / 12) τ * q) * (eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4))) by ring, hp2]
    field_simp [hE2, hE4, hE12, qPow_ne_zero]; ring
  rw [mul_add, mul_add, ht1, ht2]; ring

/-- Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4twi-2}`): second twisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
theorem theorem_sl4UCPF_twisted2 {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG4 ![(1 / 2 : ℚ), 1 / 2, 0, 0, 0, 1 / 2] (1 / 8 - 1 / 12) τ =
      4 * (bSl4_1100_1100 τ + bSl4_1100_0011 τ) := by
  set q := qPow (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq4 : q ^ 4 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hq8 : q ^ 8 = qPow 4 τ := by rw [qPow_pow]; norm_num
  have hq16 : q ^ 16 = qPow 8 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 6 → ℕ,
          qPow (ucpfExponent matrixG4 ![(1 / 2 : ℚ), 1 / 2, 0, 0, 0, 1 / 2] N) τ /
            ∏ i : Fin 6, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        ∑' N : Fin 6 → ℕ,
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
            (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    refine tsum_congr fun N ↦ ?_
    rw [hq2, ucpfExponent_def, sum_matrixG4_eq, qPow_pow]
    congr 2
    have hle : N 0 + N 1 + N 5 ≤ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) := by
      have := nat_le_sq (N 0); have := nat_le_sq (N 1); have := nat_le_sq (N 5)
      simp only [quadFormG4_def]; omega
    rw [Nat.cast_sub hle, Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (q ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE16 : eulerE (q ^ 16) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hdis :
      4 * eulerE (q ^ 2) ^ 2 / eulerE q ^ 2 =
        4 * (eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 16) ^ 2) +
          2 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
            (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 8))) := by
    have h := two_dissection_inv_eulerE_sq hq
    calc
      4 * eulerE (q ^ 2) ^ 2 / eulerE q ^ 2
        = 4 * eulerE (q ^ 2) ^ 2 * (1 / eulerE q ^ 2) := by field_simp [hE1]
      _ = 4 * (eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 16) ^ 2) +
            2 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
              (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 8))) := by
        rw [h]; field_simp [hE2, hE8, hE16]
  rw [ucpf_def, hsum, voa_2 hq, hdis, bSl4_1100_1100_def, bSl4_1100_0011_def,
    show (2 : ℂ) * τ = ((2 : ℚ) : ℂ) * τ by norm_num,
    show (4 : ℂ) * τ = ((4 : ℚ) : ℂ) * τ by norm_num,
    show (8 : ℂ) * τ = ((8 : ℚ) : ℂ) * τ by norm_num,
    eta_eq_qPow_mul_eulerE hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 4) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 8) (by norm_num) hτ,
    ← hq2, ← hq4, ← hq8, ← hq16]
  have hp1 : qPow (1 / 8 - 1 / 12) τ =
      qPow (4 / 24) τ ^ 5 / (qPow (1 / 24) τ ^ 3 * qPow (8 / 24) τ ^ 2) := by
    simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have hp2 : qPow (1 / 8 - 1 / 12) τ * q =
      qPow (2 / 24) τ ^ 2 * qPow (8 / 24) τ ^ 2 /
        (qPow (1 / 24) τ ^ 3 * qPow (4 / 24) τ) := by
    dsimp only [q]; simp only [qPow_pow, ← qPow_add, ← qPow_sub]; congr 1; norm_num
  have ht1 : qPow (1 / 8 - 1 / 12) τ * (4 * (eulerE (q ^ 8) ^ 5 /
        (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 16) ^ 2))) =
      4 * ((qPow (4 / 24) τ * eulerE (q ^ 8)) ^ 5 /
        ((qPow (1 / 24) τ * eulerE (q ^ 2)) ^ 3 * (qPow (8 / 24) τ * eulerE (q ^ 16)) ^ 2)) := by
    rw [hp1]; field_simp [hE2, hE8, hE16, qPow_ne_zero]
  have ht2 : qPow (1 / 8 - 1 / 12) τ * (4 * (2 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
        (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 8)))) =
      4 * (2 * (qPow (2 / 24) τ * eulerE (q ^ 4)) ^ 2 * (qPow (8 / 24) τ * eulerE (q ^ 16)) ^ 2 /
        ((qPow (1 / 24) τ * eulerE (q ^ 2)) ^ 3 * (qPow (4 / 24) τ * eulerE (q ^ 8)))) := by
    rw [show qPow (1 / 8 - 1 / 12) τ * (4 * (2 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 8)))) =
        8 * (qPow (1 / 8 - 1 / 12) τ * q) * (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 8))) by ring, hp2]
    field_simp [hE2, hE4, hE8, hE16, qPow_ne_zero]; ring
  rw [mul_add, mul_add, ht1, ht2]; ring

/-- Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4untwi}`) stated directly in terms of
canonical `AffineKacMoody.stringFunction`-based parafermionic characters `pf2Sl4Char`. -/
theorem theorem_sl4UCPF_untwisted_pf2Sl4Char (τ : UpperHalfPlane) :
    ucpf matrixG4 0 (-1 / 12) τ =
      pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ +
        6 * pf2Sl4Char a3Weight2000 a3Weight0101 τ := by
  rw [pf2Sl4Char_eq_bSl4_2000_2000, pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_2000_0101]
  exact theorem_sl4UCPF_untwisted τ.coe_im_pos

/-- Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4twi-1}`) stated directly in terms of
canonical `AffineKacMoody.stringFunction`-based parafermionic characters `pf2Sl4Char`. -/
theorem theorem_sl4UCPF_twisted1_pf2Sl4Char (τ : UpperHalfPlane) :
    ucpf matrixG4 ![(1 / 2 : ℚ), 0, 1 / 2, 1 / 2, 0, 1 / 2] (1 / 6 - 1 / 12) τ =
      2 * (pf2Sl4Char a3Weight0101 a3Weight2000 τ +
        3 * pf2Sl4Char a3Weight0101 a3Weight0101 τ) := by
  rw [pf2Sl4Char_eq_bSl4_0101_2000, pf2Sl4Char_eq_bSl4_0101_0101]
  exact theorem_sl4UCPF_twisted1 τ.coe_im_pos

/-- Section 3.4, Theorem `\ref{th:sl4UCPF}` (`\eqref{eq:sl4twi-2}`) stated directly in terms of
canonical `AffineKacMoody.stringFunction`-based parafermionic characters `pf2Sl4Char`. -/
theorem theorem_sl4UCPF_twisted2_pf2Sl4Char (τ : UpperHalfPlane) :
    ucpf matrixG4 ![(1 / 2 : ℚ), 1 / 2, 0, 0, 0, 1 / 2] (1 / 8 - 1 / 12) τ =
      4 * (pf2Sl4Char a3Weight1100 a3Weight1100 τ +
        pf2Sl4Char a3Weight1100 a3Weight0011 τ) := by
  rw [pf2Sl4Char_eq_bSl4_1100_1100, pf2Sl4Char_eq_bSl4_1100_0011]
  exact theorem_sl4UCPF_twisted2 τ.coe_im_pos

end Sl4UCPFTheorems

end Papers.arxiv_2403_03464
