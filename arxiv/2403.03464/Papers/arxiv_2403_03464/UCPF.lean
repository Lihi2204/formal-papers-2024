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

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Papers.arxiv_2403_03464.QSeriesPrereqs
import Papers.arxiv_2403_03464.QuinticIdentities
import Papers.arxiv_2403_03464.SlaterIdentities
import Papers.arxiv_2403_03464.Transforms

/-!
# Level-2 $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$ UCPF Identities and Appendix C Theorem 1

This module formalizes Section 3.2 (Theorem `\ref{th:sl2UCPF}`), Section 3.3 (Theorem
`\ref{th:sl3UCPF}` together with `\eqref{eq:triple-AG-1}`, `\eqref{eq:G-modular-eqn}`,
`\eqref{eq:triple-AG-1-2}`, `\eqref{eq:triple-AG-2}`, `\eqref{eq:H-modular-eqn}`, and
`\eqref{eq:triple-AG-2-2}`), and Appendix C, Theorem 1 of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), over $\mathbb{C}$ under standard
Lean axioms. The $\mathfrak{sl}_4$ results from Section 3.4 and Appendix C, Theorem `\ref{th:G4-1}`
are formalized in `Papers.arxiv_2403_03464.UCPFSl4`.

## Main declarations

* `Papers.arxiv_2403_03464.theorem_sl2UCPF_untwisted`,
  `Papers.arxiv_2403_03464.theorem_sl2UCPF_twisted`: Section 3.2, Theorem `\ref{th:sl2UCPF}`
  (`\eqref{eq:sl2untwi}`, `\eqref{eq:sl2twi}`).
* `Papers.arxiv_2403_03464.triple_AG_1`, `Papers.arxiv_2403_03464.rogersG_modular_eqn`,
  `Papers.arxiv_2403_03464.triple_AG_1_2`, `Papers.arxiv_2403_03464.triple_AG_2`,
  `Papers.arxiv_2403_03464.rogersH_modular_eqn`, `Papers.arxiv_2403_03464.triple_AG_2_2`:
  Section 3.3 intermediate identities and Appendix C, Theorem 1.
* `Papers.arxiv_2403_03464.theorem_sl3UCPF_untwisted`,
  `Papers.arxiv_2403_03464.theorem_sl3UCPF_twisted`: Section 3.3, Theorem `\ref{th:sl3UCPF}`
  (`\eqref{eq:sl3untwi}`, `\eqref{eq:sl3twi}`).

## Source correspondence

* Section 3.2, Theorem `\ref{th:sl2UCPF}` (`\eqref{eq:sl2untwi}`, `\eqref{eq:sl2twi}`):
  `theorem_sl2UCPF_untwisted`, `theorem_sl2UCPF_twisted`.
* Section 3.3, Theorem `\ref{th:sl3UCPF}` (`\eqref{eq:sl3untwi}`, `\eqref{eq:sl3twi}`,
  `\eqref{eq:triple-AG-1}`, `\eqref{eq:G-modular-eqn}`, `\eqref{eq:triple-AG-1-2}`,
  `\eqref{eq:triple-AG-2}`, `\eqref{eq:H-modular-eqn}`, `\eqref{eq:triple-AG-2-2}`) and
  Appendix C, Theorem 1: `triple_AG_1`, `rogersG_modular_eqn`, `triple_AG_1_2`, `triple_AG_2`,
  `rogersH_modular_eqn`, `triple_AG_2_2`, `theorem_sl3UCPF_untwisted`, `theorem_sl3UCPF_twisted`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private algebraic and infinite-product helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma eulerE_zero : eulerE 0 = 1 := by simp [eulerE_def]

private lemma rogersG_zero : rogersG 0 = 1 := by simp [rogersG_def]

private lemma rogersH_zero : rogersH 0 = 1 := by simp [rogersH_def]

private lemma two_mul_choose_two_rat (n : ℕ) :
    (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  have h := Nat.choose_two_right n
  have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have hnat : 2 * n.choose 2 = n * (n - 1) := by rw [h]; exact Nat.mul_div_cancel' hev
  cases n with
  | zero => simp
  | succ k =>
    have hc : ((2 * (k + 1).choose 2 : ℕ) : ℚ) = (((k + 1) * k : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hc ⊢; linarith

private lemma qPochhammer_two_mul_succ (a q : ℂ) (M : ℕ) :
    TauCeti.qPochhammer a q (2 * M + 1) =
      TauCeti.qPochhammer a (q ^ 2) (M + 1) * TauCeti.qPochhammer (a * q) (q ^ 2) M := by
  rw [TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul, TauCeti.qPochhammer_succ, ← pow_mul]
  ring

private lemma qPochhammer_five_mul (a q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer a q (5 * k) =
      TauCeti.qPochhammer a (q ^ 5) k * TauCeti.qPochhammer (a * q) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 5) k * TauCeti.qPochhammer (a * q ^ 3) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 4) (q ^ 5) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h5 : 5 * (k + 1) = ((((5 * k + 1) + 1) + 1) + 1) + 1 := by omega
    rw [h5, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      ← pow_mul, pow_succ q (5 * k + 3), pow_succ q (5 * k + 2), pow_succ q (5 * k + 1),
      pow_succ q (5 * k)]
    ring

private lemma eulerE_eq_mul_five {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q =
      TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        eulerE (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hten : Filter.Tendsto (fun k : ℕ ↦ 5 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 5 h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (by omega)⟩
  have h := tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq q).comp hten)
    ((((((TauCeti.tendsto_qPochhammer hq5 q).mul
      (TauCeti.tendsto_qPochhammer hq5 (q * q))).mul
      (TauCeti.tendsto_qPochhammer hq5 (q * q ^ 2))).mul
      (TauCeti.tendsto_qPochhammer hq5 (q * q ^ 3))).mul
      (TauCeti.tendsto_qPochhammer hq5 (q * q ^ 4))).congr
        fun k ↦ (qPochhammer_five_mul q q k).symm)
  simpa only [eulerE_def, show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] using h

private lemma qPochhammerInf_neg_self {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = eulerE (q ^ 2) / eulerE q := by
  have h := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  simp only [eulerE_def] at hE1 ⊢
  exact eq_div_of_mul_eq hE1 (by rw [mul_comm]; exact h.symm)

private lemma qPochhammerInf_odd {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) = eulerE q / eulerE (q ^ 2) := by
  have h := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [show q * q = q ^ 2 by ring] at h
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  simp only [eulerE_def] at hE2 ⊢
  exact eq_div_of_mul_eq hE2 h.symm

private lemma qPochhammerInf_neg_odd {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = eulerE (q ^ 2) ^ 2 / (eulerE q * eulerE (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have h1 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h1
  have h2 := qPochhammerInf_odd hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have h3 := qPochhammerInf_odd hq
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

private lemma qPochhammerInf_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-1) q = 2 * eulerE (q ^ 2) / eulerE q := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (-1), show (1 : ℂ) - -1 = 2 by ring,
    neg_one_mul, qPochhammerInf_neg_self hq]
  ring

private lemma qPochhammerInf_mul_mod5_G {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) *
        eulerE (q ^ 5) =
      eulerE q * rogersG q := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 : TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
  have h4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  rw [eulerE_eq_mul_five hq, rogersG_def]
  field_simp [h1, h4]

private lemma qPochhammerInf_mul_mod5_H {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        eulerE (q ^ 5) =
      eulerE q * rogersH q := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  rw [eulerE_eq_mul_five hq, rogersH_def]
  field_simp [h2, h3]

private lemma rogersG_mul_rogersH {q : ℂ} (hq : ‖q‖ < 1) :
    rogersG q * rogersH q = eulerE (q ^ 5) / eulerE q := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 : TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
  have h2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  have h4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  have hE5 : eulerE (q ^ 5) ≠ 0 := eulerE_ne_zero hq5
  rw [rogersG_def, rogersH_def, eulerE_eq_mul_five hq]
  field_simp [h1, h2, h3, h4, hE5]

private lemma qPochhammer_ne_zero_of_norm {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (M : ℕ) :
    TauCeti.qPochhammer a q M ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hlt : ‖a * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow q k]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)) ha
  rw [hk, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_sq_two_mul (q : ℂ) (M : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M) =
      TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (-q) (q ^ 2) M *
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) M := by
  rw [QCalculus.qPochhammer_two_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
    QCalculus.qPochhammer_sq_sq q (q ^ 2) M, show (q ^ 2) ^ 2 = q ^ 4 by ring]

private lemma qPochhammer_sq_two_mul_succ (q : ℂ) (M : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 4) (M + 1) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M := by
  rw [qPochhammer_two_mul_succ, show q ^ 2 * q ^ 2 = (q ^ 2) ^ 2 by ring,
    QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) M, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  ring

end Helpers

/-! ### Section 3.2: Level-2 $\mathfrak{sl}_2$ UCPF Identities (Theorem `\ref{th:sl2UCPF}`) -/

section Sl2UCPF

/-- Section 3.2, Theorem `\ref{th:sl2UCPF}` (`\eqref{eq:sl2untwi}`): untwisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_2)$. -/
theorem theorem_sl2UCPF_untwisted {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG2 0 (-1 / 48) τ = bSl2_20_20 τ + bSl2_20_02 τ := by
  set s := qPow (1 / 2) τ
  have hs : ‖s‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one hτ
  have hs2 : s ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hs4 : s ^ 4 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 1 → ℕ,
          qPow (ucpfExponent matrixG2 0 N) τ /
            ∏ i : Fin 1, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        TauCeti.qPochhammerInf (-s) (s ^ 2) := by
    rw [hs2, euler_second_sum hq (-s), ← (Equiv.funUnique (Fin 1) ℕ).tsum_eq]
    refine tsum_congr fun N ↦ ?_
    rw [ucpfExponent_def, sum_matrixG2_eq]
    simp only [Equiv.funUnique_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    congr 1
    rw [neg_eq_neg_one_mul s, mul_pow, ← mul_assoc, ← mul_pow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_mul, qPow_pow, qPow_pow, ← qPow_add]
    congr 1
    have h2c := two_mul_choose_two_rat (N 0)
    linarith
  rw [ucpf_def, hsum, qPochhammerInf_neg_odd hs, hs2, hs4, bSl2_20_20_add_02,
    show (2 : ℂ) * τ = ((2 : ℚ) : ℂ) * τ by norm_num,
    show τ / 2 = ((1 / 2 : ℚ) : ℂ) * τ by push_cast; ring,
    eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) hτ,
    eta_mul_eq_qPow_mul_eulerE (c := 1 / 2) (by norm_num) hτ,
    eta_eq_qPow_mul_eulerE hτ]
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_qPow_ne_zero zero_lt_one hτ
  have hE2 : eulerE (qPow 2 τ) ≠ 0 := eulerE_qPow_ne_zero (by norm_num) hτ
  have hEh : eulerE s ≠ 0 := eulerE_ne_zero hs
  have hqp : qPow (-1 / 48) τ =
      (qPow (2 / 24) τ)⁻¹ * (qPow (1 / 2 / 24) τ)⁻¹ * qPow (1 / 24) τ ^ 2 := by
    rw [qPow_pow, ← qPow_neg, ← qPow_neg, ← qPow_add, ← qPow_add]
    congr 1; norm_num
  rw [hqp]
  dsimp only [s] at hEh ⊢
  field_simp [hE1, hE2, hEh, qPow_ne_zero]

/-- Section 3.2, Theorem `\ref{th:sl2UCPF}` (`\eqref{eq:sl2twi}`): twisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_2)$. -/
theorem theorem_sl2UCPF_twisted {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG2 ![1 / 2] (1 / 16 - 1 / 48) τ = 2 * bSl2_11_11 τ := by
  have hq : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one hτ
  have hq2 : qPow 1 τ ^ 2 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 1 → ℕ,
          qPow (ucpfExponent matrixG2 ![1 / 2] N) τ /
            ∏ i : Fin 1, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        TauCeti.qPochhammerInf (-1) (qPow 1 τ) := by
    rw [euler_second_sum hq (-1), ← (Equiv.funUnique (Fin 1) ℕ).tsum_eq]
    refine tsum_congr fun N ↦ ?_
    rw [ucpfExponent_def, sum_matrixG2_eq]
    simp only [Equiv.funUnique_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Matrix.cons_val_zero, Finset.sum_singleton]
    congr 1
    rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_mul, qPow_pow]
    congr 1
    have h2c := two_mul_choose_two_rat (N 0)
    linarith
  rw [ucpf_def, hsum, qPochhammerInf_neg_one hq, hq2, bSl2_11_11_def,
    show (2 : ℂ) * τ = ((2 : ℚ) : ℂ) * τ by norm_num,
    eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) hτ, eta_eq_qPow_mul_eulerE hτ]
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_qPow_ne_zero zero_lt_one hτ
  have hqp : qPow (1 / 16 - 1 / 48) τ = (qPow (1 / 24) τ)⁻¹ * qPow (2 / 24) τ := by
    rw [← qPow_neg, ← qPow_add]; congr 1; norm_num
  rw [hqp]
  field_simp [hE1, qPow_ne_zero]

end Sl2UCPF

/-! ### Section 3.3 & Appendix C Theorem 1: Level-2 $\mathfrak{sl}_3$ UCPF Identities -/

section Sl3UCPF

private lemma slater19_neg_product {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (-(q ^ 5)) *
        TauCeti.qPochhammerInf (-(q ^ 3)) (-(q ^ 5)) *
        TauCeti.qPochhammerInf (-(q ^ 5)) (-(q ^ 5)) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 10) *
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 10) * eulerE (q ^ 10)) *
        (TauCeti.qPochhammerInf (q ^ 6) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 20)) /
        (TauCeti.qPochhammerInf (q ^ 3) (q ^ 10) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 10) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 10)) := by
  have hnq5 : ‖-(q ^ 5)‖ < 1 := by rw [norm_neg]; exact norm_pow_lt_one hq (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have he2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hnq5
  have he3 := QCalculus.qPochhammerInf_eq_mul_even_odd (-(q ^ 3)) hnq5
  have he5 := QCalculus.qPochhammerInf_eq_mul_even_odd (-(q ^ 5)) hnq5
  rw [show (-(q ^ 5)) ^ 2 = q ^ 10 by ring, show q ^ 2 * -(q ^ 5) = -(q ^ 7) by ring] at he2
  rw [show (-(q ^ 5)) ^ 2 = q ^ 10 by ring, show -(q ^ 3) * -(q ^ 5) = q ^ 8 by ring] at he3
  rw [show (-(q ^ 5)) ^ 2 = q ^ 10 by ring, show -(q ^ 5) * -(q ^ 5) = q ^ 10 by ring] at he5
  have hs3 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 3) hq10
  have hs5 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 5) hq10
  have hs7 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 7) hq10
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring] at hs3
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring] at hs5
  rw [show (q ^ 7) ^ 2 = q ^ 14 by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring] at hs7
  have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 10) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 (norm_pow_lt_one hq (by norm_num))
  have h5 : TauCeti.qPochhammerInf (q ^ 5) (q ^ 10) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 (norm_pow_lt_one hq (by norm_num))
  have h7 : TauCeti.qPochhammerInf (q ^ 7) (q ^ 10) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 (norm_pow_lt_one hq (by norm_num))
  rw [he2, he3, he5, eulerE_def, hs3, hs5, hs7]
  field_simp [h3, h5, h7]

private lemma slater15_neg_product {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (-(q ^ 5)) *
        TauCeti.qPochhammerInf (q ^ 4) (-(q ^ 5)) *
        TauCeti.qPochhammerInf (-(q ^ 5)) (-(q ^ 5)) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 10) *
        TauCeti.qPochhammerInf (q ^ 6) (q ^ 10) * eulerE (q ^ 10)) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 18) (q ^ 20)) /
        (TauCeti.qPochhammerInf q (q ^ 10) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 10) *
          TauCeti.qPochhammerInf (q ^ 9) (q ^ 10)) := by
  have hnq5 : ‖-(q ^ 5)‖ < 1 := by rw [norm_neg]; exact norm_pow_lt_one hq (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have he1 := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hnq5
  have he4 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 4) hnq5
  have he5 := QCalculus.qPochhammerInf_eq_mul_even_odd (-(q ^ 5)) hnq5
  rw [show (-(q ^ 5)) ^ 2 = q ^ 10 by ring, show (-q) * -(q ^ 5) = q ^ 6 by ring] at he1
  rw [show (-(q ^ 5)) ^ 2 = q ^ 10 by ring, show q ^ 4 * -(q ^ 5) = -(q ^ 9) by ring] at he4
  rw [show (-(q ^ 5)) ^ 2 = q ^ 10 by ring, show -(q ^ 5) * -(q ^ 5) = q ^ 10 by ring] at he5
  have hs1 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq10
  have hs5 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 5) hq10
  have hs9 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 9) hq10
  rw [show (q ^ 10) ^ 2 = q ^ 20 by ring] at hs1
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring] at hs5
  rw [show (q ^ 9) ^ 2 = q ^ 18 by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring] at hs9
  have h1 : TauCeti.qPochhammerInf q (q ^ 10) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 hq
  have h5 : TauCeti.qPochhammerInf (q ^ 5) (q ^ 10) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 (norm_pow_lt_one hq (by norm_num))
  have h9 : TauCeti.qPochhammerInf (q ^ 9) (q ^ 10) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 (norm_pow_lt_one hq (by norm_num))
  rw [he1, he4, he5, eulerE_def, hs1, hs5, hs9]
  field_simp [h1, h5, h9]

private lemma triple_AG_1_rogers {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersG (-q) +
        2 * q * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersH (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : Fin 3 → ℕ)]
    · simp [quadFormG3_def, eulerE_zero, rogersG_zero]
    · intro N hN
      have hpos : quadFormG3 (N 0) (N 1) (N 2) ≠ 0 := by
        intro hz
        simp only [quadFormG3_def, add_eq_zero, sq_eq_zero_iff] at hz
        rcases hz with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, _⟩, _⟩, _⟩
        apply hN; ext i; fin_cases i <;> simp [h0, h1, h2]
      simp [zero_pow hpos]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    have hnq2 : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hq2
    have h1 : TauCeti.qPochhammerInf (-1 * q) (q ^ 2) ≠ 0 := by
      rw [neg_one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq
    have h2 : TauCeti.qPochhammerInf (-1 * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [neg_one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq2
    have htr := transform_G3_general hq0 hq one_ne_zero one_ne_zero h1 h2
    simp only [one_pow, one_mul, mul_one, inv_one, neg_one_mul] at htr
    have hS1 :
        (∑' M : ℕ, q ^ (3 * M ^ 2) * TauCeti.qPochhammer (-q) (q ^ 2) M *
            TauCeti.qPochhammer (-q) (q ^ 2) M /
            (TauCeti.qPochhammer (-q) (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M))) =
          eulerE (-q) * rogersG (-q) / eulerE (q ^ 2) := by
      have hs19 := slater_19 hnq
      rw [show -(-q) = q by ring, show (-q) ^ 2 = q ^ 2 by ring,
        show (-q) ^ 4 = q ^ 4 by ring] at hs19
      have hrhs :
          (TauCeti.qPochhammerInf (q ^ 2) ((-q) ^ 5) *
              TauCeti.qPochhammerInf ((-q) ^ 3) ((-q) ^ 5) *
              TauCeti.qPochhammerInf ((-q) ^ 5) ((-q) ^ 5)) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
          eulerE (-q) * rogersG (-q) / eulerE (q ^ 2) := by
        rw [← eulerE_def (q ^ 2), ← eulerE_def ((-q) ^ 5),
          show TauCeti.qPochhammerInf (q ^ 2) ((-q) ^ 5) =
            TauCeti.qPochhammerInf ((-q) ^ 2) ((-q) ^ 5) by rw [neg_sq],
          qPochhammerInf_mul_mod5_G hnq]
      rw [← hrhs, ← hs19]
      refine tsum_congr fun M ↦ ?_
      have hne : TauCeti.qPochhammer (-q) (q ^ 2) M ≠ 0 := qPochhammer_ne_zero_of_norm hnq hq2 M
      have hsign : (-1 : ℂ) ^ M * (-q) ^ (3 * M ^ 2) = q ^ (3 * M ^ 2) := by
        rw [neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add]
        have hev : Even (M + 3 * M ^ 2) := by
          rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k + 6 * k ^ 2, by ring⟩
          · exact ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
        rw [hev.neg_one_pow, one_mul]
      rw [hsign, qPochhammer_sq_two_mul]; field_simp [hne]
    have hS2 :
        (∑' M : ℕ, (1 + 1 : ℂ) * q ^ (3 * M ^ 2 + 3 * M + 1) *
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M *
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M /
            (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1))) =
          2 * q * (eulerE (q ^ 4) * rogersH (q ^ 4) / eulerE (q ^ 2)) := by
      have hs44 := slater_44 hq2
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 8 = q ^ 16 by ring,
        show (q ^ 2) ^ 10 = q ^ 20 by ring] at hs44
      have hrhs :
          (TauCeti.qPochhammerInf (q ^ 4) (q ^ 20) *
              TauCeti.qPochhammerInf (q ^ 16) (q ^ 20) *
              TauCeti.qPochhammerInf (q ^ 20) (q ^ 20)) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
          eulerE (q ^ 4) * rogersH (q ^ 4) / eulerE (q ^ 2) := by
        have hH := qPochhammerInf_mul_mod5_H hq4
        rw [show (q ^ 4) ^ 4 = q ^ 16 by ring, show (q ^ 4) ^ 5 = q ^ 20 by ring] at hH
        rw [← eulerE_def (q ^ 20), hH, ← eulerE_def (q ^ 2)]
      rw [← hrhs, ← hs44, ← tsum_mul_left]
      refine tsum_congr fun M ↦ ?_
      have hne : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M ≠ 0 :=
        qPochhammer_ne_zero_of_norm hnq2 hq2 M
      have hexp : q ^ (3 * M ^ 2 + 3 * M + 1) = q * (q ^ 2) ^ ((3 * M ^ 2 + 3 * M) / 2) := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        have hev : 2 ∣ 3 * M ^ 2 + 3 * M := by
          rw [show 3 * M ^ 2 + 3 * M = 3 * (M * (M + 1)) by ring]
          exact dvd_mul_of_dvd_right (Nat.even_mul_succ_self M).two_dvd 3
        omega
      rw [qPochhammer_sq_two_mul_succ, hexp]
      field_simp [hne]; ring
    rw [htr, hS1, hS2, qPochhammerInf_neg_odd hq, qPochhammerInf_neg_self hq2,
      show (q ^ 2) ^ 2 = q ^ 4 by ring, eulerE_neg_eq hq]
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
    field_simp [hE1, hE2, hE4]

/-- Section 3.3 (`\eqref{eq:triple-AG-1}`): Kac–Peterson product representation of the untwisted
$\mathbf{G}_3$ triple sum for $\lVert q \rVert < 1$. -/
theorem triple_AG_1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      eulerE (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 10) *
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 10) * eulerE (q ^ 10)) *
        (TauCeti.qPochhammerInf (q ^ 6) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 20)) /
        (eulerE q * eulerE (q ^ 4) *
          (TauCeti.qPochhammerInf (q ^ 3) (q ^ 10) *
            TauCeti.qPochhammerInf (q ^ 5) (q ^ 10) *
            TauCeti.qPochhammerInf (q ^ 7) (q ^ 10))) +
      2 * q * eulerE (q ^ 4) *
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 20) * eulerE (q ^ 20)) /
        eulerE (q ^ 2) ^ 2 := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 := qPochhammerInf_mul_mod5_G hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -(q ^ 3) by ring,
    show (-q) ^ 5 = -(q ^ 5) by ring, eulerE_def (-(q ^ 5)), slater19_neg_product hq] at h1
  have h2 := qPochhammerInf_mul_mod5_H hq4
  rw [show (q ^ 4) ^ 4 = q ^ 16 by ring, show (q ^ 4) ^ 5 = q ^ 20 by ring] at h2
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  rw [triple_AG_1_rogers hq]
  have hA : eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersG (-q) =
      eulerE (q ^ 2) / (eulerE q * eulerE (q ^ 4)) * (eulerE (-q) * rogersG (-q)) := by
    rw [eulerE_neg_eq hq]; field_simp [hE1, hE2, hE4]
  rw [hA, ← h1]
  have hB : 2 * q * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersH (q ^ 4) =
      2 * q * eulerE (q ^ 4) * (eulerE (q ^ 4) * rogersH (q ^ 4)) / eulerE (q ^ 2) ^ 2 := by ring
  rw [hB, ← h2]; ring

/-- Section 3.3 (`\eqref{eq:G-modular-eqn}`): Rogers–Ramanujan $G$-function modular identity
for $\lVert q \rVert < 1$. -/
theorem rogersG_modular_eqn {q : ℂ} (hq : ‖q‖ < 1) :
    (eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2)) *
        rogersG (-q) * rogersG (q ^ 4) -
      (eulerE q ^ 2 / eulerE (q ^ 2) ^ 2) * rogersG q * rogersG (q ^ 4) =
      2 * q * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2 := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hp := rogers_ramanujan_prod_add hq
  have hm := rogers_ramanujan_prod_sub hq
  have hpn := rogers_ramanujan_prod_add hnq
  have hmn := rogers_ramanujan_prod_sub hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring, eulerE_neg_eq hq] at hpn
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 5 = -(q ^ 5) by ring, show (-q) ^ 10 = q ^ 10 by ring,
    show (-q) ^ 20 = q ^ 20 by ring, eulerE_neg_eq hq5,
    show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring] at hmn
  have hG : rogersG q * rogersG (q ^ 4) =
      (eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) +
        eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 2) * eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2)) / 2 := by
    linear_combination (hp + hm) / 2
  have hGn : rogersG (-q) * rogersG (q ^ 4) =
      (eulerE (q ^ 2) ^ 4 / ((eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4))) ^ 2 *
          eulerE (q ^ 4) ^ 2) +
        eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 2) *
          (eulerE (q ^ 10) ^ 3 / (eulerE (q ^ 5) * eulerE (q ^ 20))) ^ 2 *
          eulerE (q ^ 20) ^ 2)) / 2 := by
    linear_combination (hpn + hmn) / 2
  have hmod := modular_equation_deg5 hq
  rw [ramanujanPhi_eq_prod hq, ramanujanPhi_neg_eq_prod hq5,
    ramanujanPhi_neg_eq_prod hq, ramanujanPhi_eq_prod hq5,
    show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring] at hmod
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE5 : eulerE (q ^ 5) ≠ 0 := eulerE_ne_zero hq5
  have hE10 : eulerE (q ^ 10) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE20 : eulerE (q ^ 20) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hlhs :
      eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * (rogersG (-q) * rogersG (q ^ 4)) -
        eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * (rogersG q * rogersG (q ^ 4)) =
      (eulerE (q ^ 2) ^ 5 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) *
          (eulerE (q ^ 5) ^ 2 / eulerE (q ^ 10)) -
        eulerE q ^ 2 / eulerE (q ^ 2) *
          (eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2))) /
        (2 * eulerE (q ^ 2) ^ 2) := by
    rw [hG, hGn]; field_simp [hE1, hE2, hE4, hE5, hE10, hE20]; ring
  calc
    eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersG (-q) * rogersG (q ^ 4) -
        eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG q * rogersG (q ^ 4)
      = eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) *
          (rogersG (-q) * rogersG (q ^ 4)) -
        eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * (rogersG q * rogersG (q ^ 4)) := by ring
    _ = (4 * q * eulerE (q ^ 4) * eulerE (q ^ 20)) / (2 * eulerE (q ^ 2) ^ 2) := by
        rw [hlhs, hmod]
    _ = 2 * q * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2 := by ring

/-- Section 3.3 (`\eqref{eq:triple-AG-1-2}`) and Appendix C, Theorem 1(a): untwisted
$\mathbf{G}_3$ triple Rogers–Ramanujan identity for $\lVert q \rVert < 1$. -/
theorem triple_AG_1_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      eulerE q * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * eulerE (q ^ 5)) / eulerE (q ^ 2) ^ 2 +
      4 * q * eulerE (q ^ 4) * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 20) * eulerE (q ^ 20)) / eulerE (q ^ 2) ^ 2 := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hG4 : rogersG (q ^ 4) ≠ 0 := rogersG_ne_zero hq4
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hGH := rogersG_mul_rogersH hq4
  rw [show (q ^ 4) ^ 5 = q ^ 20 by ring] at hGH
  have hmod := rogersG_modular_eqn hq
  have hdiff :
      eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersG (-q) -
        eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG q =
      2 * q * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersH (q ^ 4) := by
    apply mul_right_cancel₀ hG4
    calc
      (eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersG (-q) -
          eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG q) * rogersG (q ^ 4)
        = 2 * q * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2 := by
          linear_combination hmod
      _ = 2 * q * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * (rogersG (q ^ 4) * rogersH (q ^ 4)) :=
          by rw [hGH]; field_simp [hE2, hE4]
      _ = 2 * q * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersH (q ^ 4) *
          rogersG (q ^ 4) := by ring
  have h1 := qPochhammerInf_mul_mod5_G hq
  have h2 := qPochhammerInf_mul_mod5_H hq4
  rw [show (q ^ 4) ^ 4 = q ^ 16 by ring, show (q ^ 4) ^ 5 = q ^ 20 by ring] at h2
  rw [triple_AG_1_rogers hq, h1, h2]
  linear_combination hdiff

private lemma triple_AG_2_rogers {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersH (-q) +
        2 * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0
    let S : Finset (Fin 3 → ℕ) := {![0, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    rw [tsum_eq_sum (s := S)]
    · dsimp only [S]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [quadFormG3_def, eulerE_zero, rogersG_zero, rogersH_zero]
      norm_num
    · intro N hN
      have hpos : quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2 ≠ 0 := by
        intro hz
        have hle : N 1 + N 2 ≤ quadFormG3 (N 0) (N 1) (N 2) := by
          simp only [quadFormG3_def]
          have : N 1 ≤ N 1 ^ 2 := by nlinarith
          have : N 2 ≤ N 2 ^ 2 := by nlinarith
          omega
        have heq : quadFormG3 (N 0) (N 1) (N 2) = N 1 + N 2 := by omega
        simp only [quadFormG3_def] at heq
        have hN0 : N 0 = 0 := by nlinarith
        have hN1 : N 1 ≤ 1 := by nlinarith
        have hN2 : N 2 ≤ 1 := by nlinarith
        have hN12 : N 1 * N 2 = 0 := by nlinarith
        apply hN
        have hvec : N = ![N 0, N 1, N 2] := by ext i; fin_cases i <;> rfl
        rw [hvec, hN0]
        interval_cases (N 1) <;> interval_cases (N 2) <;> first | omega | decide
      simp [zero_pow hpos]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    have hnq2 : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hq2
    have h1 : TauCeti.qPochhammerInf (-1 * q) (q ^ 2) ≠ 0 := by
      rw [neg_one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq
    have h2 : TauCeti.qPochhammerInf (-1 * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [neg_one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq2
    have htr := transform_G3_general (z₁ := 1) (z₂ := q⁻¹) (z₃ := q⁻¹) hq0 hq
      (inv_ne_zero hq0) (inv_ne_zero hq0) h1 h2
    simp only [one_pow, one_mul, inv_inv, inv_mul_cancel₀ hq0, mul_inv_cancel₀ hq0,
      neg_mul] at htr
    have hlhs_eq :
        (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
             TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
             TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
          ∑' N : Fin 3 → ℕ, (q⁻¹) ^ (N 1) * (q⁻¹) ^ (N 2) *
            q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
             TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
             TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2)) := by
      refine tsum_congr fun N ↦ ?_
      congr 1
      have hle : N 1 + N 2 ≤ quadFormG3 (N 0) (N 1) (N 2) := by
        simp only [quadFormG3_def]
        have : N 1 ≤ N 1 ^ 2 := by nlinarith
        have : N 2 ≤ N 2 ^ 2 := by nlinarith
        omega
      rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_neg, ← zpow_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1; omega
    have hS1 :
        (∑' M : ℕ, (q⁻¹) ^ M * (q⁻¹) ^ M * q ^ (3 * M ^ 2) *
            TauCeti.qPochhammer (-q) (q ^ 2) M * TauCeti.qPochhammer (-q) (q ^ 2) M /
            (TauCeti.qPochhammer (-q) (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M))) =
          eulerE (-q) * rogersH (-q) / eulerE (q ^ 2) := by
      have hs15 := slater_15 hnq
      rw [show -(-q) = q by ring, show (-q) ^ 2 = q ^ 2 by ring,
        show (-q) ^ 4 = q ^ 4 by ring] at hs15
      have hrhs :
          (TauCeti.qPochhammerInf (-q) ((-q) ^ 5) *
              TauCeti.qPochhammerInf (q ^ 4) ((-q) ^ 5) *
              TauCeti.qPochhammerInf ((-q) ^ 5) ((-q) ^ 5)) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
          eulerE (-q) * rogersH (-q) / eulerE (q ^ 2) := by
        rw [← eulerE_def (q ^ 2), ← eulerE_def ((-q) ^ 5),
          show TauCeti.qPochhammerInf (q ^ 4) ((-q) ^ 5) =
            TauCeti.qPochhammerInf ((-q) ^ 4) ((-q) ^ 5) by ring_nf,
          qPochhammerInf_mul_mod5_H hnq]
      rw [← hrhs, ← hs15]
      refine tsum_congr fun M ↦ ?_
      have hne : TauCeti.qPochhammer (-q) (q ^ 2) M ≠ 0 := qPochhammer_ne_zero_of_norm hnq hq2 M
      have hnum : (q⁻¹) ^ M * (q⁻¹) ^ M * q ^ (3 * M ^ 2) =
          (-1 : ℂ) ^ M * (-q) ^ (3 * M ^ 2 - 2 * M) := by
        have hle : 2 * M ≤ 3 * M ^ 2 := by nlinarith
        have hpow : (q⁻¹) ^ M * (q⁻¹) ^ M * q ^ (3 * M ^ 2) = q ^ (3 * M ^ 2 - 2 * M) := by
          rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
            ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1; omega
        rw [hpow, neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add]
        have hev : Even (M + (3 * M ^ 2 - 2 * M)) := by
          have hz : ((M + (3 * M ^ 2 - 2 * M) : ℕ) : ℤ) = (M : ℤ) * (3 * (M : ℤ) - 1) := by
            push_cast [Nat.cast_sub hle]; ring
          rw [← Int.even_natCast, hz]
          rcases Int.even_or_odd (M : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (3 * (M : ℤ) - 1), by rw [hr]; ring⟩
          · exact ⟨(M : ℤ) * (3 * r + 1), by rw [hr]; ring⟩
        rw [hev.neg_one_pow, one_mul]
      rw [hnum, qPochhammer_sq_two_mul]; field_simp [hne]
    have hS2 :
        (∑' M : ℕ, (q⁻¹ + q⁻¹) * (q⁻¹) ^ M * (q⁻¹) ^ M * q ^ (3 * M ^ 2 + 3 * M + 1) *
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M *
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M /
            (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1))) =
          2 * (eulerE (q ^ 4) * rogersG (q ^ 4) / eulerE (q ^ 2)) := by
      have hs46 := slater_46 hq2
      rw [show (q ^ 2) ^ 4 = q ^ 8 by ring, show (q ^ 2) ^ 6 = q ^ 12 by ring,
        show (q ^ 2) ^ 10 = q ^ 20 by ring] at hs46
      have hrhs :
          (TauCeti.qPochhammerInf (q ^ 8) (q ^ 20) *
              TauCeti.qPochhammerInf (q ^ 12) (q ^ 20) *
              TauCeti.qPochhammerInf (q ^ 20) (q ^ 20)) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
          eulerE (q ^ 4) * rogersG (q ^ 4) / eulerE (q ^ 2) := by
        have hG := qPochhammerInf_mul_mod5_G hq4
        rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring,
          show (q ^ 4) ^ 5 = q ^ 20 by ring] at hG
        rw [← eulerE_def (q ^ 20), hG, ← eulerE_def (q ^ 2)]
      rw [← hrhs, ← hs46, ← tsum_mul_left]
      refine tsum_congr fun M ↦ ?_
      have hne : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) M ≠ 0 :=
        qPochhammer_ne_zero_of_norm hnq2 hq2 M
      have hnum : (q⁻¹ + q⁻¹) * (q⁻¹) ^ M * (q⁻¹) ^ M * q ^ (3 * M ^ 2 + 3 * M + 1) =
          2 * (q ^ 2) ^ ((3 * M ^ 2 + M) / 2) := by
        have hev : 2 ∣ 3 * M ^ 2 + M := by
          rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨6 * k ^ 2 + k, by ring⟩
          · exact ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
        have h2e : 2 * ((3 * M ^ 2 + M) / 2) = 3 * M ^ 2 + M := Nat.mul_div_cancel' hev
        rw [← pow_mul, h2e, show (q⁻¹ + q⁻¹) = 2 * q⁻¹ by ring, inv_pow,
          show 2 * q⁻¹ * (q ^ M)⁻¹ * (q ^ M)⁻¹ * q ^ (3 * M ^ 2 + 3 * M + 1) =
            2 * (q ^ (-1 : ℤ) * q ^ (-(M : ℤ)) * q ^ (-(M : ℤ)) *
              q ^ ((3 * M ^ 2 + 3 * M + 1 : ℕ) : ℤ)) by
            simp only [zpow_neg, zpow_one, zpow_natCast]; ring,
          ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_natCast]
        congr 2; push_cast; ring
      rw [qPochhammer_sq_two_mul_succ, hnum]
      field_simp [hne]
    rw [hlhs_eq, htr, hS1, hS2, qPochhammerInf_neg_odd hq, qPochhammerInf_neg_self hq2,
      show (q ^ 2) ^ 2 = q ^ 4 by ring, eulerE_neg_eq hq]
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
    field_simp [hE1, hE2, hE4]

/-- Section 3.3 (`\eqref{eq:triple-AG-2}`): Kac–Peterson product representation of the twisted
$\mathbf{G}_3$ triple sum for $\lVert q \rVert < 1$. -/
theorem triple_AG_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      eulerE (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 10) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 10) * eulerE (q ^ 10)) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 18) (q ^ 20)) /
        (eulerE q * eulerE (q ^ 4) *
          (TauCeti.qPochhammerInf q (q ^ 10) *
            TauCeti.qPochhammerInf (q ^ 5) (q ^ 10) *
            TauCeti.qPochhammerInf (q ^ 9) (q ^ 10))) +
      2 * eulerE (q ^ 4) *
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 12) (q ^ 20) * eulerE (q ^ 20)) /
        eulerE (q ^ 2) ^ 2 := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 := qPochhammerInf_mul_mod5_H hnq
  rw [show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 5 = -(q ^ 5) by ring,
    eulerE_def (-(q ^ 5)), slater15_neg_product hq] at h1
  have h2 := qPochhammerInf_mul_mod5_G hq4
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring,
    show (q ^ 4) ^ 5 = q ^ 20 by ring] at h2
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  rw [triple_AG_2_rogers hq]
  have hA : eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersH (-q) =
      eulerE (q ^ 2) / (eulerE q * eulerE (q ^ 4)) * (eulerE (-q) * rogersH (-q)) := by
    rw [eulerE_neg_eq hq]; field_simp [hE1, hE2, hE4]
  rw [hA, ← h1]
  have hB : 2 * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG (q ^ 4) =
      2 * eulerE (q ^ 4) * (eulerE (q ^ 4) * rogersG (q ^ 4)) / eulerE (q ^ 2) ^ 2 := by ring
  rw [hB, ← h2]; ring

/-- Section 3.3 (`\eqref{eq:H-modular-eqn}`): Rogers–Ramanujan $H$-function modular identity
for $\lVert q \rVert < 1$. -/
theorem rogersH_modular_eqn {q : ℂ} (hq : ‖q‖ < 1) :
    (eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2)) *
        rogersH (-q) * rogersH (q ^ 4) +
      (eulerE q ^ 2 / eulerE (q ^ 2) ^ 2) * rogersH q * rogersH (q ^ 4) =
      2 * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [eulerE_zero, rogersH_zero]; norm_num
  · have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hp := rogers_ramanujan_prod_add hq
    have hm := rogers_ramanujan_prod_sub hq
    have hpn := rogers_ramanujan_prod_add hnq
    have hmn := rogers_ramanujan_prod_sub hnq
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring, eulerE_neg_eq hq] at hpn
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
      show (-q) ^ 5 = -(q ^ 5) by ring, show (-q) ^ 10 = q ^ 10 by ring,
      show (-q) ^ 20 = q ^ 20 by ring, eulerE_neg_eq hq5,
      show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring] at hmn
    have hH : 2 * q * (rogersH q * rogersH (q ^ 4)) =
        eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) -
          eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 2) * eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2) := by
      linear_combination hp - hm
    have hHn : 2 * q * (rogersH (-q) * rogersH (q ^ 4)) =
        eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 2) *
            (eulerE (q ^ 10) ^ 3 / (eulerE (q ^ 5) * eulerE (q ^ 20))) ^ 2 *
            eulerE (q ^ 20) ^ 2) -
          eulerE (q ^ 2) ^ 4 / ((eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4))) ^ 2 *
            eulerE (q ^ 4) ^ 2) := by
      linear_combination hmn - hpn
    have hmod := modular_equation_deg5 hq
    rw [ramanujanPhi_eq_prod hq, ramanujanPhi_neg_eq_prod hq5,
      ramanujanPhi_neg_eq_prod hq, ramanujanPhi_eq_prod hq5,
      show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring] at hmod
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE5 : eulerE (q ^ 5) ≠ 0 := eulerE_ne_zero hq5
    have hE10 : eulerE (q ^ 10) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE20 : eulerE (q ^ 20) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hq0)
    calc
      2 * q * ((eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2)) *
            rogersH (-q) * rogersH (q ^ 4) +
          (eulerE q ^ 2 / eulerE (q ^ 2) ^ 2) * rogersH q * rogersH (q ^ 4))
        = eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) *
            (2 * q * (rogersH (-q) * rogersH (q ^ 4))) +
          eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * (2 * q * (rogersH q * rogersH (q ^ 4))) := by ring
      _ = (eulerE (q ^ 2) ^ 5 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) *
            (eulerE (q ^ 5) ^ 2 / eulerE (q ^ 10)) -
          eulerE q ^ 2 / eulerE (q ^ 2) *
            (eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2))) /
          eulerE (q ^ 2) ^ 2 := by
        rw [hH, hHn]; field_simp [hE1, hE2, hE4, hE5, hE10, hE20]; ring
      _ = 4 * q * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2 := by rw [hmod]
      _ = 2 * q * (2 * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2) := by ring

/-- Section 3.3 (`\eqref{eq:triple-AG-2-2}`) and Appendix C, Theorem 1(b): twisted
$\mathbf{G}_3$ triple Rogers–Ramanujan identity for $\lVert q \rVert < 1$. -/
theorem triple_AG_2_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
         TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      -(eulerE q * (TauCeti.qPochhammerInf q (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) * eulerE (q ^ 5)) / eulerE (q ^ 2) ^ 2) +
      4 * eulerE (q ^ 4) * (TauCeti.qPochhammerInf (q ^ 8) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 12) (q ^ 20) * eulerE (q ^ 20)) / eulerE (q ^ 2) ^ 2 := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hH4 : rogersH (q ^ 4) ≠ 0 := rogersH_ne_zero hq4
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hGH := rogersG_mul_rogersH hq4
  rw [show (q ^ 4) ^ 5 = q ^ 20 by ring] at hGH
  have hmod := rogersH_modular_eqn hq
  have hsum :
      eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersH (-q) +
        eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * rogersH q =
      2 * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG (q ^ 4) := by
    apply mul_right_cancel₀ hH4
    calc
      (eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) * rogersH (-q) +
          eulerE q ^ 2 / eulerE (q ^ 2) ^ 2 * rogersH q) * rogersH (q ^ 4)
        = 2 * eulerE (q ^ 4) * eulerE (q ^ 20) / eulerE (q ^ 2) ^ 2 := by
          linear_combination hmod
      _ = 2 * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * (rogersG (q ^ 4) * rogersH (q ^ 4)) :=
          by rw [hGH]; field_simp [hE2, hE4]
      _ = 2 * eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 2 * rogersG (q ^ 4) *
          rogersH (q ^ 4) := by ring
  have h1 := qPochhammerInf_mul_mod5_H hq
  have h2 := qPochhammerInf_mul_mod5_G hq4
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring,
    show (q ^ 4) ^ 5 = q ^ 20 by ring] at h2
  rw [triple_AG_2_rogers hq, h1, h2]
  linear_combination hsum

/-- Section 3.3, Theorem `\ref{th:sl3UCPF}` (`\eqref{eq:sl3untwi}`): untwisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_3)$. -/
theorem theorem_sl3UCPF_untwisted {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG3 0 (-1 / 20) τ = bSl3_200_200 τ + 3 * bSl3_200_011 τ := by
  set q := qPow (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq3 : q ^ 3 = qPow (3 / 2) τ := by rw [qPow_pow]; norm_num
  have hq4 : q ^ 4 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hq5 : q ^ 5 = qPow (5 / 2) τ := by rw [qPow_pow]; norm_num
  have hq16 : q ^ 16 = qPow 8 τ := by rw [qPow_pow]; norm_num
  have hq20 : q ^ 20 = qPow 10 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 3 → ℕ,
          qPow (ucpfExponent matrixG3 0 N) τ /
            ∏ i : Fin 3, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        ∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
           TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
           TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2)) := by
    refine tsum_congr fun N ↦ ?_
    rw [Fin.prod_univ_three, hq2, ucpfExponent_def, sum_matrixG3_eq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [qPow_pow, mul_comm (1 / 2 : ℚ)]
  rw [ucpf_def, hsum, triple_AG_1_2 hq, bSl3_200_200_def, bSl3_200_011_def,
    eta_eq_qPow_mul_eulerE hτ, ← hq2]
  simp only [eulerE_def, hq2, hq3, hq4, hq5, hq16, hq20, zpow_neg, zpow_ofNat]
  have hp1 : qPow (-1 / 20) τ = (qPow (1 / 24) τ ^ 2)⁻¹ * qPow (1 / 30) τ := by
    rw [qPow_pow, ← qPow_neg, ← qPow_add]; congr 1; norm_num
  have hp2 : qPow (-1 / 20) τ * q = (qPow (1 / 24) τ ^ 2)⁻¹ * qPow (8 / 15) τ := by
    dsimp only [q]; rw [qPow_pow, ← qPow_neg, ← qPow_add, ← qPow_add]; congr 1; norm_num
  have hp3 : qPow (1 / 30) τ * q = qPow (8 / 15) τ := by
    dsimp only [q]; rw [← qPow_add]; congr 1; norm_num
  have hmul : (qPow (1 / 24) τ * TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ)) ^ 2 =
      qPow (1 / 24) τ ^ 2 * TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2 := by ring
  rw [hmul, mul_inv]
  linear_combination
    (TauCeti.qPochhammerInf q q * (TauCeti.qPochhammerInf (qPow 1 τ) (qPow (5 / 2) τ) *
      TauCeti.qPochhammerInf (qPow (3 / 2) τ) (qPow (5 / 2) τ) *
      TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow (5 / 2) τ)) /
      TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2) * hp1 +
    (4 * TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
      (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 10 τ) *
        TauCeti.qPochhammerInf (qPow 8 τ) (qPow 10 τ) *
        TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ)) /
      TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2) * hp2 -
    ((qPow (1 / 24) τ ^ 2)⁻¹ * (TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2)⁻¹ *
      TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
      (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 10 τ) *
        TauCeti.qPochhammerInf (qPow 8 τ) (qPow 10 τ) *
        TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ))) * hp3

/-- Section 3.3, Theorem `\ref{th:sl3UCPF}` (`\eqref{eq:sl3twi}`): twisted UCPF for
$\mathrm{PF}_2(\mathfrak{sl}_3)$. -/
theorem theorem_sl3UCPF_twisted {τ : ℂ} (hτ : 0 < τ.im) :
    ucpf matrixG3 ![0, 1 / 2, 1 / 2] (1 / 10 - 1 / 20) τ =
      bSl3_110_002 τ + 3 * bSl3_110_110 τ := by
  set q := qPow (1 / 2) τ
  have hq : ‖q‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hq2 : q ^ 2 = qPow 1 τ := by rw [qPow_pow]; norm_num
  have hq4 : q ^ 4 = qPow 2 τ := by rw [qPow_pow]; norm_num
  have hq5 : q ^ 5 = qPow (5 / 2) τ := by rw [qPow_pow]; norm_num
  have hq8 : q ^ 8 = qPow 4 τ := by rw [qPow_pow]; norm_num
  have hq12 : q ^ 12 = qPow 6 τ := by rw [qPow_pow]; norm_num
  have hq20 : q ^ 20 = qPow 10 τ := by rw [qPow_pow]; norm_num
  have hsum :
      (∑' N : Fin 3 → ℕ,
          qPow (ucpfExponent matrixG3 ![0, 1 / 2, 1 / 2] N) τ /
            ∏ i : Fin 3, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)) =
        ∑' N : Fin 3 → ℕ, q ^ (quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
           TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
           TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2)) := by
    refine tsum_congr fun N ↦ ?_
    rw [Fin.prod_univ_three, hq2, ucpfExponent_def, sum_matrixG3_eq, qPow_pow]
    congr 2
    have hle : N 1 + N 2 ≤ quadFormG3 (N 0) (N 1) (N 2) := by
      simp only [quadFormG3_def]
      have : N 1 ≤ N 1 ^ 2 := by nlinarith
      have : N 2 ≤ N 2 ^ 2 := by nlinarith
      omega
    have hsub : ((quadFormG3 (N 0) (N 1) (N 2) - N 1 - N 2 : ℕ) : ℚ) =
        (quadFormG3 (N 0) (N 1) (N 2) : ℚ) - (N 1 : ℚ) - (N 2 : ℚ) := by
      have h1 : N 1 ≤ quadFormG3 (N 0) (N 1) (N 2) := by omega
      have h2 : N 2 ≤ quadFormG3 (N 0) (N 1) (N 2) - N 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
    rw [hsub, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [ucpf_def, hsum, triple_AG_2_2 hq, bSl3_110_002_def, bSl3_110_110_def,
    eta_eq_qPow_mul_eulerE hτ, ← hq2]
  simp only [eulerE_def, hq2, hq4, hq5, hq8, hq12, hq20, zpow_neg, zpow_ofNat]
  have hp : qPow (1 / 10 - 1 / 20) τ = (qPow (1 / 24) τ ^ 2)⁻¹ * qPow (2 / 15) τ := by
    rw [qPow_pow, ← qPow_neg, ← qPow_add]; congr 1; norm_num
  have hmul : (qPow (1 / 24) τ * TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ)) ^ 2 =
      qPow (1 / 24) τ ^ 2 * TauCeti.qPochhammerInf (qPow 1 τ) (qPow 1 τ) ^ 2 := by ring
  rw [hmul, mul_inv, hp]
  ring

end Sl3UCPF

end Papers.arxiv_2403_03464
