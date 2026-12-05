module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mark L. Lewis and Shannon M. Tefft, "The Period of Ducci
Cycles on \mathbb{Z}_{2^l} for Tuples of Length 2^k", arXiv:2401.17502 (August
2024 source), https://arxiv.org/abs/2401.17502. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2401_17502/README.md. -/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Binomial Coefficients Modulo Powers of Two

Formalization of the Section 4 binomial coefficient congruences modulo $2$, $4$, and $8$ from
Mark L. Lewis and Shannon M. Tefft, *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for
Tuples of Length $2^k$* (`main.tex`, `arXiv:2401.17502`,
August 2024).

## Main declarations

- `Ducci.even_choose_two_pow`: `Even ((2 ^ j).choose t)` for `t ≠ 0` and `t < 2 ^ j`.
- `Ducci.choose_two_pow_half_modEq_two_of_one_le`:
  `(2 ^ j).choose (2 ^ (j - 1)) ≡ 2 [MOD 4]` for `1 ≤ j`.
- `Ducci.choose_two_pow_half_modEq_two`:
  `(2 ^ j).choose (2 ^ (j - 1)) ≡ 2 [MOD 4]` for `2 ≤ j`.
- `Ducci.choose_two_pow_modEq_zero_mod_four`:
  `(2 ^ j).choose t ≡ 0 [MOD 4]` for `2 ≤ j` and `t ≠ 0, 2 ^ (j - 1), 2 ^ j`.
- `Ducci.choose_two_pow_half_modEq_six`:
  `(2 ^ j).choose (2 ^ (j - 1)) ≡ 6 [MOD 8]` for `2 ≤ j`.
- `Ducci.odd_choose_two_pow_sub_one`:
  `Odd ((2 ^ j - 1).choose t)` for `t ≤ 2 ^ j - 1`.
- `Ducci.choose_two_pow_sub_one_half_modEq_three`:
  `(2 ^ j - 1).choose (2 ^ (j - 1)) ≡ 3 [MOD 4]` for `2 ≤ j`.

## Source correspondence

- Fine's parity criterion (`main.tex`, line 384): `Ducci.even_choose_two_pow`.
- `\label{middlebinomcoeff}` (`main.tex`, lines 385–393):
  `Ducci.choose_two_pow_half_modEq_two` (strengthened for `1 ≤ j` as
  `Ducci.choose_two_pow_half_modEq_two_of_one_le`).
- `\label{binomcoeffmod4}` (`main.tex`, lines 395–417):
  `Ducci.choose_two_pow_modEq_zero_mod_four`.
- `\label{middlebinomcoeffpt2}` (`main.tex`, lines 421–435):
  `Ducci.choose_two_pow_half_modEq_six`.
- `\label{alloddbinomcoeff}` (`main.tex`, lines 438–440):
  `Ducci.odd_choose_two_pow_sub_one`.
- `\label{binomcoeff_3mod4}` (`main.tex`, lines 444–461):
  `Ducci.choose_two_pow_sub_one_half_modEq_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Ducci

/-- Every proper interior binomial coefficient `(2 ^ j).choose t` (`t ≠ 0`, `t < 2 ^ j`) is
even. -/
theorem even_choose_two_pow {j t : ℕ} (ht0 : t ≠ 0) (ht : t < 2 ^ j) :
    Even ((2 ^ j).choose t) := by
  have hv_le : 2 ^ t.factorization 2 ≤ t :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (Nat.ordProj_dvd t 2)
  have hv_lt : t.factorization 2 < j :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hv_le.trans_lt ht)
  have hfac : ((2 ^ j).choose t).factorization 2 = j - t.factorization 2 :=
    Nat.factorization_choose_prime_pow Nat.prime_two ht.le ht0
  have hne : (2 ^ j).choose t ≠ 0 := Nat.choose_ne_zero ht.le
  exact even_iff_two_dvd.mpr
    ((Nat.prime_two.dvd_iff_one_le_factorization hne).mpr (by omega))

/-- For `1 ≤ j`, the middle binomial coefficient `(2 ^ j).choose (2 ^ (j - 1))` is congruent to
`2` modulo `4`. -/
theorem choose_two_pow_half_modEq_two_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    (2 ^ j).choose (2 ^ (j - 1)) ≡ 2 [MOD 4] := by
  set m := 2 ^ (j - 1)
  have hm_pos : 0 < m := Nat.pow_pos (by decide)
  have hj_eq : 2 ^ j = 2 * m := by
    rw [show j = (j - 1) + 1 by omega, pow_succ']
  rw [hj_eq, ← Nat.sum_range_choose_sq m, Finset.sum_range_succ, Nat.choose_self, one_pow]
  have hsplit : ∑ i ∈ Finset.range m, (m.choose i) ^ 2 =
      (∑ i ∈ Finset.range (m - 1), (m.choose (i + 1)) ^ 2) + (m.choose 0) ^ 2 := by
    nth_rw 1 [show m = (m - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
  rw [hsplit, Nat.choose_zero_right, one_pow]
  have hdvd : 4 ∣ ∑ i ∈ Finset.range (m - 1), (m.choose (i + 1)) ^ 2 := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi_lt : i + 1 < 2 ^ (j - 1) := by
      have hi' : i < m - 1 := Finset.mem_range.mp hi
      dsimp only [m] at hi' ⊢
      omega
    obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (even_choose_two_pow (by omega) hi_lt)
    exact ⟨q ^ 2, by rw [hq]; ring⟩
  obtain ⟨K, hK⟩ := hdvd
  rw [hK]
  exact Nat.modEq_of_dvd (by push_cast; exact ⟨-(K : ℤ), by ring⟩)

/-- For `2 ≤ j`, the middle binomial coefficient `(2 ^ j).choose (2 ^ (j - 1))` is congruent to
`2` modulo `4`. -/
theorem choose_two_pow_half_modEq_two {j : ℕ} (hj : 2 ≤ j) :
    (2 ^ j).choose (2 ^ (j - 1)) ≡ 2 [MOD 4] :=
  choose_two_pow_half_modEq_two_of_one_le (by omega)

/-- For `2 ≤ j` and any `t` distinct from `0`, `2 ^ (j - 1)`, and `2 ^ j`, `(2 ^ j).choose t` is
divisible by `4`. This also holds for `2 ^ j < t`, where the binomial coefficient vanishes. -/
theorem choose_two_pow_modEq_zero_mod_four {j t : ℕ} (hj : 2 ≤ j)
    (ht0 : t ≠ 0) (ht1 : t ≠ 2 ^ (j - 1)) (ht2 : t ≠ 2 ^ j) :
    (2 ^ j).choose t ≡ 0 [MOD 4] := by
  rcases lt_or_gt_of_ne ht2 with ht | ht
  · have hv_le : 2 ^ t.factorization 2 ≤ t :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (Nat.ordProj_dvd t 2)
    have hv_lt : t.factorization 2 < j :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hv_le.trans_lt ht)
    have hv_ne : t.factorization 2 ≠ j - 1 := by
      intro hveq
      have hdvd : 2 ^ (j - 1) ∣ t := hveq ▸ Nat.ordProj_dvd t 2
      obtain ⟨q, rfl⟩ := hdvd
      have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow] at ht
      have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left ht
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun hq0 ↦ ht0 (by simp [hq0]))
      have hq1 : q = 1 := by omega
      exact ht1 (by simp [hq1])
    have hfac : ((2 ^ j).choose t).factorization 2 = j - t.factorization 2 :=
      Nat.factorization_choose_prime_pow Nat.prime_two ht.le ht0
    have hne : (2 ^ j).choose t ≠ 0 := Nat.choose_ne_zero ht.le
    have h4 : 2 ^ 2 ∣ (2 ^ j).choose t :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by omega)
    exact Nat.modEq_zero_iff_dvd.mpr h4
  · rw [Nat.choose_eq_zero_of_lt ht]

/-- For `2 ≤ j`, the middle binomial coefficient `(2 ^ j).choose (2 ^ (j - 1))` is congruent to
`6` modulo `8`. -/
theorem choose_two_pow_half_modEq_six {j : ℕ} (hj : 2 ≤ j) :
    (2 ^ j).choose (2 ^ (j - 1)) ≡ 6 [MOD 8] := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    set m := 2 ^ k
    set h := 2 ^ (k - 1)
    have hk1 : 2 ^ (k + 1) = 2 * m := pow_succ' 2 k
    have hm_eq : m = 2 * h := by
      dsimp only [m, h]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hh_ge : 2 ≤ h := by
      have : 1 ≤ k - 1 := by omega
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) this
    have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hm_mem : m ∈ (Finset.range (m + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hh_mem : h ∈ ((Finset.range (m + 1)).erase 0).erase m :=
      Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [Nat.add_one_sub_one, hk1, ← Nat.sum_range_choose_sq m,
      ← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hm_mem,
      ← Finset.add_sum_erase _ _ hh_mem, Nat.choose_zero_right, Nat.choose_self, one_pow]
    have hrest_dvd : 8 ∣ ∑ i ∈ (((Finset.range (m + 1)).erase 0).erase m).erase h,
        (m.choose i) ^ 2 := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_erase] at hi
      have hi_ne_h : i ≠ 2 ^ (k - 1) := hi.1
      rw [Finset.mem_erase] at hi
      have hi_ne_m : i ≠ 2 ^ k := hi.2.1
      rw [Finset.mem_erase] at hi
      have hi_ne_0 : i ≠ 0 := hi.2.2.1
      obtain ⟨q, hq⟩ := Nat.modEq_zero_iff_dvd.mp
        (choose_two_pow_modEq_zero_mod_four hk hi_ne_0 hi_ne_h hi_ne_m)
      exact ⟨2 * q ^ 2, by rw [hq]; ring⟩
    have hrest_mod : (∑ i ∈ (((Finset.range (m + 1)).erase 0).erase m).erase h,
        (m.choose i) ^ 2) ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr hrest_dvd
    have hmid_mod : (m.choose h) ^ 2 ≡ 4 [MOD 8] :=
      (ih.pow 2).trans (by decide)
    have hsum : 1 + (1 + ((m.choose h) ^ 2 +
        ∑ i ∈ (((Finset.range (m + 1)).erase 0).erase m).erase h, (m.choose i) ^ 2)) ≡
        1 + (1 + (4 + 0)) [MOD 8] :=
      Nat.ModEq.rfl.add (Nat.ModEq.rfl.add (hmid_mod.add hrest_mod))
    simpa using hsum

/-- Every binomial coefficient `(2 ^ j - 1).choose t` with `t ≤ 2 ^ j - 1` is odd. -/
theorem odd_choose_two_pow_sub_one {j t : ℕ} (ht : t ≤ 2 ^ j - 1) :
    Odd ((2 ^ j - 1).choose t) := by
  induction j generalizing t with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp
  | succ j ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hmod : (2 ^ (j + 1) - 1) % 2 = 1 := by
      rw [pow_succ']
      omega
    have hdiv : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by
      rw [pow_succ']
      omega
    have hdiv_le : t / 2 ≤ 2 ^ j - 1 := by
      rw [pow_succ'] at ht
      omega
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := 2 ^ (j + 1) - 1) (k := t)
    rw [hmod, hdiv] at hlucas
    have h1 : Nat.choose 1 (t % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod <;> simp [hmod]
    rw [h1, one_mul] at hlucas
    rw [Nat.odd_iff, hlucas]
    exact Nat.odd_iff.mp (ih hdiv_le)

/-- For `2 ≤ j`, the binomial coefficient `(2 ^ j - 1).choose (2 ^ (j - 1))` is congruent to `3`
modulo `4`. -/
theorem choose_two_pow_sub_one_half_modEq_three {j : ℕ} (hj : 2 ≤ j) :
    (2 ^ j - 1).choose (2 ^ (j - 1)) ≡ 3 [MOD 4] := by
  set h := 2 ^ (j - 1)
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hj_eq : 2 ^ j = 2 * h := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpascal : (2 ^ j).choose h = (2 ^ j - 1).choose (h - 1) + (2 ^ j - 1).choose h :=
    Nat.choose_eq_choose_pred_add (Nat.two_pow_pos j) hh_pos
  have hsymm : (2 ^ j - 1).choose (h - 1) = (2 ^ j - 1).choose h := by
    have hle : h - 1 ≤ 2 ^ j - 1 := by
      rw [hj_eq]
      omega
    have hsub : 2 ^ j - 1 - (h - 1) = h := by
      rw [hj_eq]
      omega
    rw [← Nat.choose_symm hle, hsub]
  have hdouble : 2 * (2 ^ j - 1).choose h = (2 ^ j).choose h := by
    rw [hpascal, hsymm, two_mul]
  have hmod6 : 2 * (2 ^ j - 1).choose h ≡ 2 * 3 [MOD 2 * 4] := by
    rw [hdouble]
    exact choose_two_pow_half_modEq_six hj
  exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hmod6

end Ducci
