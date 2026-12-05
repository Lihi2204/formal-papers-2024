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

public import Papers.arxiv_2401_17502.General

import Mathlib.Tactic.Ring
import Papers.arxiv_2401_17502.BinomialModTwoPow

/-!
# Vanishing, Length, and Period of Ducci Sequences on $\mathbb{Z}_{2^l}^{2^k}$

Formalization of the Section 4 coefficient congruences and Section 1/4 main theorem and corollary
for tuples of length $n = 2^k$ over $\mathbb{Z}_{2^l}$ ($k, l \ge 1$) from Mark L. Lewis and
Shannon M. Tefft, *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$*
(`main.tex`, `arXiv:2401.17502`, August 2024).

## Main declarations

- **Coefficient congruences**:
  `Ducci.ducciCoeff_two_pow_half_sum_modEq_zero`,
  `Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero`,
  `Ducci.ducciCoeff_two_pow_mid_modEq_two_pow_pred`.
- **Iterates of the basic tuple**:
  `Ducci.ducciIterate_two_pow_basicTuple_eq_zero`,
  `Ducci.ducciIterate_two_pow_basicTuple_pred_ne_zero`.
- **Main theorem and vanishing corollary**:
  `Ducci.ducciMaxLen_two_pow`, `Ducci.ducciMaxPer_two_pow`,
  `Ducci.vanishes_two_pow`, `Ducci.ducciLen_two_pow_le`,
  `Ducci.ducciPer_two_pow_eq_one`, `Ducci.ducciCycleSubgroup_two_pow_eq_bot`.

## Source correspondence

- Section 4 (`\label{2coeffsumlemma1}`, lines 463–466):
  `Ducci.ducciCoeff_two_pow_half_sum_modEq_zero`.
- Section 4 (repaired `\label{2coeffsumlemma2}`, lines 498–501):
  `Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero`.
- Section 4 (Claim in the proof of `\label{MainThm}`, line 613):
  `Ducci.ducciCoeff_two_pow_mid_modEq_two_pow_pred`.
- Section 4 (proof of `\label{MainThm}`, lines 528–636):
  `Ducci.ducciIterate_two_pow_basicTuple_eq_zero`,
  `Ducci.ducciIterate_two_pow_basicTuple_pred_ne_zero`.
- Section 1 (`\label{MainThm}`, lines 85–87):
  `Ducci.ducciMaxLen_two_pow`, `Ducci.ducciMaxPer_two_pow`.
- Section 1 (unlabelled Corollary, lines 91–94):
  `Ducci.vanishes_two_pow`, `Ducci.ducciLen_two_pow_le`,
  `Ducci.ducciPer_two_pow_eq_one`, `Ducci.ducciCycleSubgroup_two_pow_eq_bot`.

## Formalization Notes

- Lemma `\label{2coeffsumlemma2}` (`main.tex`, lines 498–526): the statement omits the hypothesis
  $2 \le k$, which is needed for $l \cdot 2^{k-2}$ to be an integer and for the $k \ge 2$ binomial
  congruences; for $k = 1$ ($n = 2$), $a_{(l-1),s} + a_{(l-1),s-1} = 2^{l-1} \not\equiv 0
  \pmod{2^l}$. In the proof, line 519 omits a `+` sign, and at $l = 3$ individual separated
  summands in lines 519–522 are $\equiv 4 \pmod{8}$, cancelling modulo $8$ only when paired.
- Proof of `\label{MainThm}` (`main.tex`, lines 536, 560, 607): line 536 writes $k \ge 1$ for
  $k \ge 2$ after the separate $k = 1$ basis step; line 560 omits `+ 1` in the exclusion
  $i \ne 2^{k-1} + 1$ of $J$; and line 607 asserts that $h(1, s) = a_{2^{k-1}-1, s}$ is odd for
  all $s$, whereas $h(1, s) = 0$ for $2^{k-1} < s \le 2^k$.
-/

@[expose] public section

namespace Ducci

section AlgebraicHelpers

private noncomputable def halfShift (k : ℕ) : AddMonoidAlgebra ℤ (ZMod (2 ^ k)) :=
  AddMonoidAlgebra.single (2 ^ (k - 1) : ZMod (2 ^ k)) 1

private noncomputable def quarterShift (k : ℕ) : AddMonoidAlgebra ℤ (ZMod (2 ^ k)) :=
  AddMonoidAlgebra.single (2 ^ (k - 2) : ZMod (2 ^ k)) 1

private noncomputable def halfIdem (k : ℕ) : AddMonoidAlgebra ℤ (ZMod (2 ^ k)) :=
  1 + halfShift k

private lemma halfShift_add_self {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ (k - 1) : ZMod (2 ^ k)) + (2 ^ (k - 1) : ZMod (2 ^ k)) = 0 := by
  have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk]
  have hcast : ((2 ^ (k - 1) + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) =
      (2 ^ (k - 1) : ZMod (2 ^ k)) + (2 ^ (k - 1) : ZMod (2 ^ k)) := by
    push_cast
    rfl
  rw [← hcast, hpow, ZMod.natCast_self]

private lemma halfShift_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ (k - 1) : ZMod (2 ^ k)) ≠ 0 := by
  have hcast : ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = (2 ^ (k - 1) : ZMod (2 ^ k)) := by
    push_cast
    rfl
  rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos _)
    (Nat.pow_lt_pow_right (by decide) (by omega))

private lemma halfShift_mul_halfShift {k : ℕ} (hk : 1 ≤ k) :
    halfShift k * halfShift k = 1 := by
  rw [halfShift, AddMonoidAlgebra.single_mul_single, halfShift_add_self hk, mul_one,
    AddMonoidAlgebra.one_def]

private lemma quarterShift_mul_quarterShift {k : ℕ} (hk : 2 ≤ k) :
    quarterShift k * quarterShift k = halfShift k := by
  have hadd : (2 ^ (k - 2) : ZMod (2 ^ k)) + (2 ^ (k - 2) : ZMod (2 ^ k)) =
      (2 ^ (k - 1) : ZMod (2 ^ k)) := by
    have hpow : 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) := by
      rw [← two_mul, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have h1 : ((2 ^ (k - 2) + 2 ^ (k - 2) : ℕ) : ZMod (2 ^ k)) =
        (2 ^ (k - 2) : ZMod (2 ^ k)) + (2 ^ (k - 2) : ZMod (2 ^ k)) := by
      push_cast
      rfl
    have h2 : ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = (2 ^ (k - 1) : ZMod (2 ^ k)) := by
      push_cast
      rfl
    rw [← h1, hpow, h2]
  rw [quarterShift, halfShift, AddMonoidAlgebra.single_mul_single, hadd, mul_one]

private lemma halfIdem_mul_halfIdem {k : ℕ} (hk : 1 ≤ k) :
    halfIdem k * halfIdem k = 2 * halfIdem k := by
  calc
    halfIdem k * halfIdem k = (1 + halfShift k) * (1 + halfShift k) := rfl
    _ = 1 + 2 * halfShift k + halfShift k * halfShift k := by ring
    _ = 1 + 2 * halfShift k + 1 := by rw [halfShift_mul_halfShift hk]
    _ = 2 * (1 + halfShift k) := by ring
    _ = 2 * halfIdem k := rfl

private lemma one_add_three_mul_halfShift_mul_halfIdem {k : ℕ} (hk : 1 ≤ k) :
    (1 + 3 * halfShift k) * halfIdem k = 4 * halfIdem k := by
  calc
    (1 + 3 * halfShift k) * halfIdem k = (1 + 3 * halfShift k) * (1 + halfShift k) := rfl
    _ = 1 + 4 * halfShift k + 3 * (halfShift k * halfShift k) := by ring
    _ = 1 + 4 * halfShift k + 3 * 1 := by rw [halfShift_mul_halfShift hk]
    _ = 4 * (1 + halfShift k) := by ring
    _ = 4 * halfIdem k := rfl

private lemma quarterShift_pow (k l : ℕ) :
    quarterShift k ^ l = AddMonoidAlgebra.single ((l * 2 ^ (k - 2) : ℕ) : ZMod (2 ^ k)) 1 := by
  rw [quarterShift, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]
  congr 1
  push_cast
  ring

private lemma coeff_intCast_mul (k : ℕ) (z : ℤ)
    (x : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) (m : ZMod (2 ^ k)) :
    ((z : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) * x).coeff m = z * x.coeff m := by
  rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.coeff_single_zero_mul, Int.cast_id]

private lemma coeff_two_pow_mul (k l : ℕ) (x : AddMonoidAlgebra ℤ (ZMod (2 ^ k)))
    (m : ZMod (2 ^ k)) :
    ((2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l * x).coeff m = (2 : ℤ) ^ l * x.coeff m := by
  have hcast : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l =
      (((2 : ℤ) ^ l : ℤ) : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) := by
    push_cast
    rfl
  rw [hcast, coeff_intCast_mul]

private lemma single_intCast_mul (k : ℕ) (z : ℤ) (a : ZMod (2 ^ k)) (x : ℤ) :
    AddMonoidAlgebra.single a (z * x) =
      (z : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) * AddMonoidAlgebra.single a x := by
  rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add, Int.cast_id]

private lemma ducciGen_two_pow_half_split (k : ℕ) :
    (ducciGen (2 ^ k) ℤ) ^ (2 ^ (k - 1)) =
      halfIdem k + ∑ i ∈ Finset.range (2 ^ (k - 1) - 1),
        AddMonoidAlgebra.single ((i + 1 : ℕ) : ZMod (2 ^ k))
          ((2 ^ (k - 1)).choose (i + 1) : ℤ) := by
  set m := 2 ^ (k - 1)
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  rw [ducciGen_pow_eq_sum]
  rw [Finset.sum_range_succ', Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one,
    ← AddMonoidAlgebra.one_def]
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
  nth_rw 1 [hm_eq]
  rw [Finset.sum_range_succ]
  have htop : AddMonoidAlgebra.single ((m - 1 + 1 : ℕ) : ZMod (2 ^ k))
      ((m.choose (m - 1 + 1) : ℕ) : ℤ) = halfShift k := by
    rw [← hm_eq, Nat.choose_self, Nat.cast_one, halfShift]
    congr 1
    dsimp only [m]
    push_cast
    rfl
  rw [htop, halfIdem]
  ring

private lemma ducciGen_two_pow_half_mod_two (k : ℕ) :
    ∃ R : AddMonoidAlgebra ℤ (ZMod (2 ^ k)),
      (ducciGen (2 ^ k) ℤ) ^ (2 ^ (k - 1)) = halfIdem k + 2 * R := by
  refine ⟨∑ i ∈ Finset.range (2 ^ (k - 1) - 1),
      AddMonoidAlgebra.single ((i + 1 : ℕ) : ZMod (2 ^ k))
        (((2 ^ (k - 1)).choose (i + 1) / 2 : ℕ) : ℤ), ?_⟩
  rw [ducciGen_two_pow_half_split k, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i + 1 < 2 ^ (k - 1) := by
    have hi' := Finset.mem_range.mp hi
    omega
  have hdvd : 2 ∣ (2 ^ (k - 1)).choose (i + 1) :=
    even_iff_two_dvd.mp (even_choose_two_pow (by omega) hi_lt)
  have hmul : (2 ^ (k - 1)).choose (i + 1) = 2 * ((2 ^ (k - 1)).choose (i + 1) / 2) :=
    (Nat.mul_div_cancel' hdvd).symm
  conv_lhs => rw [hmul, Nat.cast_mul, Nat.cast_ofNat]
  rw [single_intCast_mul, Int.cast_ofNat]

private lemma ducciGen_two_pow_half_mod_four {k : ℕ} (hk : 2 ≤ k) :
    ∃ Q : AddMonoidAlgebra ℤ (ZMod (2 ^ k)),
      (ducciGen (2 ^ k) ℤ) ^ (2 ^ (k - 1)) = halfIdem k + 2 * quarterShift k + 4 * Q := by
  set m := 2 ^ (k - 1)
  set h := 2 ^ (k - 2)
  have hm_eq : m = 2 * h := by
    dsimp only [m, h]
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hmem : h - 1 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
  refine ⟨AddMonoidAlgebra.single (2 ^ (k - 2) : ZMod (2 ^ k))
        (((m.choose h - 2) / 4 : ℕ) : ℤ) +
      ∑ i ∈ (Finset.range (m - 1)).erase (h - 1),
        AddMonoidAlgebra.single ((i + 1 : ℕ) : ZMod (2 ^ k))
          ((m.choose (i + 1) / 4 : ℕ) : ℤ), ?_⟩
  rw [ducciGen_two_pow_half_split k, ← Finset.add_sum_erase _ _ hmem]
  have hmid_mod : m.choose h ≡ 2 [MOD 4] :=
    choose_two_pow_half_modEq_two_of_one_le (by omega)
  have hmid_eq : m.choose h = 2 + 4 * ((m.choose h - 2) / 4) := by
    change m.choose h % 4 = 2 % 4 at hmid_mod
    omega
  have hmid_term :
      AddMonoidAlgebra.single ((h - 1 + 1 : ℕ) : ZMod (2 ^ k)) (m.choose (h - 1 + 1) : ℤ) =
        2 * quarterShift k + 4 * AddMonoidAlgebra.single (2 ^ (k - 2) : ZMod (2 ^ k))
          (((m.choose h - 2) / 4 : ℕ) : ℤ) := by
    rw [Nat.sub_add_cancel hh_pos]
    have hcast_h : ((h : ℕ) : ZMod (2 ^ k)) = (2 ^ (k - 2) : ZMod (2 ^ k)) := by
      dsimp only [h]
      push_cast
      rfl
    rw [hcast_h]
    conv_lhs => rw [hmid_eq]
    push_cast
    rw [AddMonoidAlgebra.single_add, ← mul_one (2 : ℤ), single_intCast_mul, single_intCast_mul,
      Int.cast_ofNat, Int.cast_ofNat, quarterShift]
  have hrest_sum :
      ∑ i ∈ (Finset.range (m - 1)).erase (h - 1),
        AddMonoidAlgebra.single ((i + 1 : ℕ) : ZMod (2 ^ k)) (m.choose (i + 1) : ℤ) =
      4 * ∑ i ∈ (Finset.range (m - 1)).erase (h - 1),
        AddMonoidAlgebra.single ((i + 1 : ℕ) : ZMod (2 ^ k)) ((m.choose (i + 1) / 4 : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hi
    have hk3 : 2 ≤ k - 1 := by
      by_contra hlt
      have hk2 : k = 2 := by omega
      have hmem0 : m = 2 := by simp [m, hk2]
      have hh1 : h = 1 := by simp [h, hk2]
      omega
    have hmod4 : m.choose (i + 1) ≡ 0 [MOD 4] :=
      choose_two_pow_modEq_zero_mod_four hk3 (by omega)
        (by rw [show (k - 1) - 1 = k - 2 by omega]; exact by dsimp only [h] at hi; omega)
        (by omega)
    have h4 : m.choose (i + 1) = 4 * (m.choose (i + 1) / 4) :=
      (Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp hmod4)).symm
    conv_lhs => rw [h4, Nat.cast_mul, Nat.cast_ofNat]
    rw [single_intCast_mul, Int.cast_ofNat]
  rw [hmid_term, hrest_sum]
  ring

private lemma halfIdem_mul_ducciGen_two_pow_pow_dvd {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ U : AddMonoidAlgebra ℤ (ZMod (2 ^ k)),
      halfIdem k * (ducciGen (2 ^ k) ℤ) ^ (l * 2 ^ (k - 1)) =
        (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l * halfIdem k * U := by
  obtain ⟨R, hR⟩ := ducciGen_two_pow_half_mod_two k
  set G := (ducciGen (2 ^ k) ℤ) ^ (2 ^ (k - 1))
  have hEG : halfIdem k * G = 2 * halfIdem k * (1 + R) := by
    calc
      halfIdem k * G = halfIdem k * (halfIdem k + 2 * R) := by rw [hR]
      _ = halfIdem k * halfIdem k + 2 * halfIdem k * R := by ring
      _ = 2 * halfIdem k + 2 * halfIdem k * R := by rw [halfIdem_mul_halfIdem hk]
      _ = 2 * halfIdem k * (1 + R) := by ring
  have hpow : ∀ m, 1 ≤ m → ∃ U : AddMonoidAlgebra ℤ (ZMod (2 ^ k)),
      halfIdem k * G ^ m = (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ m * halfIdem k * U := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      exact ⟨1 + R, by rw [pow_one, pow_one, hEG]⟩
    | succ m hm ih =>
      obtain ⟨U, hU⟩ := ih
      refine ⟨(1 + R) * U, ?_⟩
      calc
        halfIdem k * G ^ (m + 1) = (halfIdem k * G ^ m) * G := by rw [pow_succ]; ring
        _ = ((2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ m * halfIdem k * U) * G := by rw [hU]
        _ = (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ m * (halfIdem k * G) * U := by ring
        _ = (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ m * (2 * halfIdem k * (1 + R)) * U := by
          rw [hEG]
        _ = (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1) * halfIdem k * ((1 + R) * U) := by
          rw [pow_succ]; ring
  rw [mul_comm l _, pow_mul]
  exact hpow l hl

private lemma ducciGen_two_pow_mul_half_decomp {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ S T : AddMonoidAlgebra ℤ (ZMod (2 ^ k)),
      (ducciGen (2 ^ k) ℤ) ^ (l * 2 ^ (k - 1)) =
        (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (l - 1) * quarterShift k ^ l *
            (1 + 3 * halfShift k) +
          (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l * halfIdem k * S +
          (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (l + 1) * T := by
  obtain ⟨Q, hQ⟩ := ducciGen_two_pow_half_mod_four hk
  set G := (ducciGen (2 ^ k) ℤ) ^ (2 ^ (k - 1))
  have hY2 : halfShift k * halfShift k = 1 := halfShift_mul_halfShift (by omega)
  have hW2 : quarterShift k * quarterShift k = halfShift k := quarterShift_mul_quarterShift hk
  have hE2 : halfIdem k * halfIdem k = 2 * halfIdem k := halfIdem_mul_halfIdem (by omega)
  have h13E : (1 + 3 * halfShift k) * halfIdem k = 4 * halfIdem k :=
    one_add_three_mul_halfShift_mul_halfIdem (by omega)
  have hpow : ∀ m, 2 ≤ m → ∃ S T : AddMonoidAlgebra ℤ (ZMod (2 ^ k)),
      G ^ m =
        (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m - 1) * quarterShift k ^ m *
            (1 + 3 * halfShift k) +
          (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ m * halfIdem k * S +
          (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1) * T := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨1 + quarterShift k,
        -1 + halfIdem k * Q + 2 * Q ^ 2 + 2 * quarterShift k * Q, ?_⟩
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      have h23 : (2 : ℕ) + 1 = 3 := rfl
      have h2sq : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ 2 = 4 := by norm_num
      have h2cu : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ 3 = 8 := by norm_num
      have hEdef : halfIdem k = 1 + halfShift k := rfl
      rw [h21, pow_one, h23, h2sq, h2cu]
      calc
        G ^ 2 = (halfIdem k + 2 * quarterShift k + 4 * Q) ^ 2 := by rw [hQ]
        _ = halfIdem k * halfIdem k + 4 * (quarterShift k * quarterShift k) +
              4 * halfIdem k * quarterShift k + 8 * halfIdem k * Q + 16 * Q ^ 2 +
              16 * quarterShift k * Q := by ring
        _ = 2 * halfIdem k + 4 * halfShift k + 4 * halfIdem k * quarterShift k +
              8 * halfIdem k * Q + 16 * Q ^ 2 + 16 * quarterShift k * Q := by rw [hE2, hW2]
        _ = 2 * (1 + halfShift k) + 4 * halfShift k + 4 * halfIdem k * quarterShift k +
              8 * halfIdem k * Q + 16 * Q ^ 2 + 16 * quarterShift k * Q := by rw [← hEdef]
        _ = 2 * halfShift k + 6 * 1 + 4 * (1 + halfShift k) + 4 * halfIdem k * quarterShift k -
              8 + 8 * halfIdem k * Q + 16 * Q ^ 2 + 16 * quarterShift k * Q := by ring
        _ = 2 * halfShift k + 6 * (halfShift k * halfShift k) + 4 * halfIdem k +
              4 * halfIdem k * quarterShift k - 8 + 8 * halfIdem k * Q + 16 * Q ^ 2 +
              16 * quarterShift k * Q := by rw [hY2, hEdef]
        _ = 2 * (quarterShift k * quarterShift k) * (1 + 3 * halfShift k) +
              4 * halfIdem k * (1 + quarterShift k) +
              8 * (-1 + halfIdem k * Q + 2 * Q ^ 2 + 2 * quarterShift k * Q) := by
            rw [hW2]; ring
        _ = 2 * quarterShift k ^ 2 * (1 + 3 * halfShift k) +
              4 * halfIdem k * (1 + quarterShift k) +
              8 * (-1 + halfIdem k * Q + 2 * Q ^ 2 + 2 * quarterShift k * Q) := by
            rw [← sq (quarterShift k)]
    | succ m hm ih =>
      obtain ⟨S, T, hST⟩ := ih
      refine ⟨quarterShift k ^ m + quarterShift k ^ m * Q + S + S * quarterShift k + T,
        quarterShift k ^ m * halfShift k * Q + halfIdem k * S * Q +
          T * quarterShift k + 2 * T * Q, ?_⟩
      set P : AddMonoidAlgebra ℤ (ZMod (2 ^ k)) := 2 ^ (m - 1)
      have hPm : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ m = 2 * P := by
        dsimp only [P]
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hPm1 : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1) = 4 * P := by
        rw [pow_succ', hPm]
        ring
      have hPm2 : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 2) = 8 * P := by
        rw [pow_succ', hPm1]
        ring
      have hE3Y : 1 + 3 * halfShift k = halfIdem k + 2 * halfShift k := by
        rw [halfIdem]
        ring
      calc
        G ^ (m + 1) = G ^ m * G := pow_succ G m
        _ = (P * quarterShift k ^ m * (1 + 3 * halfShift k) + 2 * P * halfIdem k * S +
              4 * P * T) * (halfIdem k + 2 * quarterShift k + 4 * Q) := by
            rw [hST, hQ, hPm, hPm1]
        _ = P * quarterShift k ^ m * ((1 + 3 * halfShift k) * halfIdem k) +
              2 * P * (quarterShift k ^ m * quarterShift k) * (1 + 3 * halfShift k) +
              4 * P * quarterShift k ^ m * (1 + 3 * halfShift k) * Q +
              2 * P * (halfIdem k * halfIdem k) * S + 4 * P * halfIdem k * S * quarterShift k +
              8 * P * halfIdem k * S * Q + 4 * P * halfIdem k * T +
              8 * P * T * quarterShift k + 16 * P * T * Q := by ring
        _ = P * quarterShift k ^ m * (4 * halfIdem k) +
              2 * P * quarterShift k ^ (m + 1) * (1 + 3 * halfShift k) +
              4 * P * quarterShift k ^ m * (halfIdem k + 2 * halfShift k) * Q +
              2 * P * (2 * halfIdem k) * S + 4 * P * halfIdem k * S * quarterShift k +
              8 * P * halfIdem k * S * Q + 4 * P * halfIdem k * T +
              8 * P * T * quarterShift k + 16 * P * T * Q := by
            rw [h13E, hE2, ← pow_succ]
            conv_lhs =>
              arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2
              rw [hE3Y]
        _ = 2 * P * quarterShift k ^ (m + 1) * (1 + 3 * halfShift k) +
              4 * P * halfIdem k *
                (quarterShift k ^ m + quarterShift k ^ m * Q + S + S * quarterShift k + T) +
              8 * P *
                (quarterShift k ^ m * halfShift k * Q + halfIdem k * S * Q +
                  T * quarterShift k + 2 * T * Q) := by ring
        _ = (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1 - 1) * quarterShift k ^ (m + 1) *
              (1 + 3 * halfShift k) +
            (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1) * halfIdem k *
              (quarterShift k ^ m + quarterShift k ^ m * Q + S + S * quarterShift k + T) +
            (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1 + 1) *
              (quarterShift k ^ m * halfShift k * Q + halfIdem k * S * Q +
                T * quarterShift k + 2 * T * Q) := by
            rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by rfl, hPm, hPm1, hPm2]
  rw [mul_comm l _, pow_mul]
  exact hpow l hl

end AlgebraicHelpers

section CoefficientCongruences

private lemma cast_half_sum_eq_coeff {k : ℕ} (r : ℕ) (s : ZMod (2 ^ k)) :
    ((ducciCoeff (2 ^ k) r s +
        ducciCoeff (2 ^ k) r (s - (2 ^ (k - 1) : ZMod (2 ^ k))) : ℕ) : ℤ) =
      (halfIdem k * (ducciGen (2 ^ k) ℤ) ^ r).coeff (s - 1) := by
  rw [Nat.cast_add, cast_ducciCoeff_eq_coeff_ducciGen_pow,
    cast_ducciCoeff_eq_coeff_ducciGen_pow, mul_comm (halfIdem k), halfIdem, mul_add, mul_one,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, halfShift,
    AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  congr 2
  ring

/-- For $k \ge 1$, $l \ge 1$, and all $s \in \mathbb{Z}/2^k\mathbb{Z}$,
$a_{l \cdot 2^{k-1}, s} + a_{l \cdot 2^{k-1}, s - 2^{k-1}} \equiv 0 \pmod{2^l}$. -/
theorem ducciCoeff_two_pow_half_sum_modEq_zero {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (s : ZMod (2 ^ k)) :
    ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) s +
        ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) (s - (2 ^ (k - 1) : ZMod (2 ^ k))) ≡
      0 [MOD 2 ^ l] := by
  obtain ⟨U, hU⟩ := halfIdem_mul_ducciGen_two_pow_pow_dvd hk hl
  have hcast : ((ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) s +
      ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) (s - (2 ^ (k - 1) : ZMod (2 ^ k))) : ℕ) : ℤ) =
      (2 : ℤ) ^ l * (halfIdem k * U).coeff (s - 1) := by
    rw [cast_half_sum_eq_coeff, hU, mul_assoc, coeff_two_pow_mul]
  have hdvdZ : ((2 ^ l : ℕ) : ℤ) ∣
      ((ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) s +
        ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) (s - (2 ^ (k - 1) : ZMod (2 ^ k))) : ℕ) : ℤ) := by
    refine ⟨(halfIdem k * U).coeff (s - 1), ?_⟩
    rw [hcast]
    push_cast
    rfl
  exact Nat.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mp hdvdZ)

/-- For $k \ge 2$ and $l \ge 3$,
$a_{(l-1) 2^{k-1}, l 2^{k-2} + 1} + a_{(l-1) 2^{k-1}, l 2^{k-2} + 1 - 2^{k-1}} \equiv 0
\pmod{2^l}$. -/
theorem ducciCoeff_two_pow_pred_half_sum_modEq_zero {k l : ℕ} (hk : 2 ≤ k) (hl : 3 ≤ l) :
    ducciCoeff (2 ^ k) ((l - 1) * 2 ^ (k - 1)) ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) +
        ducciCoeff (2 ^ k) ((l - 1) * 2 ^ (k - 1))
          (((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) -
            (2 ^ (k - 1) : ZMod (2 ^ k))) ≡ 0 [MOD 2 ^ l] := by
  set m := l - 1
  have hm : 2 ≤ m := by omega
  have hml : m + 1 = l := by omega
  obtain ⟨S, T, hST⟩ := ducciGen_two_pow_mul_half_decomp hk hm
  have hmul : halfIdem k * (ducciGen (2 ^ k) ℤ) ^ (m * 2 ^ (k - 1)) =
      (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l *
        (quarterShift k ^ m * halfIdem k + halfIdem k * S + halfIdem k * T) := by
    have hE2 := halfIdem_mul_halfIdem (by omega : 1 ≤ k)
    have h13E := one_add_three_mul_halfShift_mul_halfIdem (by omega : 1 ≤ k)
    have hpow4 : (4 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) * 2 ^ (m - 1) = 2 ^ l := by
      rw [← hml, show (4 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    have hpow2 : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) * 2 ^ m = 2 ^ l := by
      rw [← hml, pow_succ']
    have hpowl : (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (m + 1) = 2 ^ l := by rw [hml]
    calc
      halfIdem k * (ducciGen (2 ^ k) ℤ) ^ (m * 2 ^ (k - 1))
        = (2 ^ (m - 1) * quarterShift k ^ m) * ((1 + 3 * halfShift k) * halfIdem k) +
            2 ^ m * (halfIdem k * halfIdem k) * S + 2 ^ (m + 1) * (halfIdem k * T) := by
          rw [hST]
          ring
      _ = (4 * 2 ^ (m - 1)) * (quarterShift k ^ m * halfIdem k) +
            (2 * 2 ^ m) * (halfIdem k * S) + 2 ^ (m + 1) * (halfIdem k * T) := by
          rw [h13E, hE2]
          ring
      _ = 2 ^ l * (quarterShift k ^ m * halfIdem k + halfIdem k * S + halfIdem k * T) := by
          rw [hpow4, hpow2, hpowl]
          ring
  set s := ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k))
  have hcast : ((ducciCoeff (2 ^ k) (m * 2 ^ (k - 1)) s +
      ducciCoeff (2 ^ k) (m * 2 ^ (k - 1)) (s - (2 ^ (k - 1) : ZMod (2 ^ k))) : ℕ) : ℤ) =
      (2 : ℤ) ^ l *
        (quarterShift k ^ m * halfIdem k + halfIdem k * S + halfIdem k * T).coeff (s - 1) := by
    rw [cast_half_sum_eq_coeff, hmul, coeff_two_pow_mul]
  have hdvdZ : ((2 ^ l : ℕ) : ℤ) ∣
      ((ducciCoeff (2 ^ k) (m * 2 ^ (k - 1)) s +
        ducciCoeff (2 ^ k) (m * 2 ^ (k - 1)) (s - (2 ^ (k - 1) : ZMod (2 ^ k))) : ℕ) : ℤ) := by
    refine ⟨(quarterShift k ^ m * halfIdem k + halfIdem k * S + halfIdem k * T).coeff (s - 1), ?_⟩
    rw [hcast]
    push_cast
    rfl
  exact Nat.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mp hdvdZ)

private lemma ducciCoeff_two_pow_mul_half_coeff_decomp {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (s : ZMod (2 ^ k)) :
    ∃ c : ℤ,
      (ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) s : ℤ) =
        (2 : ℤ) ^ (l - 1) *
          (if s = ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) then 1
            else if s = ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) +
              (2 ^ (k - 1) : ZMod (2 ^ k)) then 3 else 0) +
        (2 : ℤ) ^ l * c := by
  obtain ⟨S, T, hST⟩ := ducciGen_two_pow_mul_half_decomp hk hl
  set s₁ : ZMod (2 ^ k) := ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k))
  set m₀ : ZMod (2 ^ k) := ((l * 2 ^ (k - 2) : ℕ) : ZMod (2 ^ k))
  have hm₀_eq : s₁ - 1 = m₀ := by
    dsimp only [s₁, m₀]
    push_cast
    ring
  have hs₁_ne : s₁ ≠ s₁ + (2 ^ (k - 1) : ZMod (2 ^ k)) := by
    intro heq
    have h0 : (2 ^ (k - 1) : ZMod (2 ^ k)) = 0 := by
      calc
        (2 ^ (k - 1) : ZMod (2 ^ k)) = s₁ + (2 ^ (k - 1) : ZMod (2 ^ k)) - s₁ := by ring
        _ = s₁ - s₁ := by rw [← heq]
        _ = 0 := sub_self s₁
    exact halfShift_ne_zero (by omega) h0
  have hlead :
      ((2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (l - 1) * quarterShift k ^ l *
          (1 + 3 * halfShift k)).coeff (s - 1) =
        (2 : ℤ) ^ (l - 1) *
          (if s = s₁ then 1 else if s = s₁ + (2 ^ (k - 1) : ZMod (2 ^ k)) then 3 else 0) := by
    have h3cast : (3 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) =
        ((3 : ℤ) : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) := by
      norm_cast
    rw [mul_assoc, coeff_two_pow_mul, quarterShift_pow, mul_add, mul_one, halfShift]
    have hmul3 :
        AddMonoidAlgebra.single m₀ 1 *
            (3 * AddMonoidAlgebra.single (2 ^ (k - 1) : ZMod (2 ^ k)) (1 : ℤ)) =
          ((3 : ℤ) : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) *
            AddMonoidAlgebra.single (m₀ + (2 ^ (k - 1) : ZMod (2 ^ k))) (1 : ℤ) := by
      rw [h3cast, ← mul_assoc, mul_comm (AddMonoidAlgebra.single m₀ (1 : ℤ)), mul_assoc,
        AddMonoidAlgebra.single_mul_single, mul_one]
    rw [hmul3, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_intCast_mul]
    classical
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff1 : m₀ = s - 1 ↔ s = s₁ := by
      rw [← hm₀_eq, eq_comm, sub_left_inj]
    have hiff2 : m₀ + (2 ^ (k - 1) : ZMod (2 ^ k)) = s - 1 ↔
        s = s₁ + (2 ^ (k - 1) : ZMod (2 ^ k)) := by
      rw [← hm₀_eq, eq_comm]
      constructor
      · intro h
        calc
          s = s - 1 + 1 := (sub_add_cancel s 1).symm
          _ = s₁ - 1 + (2 ^ (k - 1) : ZMod (2 ^ k)) + 1 := by rw [h]
          _ = s₁ + (2 ^ (k - 1) : ZMod (2 ^ k)) := by ring
      · intro h
        rw [h]
        ring
    change (2 : ℤ) ^ (l - 1) *
        ((if m₀ = s - 1 then (1 : ℤ) else 0) +
          3 * (if m₀ + (2 ^ (k - 1) : ZMod (2 ^ k)) = s - 1 then (1 : ℤ) else 0)) = _
    simp only [hiff1, hiff2]
    by_cases hs1 : s = s₁
    · subst hs1
      simp [hs₁_ne]
    · by_cases hs2 : s = s₁ + (2 ^ (k - 1) : ZMod (2 ^ k))
      · subst hs2
        simp [hs1]
      · simp [hs1, hs2]
  refine ⟨(halfIdem k * S + 2 * T).coeff (s - 1), ?_⟩
  have hsplit :
      (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l * halfIdem k * S +
          (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ (l + 1) * T =
        (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l * (halfIdem k * S + 2 * T) := by
    rw [pow_succ']
    ring
  rw [cast_ducciCoeff_eq_coeff_ducciGen_pow, hST, add_assoc, hsplit,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hlead, coeff_two_pow_mul]

/-- For $k \ge 2$ and $l \ge 2$,
$a_{l \cdot 2^{k-1}, l \cdot 2^{k-2} + 1} \equiv 2^{l-1} \pmod{2^l}$. -/
theorem ducciCoeff_two_pow_mid_modEq_two_pow_pred {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) ≡
      2 ^ (l - 1) [MOD 2 ^ l] := by
  obtain ⟨c, hc⟩ :=
    ducciCoeff_two_pow_mul_half_coeff_decomp hk hl ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k))
  simp only [↓reduceIte, mul_one] at hc
  refine Nat.modEq_of_dvd ⟨-c, ?_⟩
  calc
    ((2 ^ (l - 1) : ℕ) : ℤ) -
        (ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) : ℤ)
      = (2 : ℤ) ^ (l - 1) - ((2 : ℤ) ^ (l - 1) + (2 : ℤ) ^ l * c) := by
          rw [hc]
          push_cast
          rfl
    _ = ((2 ^ l : ℕ) : ℤ) * -c := by
          push_cast
          ring

private lemma ducciCoeff_two_pow_mul_half_dvd_of_ne {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {s : ZMod (2 ^ k)}
    (hs1 : s ≠ ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)))
    (hs2 : s ≠ ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k)) + (2 ^ (k - 1) : ZMod (2 ^ k))) :
    2 ^ l ∣ ducciCoeff (2 ^ k) (l * 2 ^ (k - 1)) s := by
  obtain ⟨c, hc⟩ := ducciCoeff_two_pow_mul_half_coeff_decomp hk hl s
  simp only [hs1, ↓reduceIte, hs2, mul_zero, zero_add] at hc
  exact Int.natCast_dvd_natCast.mp ⟨c, by simpa using hc⟩

private lemma ducciCoeff_two_pow_succ_mul_half_dvd {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    (s : ZMod (2 ^ k)) :
    2 ^ l ∣ ducciCoeff (2 ^ k) ((l + 1) * 2 ^ (k - 1)) s := by
  obtain ⟨S, T, hST⟩ := ducciGen_two_pow_mul_half_decomp hk (by omega : 2 ≤ l + 1)
  have hfactor :
      (ducciGen (2 ^ k) ℤ) ^ ((l + 1) * 2 ^ (k - 1)) =
        (2 : AddMonoidAlgebra ℤ (ZMod (2 ^ k))) ^ l *
          (quarterShift k ^ (l + 1) * (1 + 3 * halfShift k) + 2 * halfIdem k * S + 4 * T) := by
    rw [hST, Nat.add_sub_cancel, pow_succ', show l + 1 + 1 = l + 2 by rfl, pow_add]
    norm_num
    ring
  have hdvdZ : ((2 ^ l : ℕ) : ℤ) ∣ (ducciCoeff (2 ^ k) ((l + 1) * 2 ^ (k - 1)) s : ℤ) := by
    refine ⟨(quarterShift k ^ (l + 1) * (1 + 3 * halfShift k) +
      2 * halfIdem k * S + 4 * T).coeff (s - 1), ?_⟩
    rw [cast_ducciCoeff_eq_coeff_ducciGen_pow, hfactor, coeff_two_pow_mul]
    push_cast
    rfl
  exact Int.natCast_dvd_natCast.mp hdvdZ

private lemma ducciCoeff_two_eq {r : ℕ} (hr : 1 ≤ r) :
    ∀ s : ZMod 2, ducciCoeff 2 r s = 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro s
    rw [Nat.sub_self, pow_zero, ducciCoeff_succ, ducciCoeff_zero, ducciCoeff_zero]
    fin_cases s <;> decide
  | succ r hr ih =>
    intro s
    rw [ducciCoeff_succ, ih s, ih (s - 1), Nat.add_sub_cancel, ← two_mul, ← pow_succ',
      Nat.sub_add_cancel hr]

end CoefficientCongruences

section MainTheorems

private lemma ducciIterate_two_basicTuple_eq_zero {l : ℕ} (hl : 1 ≤ l) :
    (ducciHom 2 (ZMod (2 ^ l)))^[l + 1] (basicTuple 2 (ZMod (2 ^ l))) = 0 := by
  ext i
  rw [ducciIterate_basicTuple_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff,
    ducciCoeff_two_eq (by omega), Nat.add_sub_cancel]

/-- For $k, l \ge 1$, the $((l+1) 2^{k-1})$-th Ducci iterate of the basic tuple in
$\mathbb{Z}_{2^l}^{2^k}$ equals $0$. -/
theorem ducciIterate_two_pow_basicTuple_eq_zero {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (ducciHom (2 ^ k) (ZMod (2 ^ l)))^[(l + 1) * 2 ^ (k - 1)]
        (basicTuple (2 ^ k) (ZMod (2 ^ l))) = 0 := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa using ducciIterate_two_basicTuple_eq_zero hl
  · ext i
    rw [ducciIterate_basicTuple_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
    exact ducciCoeff_two_pow_succ_mul_half_dvd (by omega) hl _

private lemma two_pow_pred_cast_ne_zero {l : ℕ} (hl : 1 ≤ l) :
    ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos _)
    (Nat.pow_lt_pow_right (by decide) (by omega))

private lemma ducciIterate_two_basicTuple_pred_ne_zero {l : ℕ} (hl : 1 ≤ l) :
    (ducciHom 2 (ZMod (2 ^ l)))^[l] (basicTuple 2 (ZMod (2 ^ l))) ≠ 0 := by
  intro h0
  have hi := congrFun h0 ⟨(-(0 : ZMod 2)).val, ZMod.val_lt _⟩
  rw [ducciIterate_basicTuple_neg_val, ducciCoeff_two_eq hl, Pi.zero_apply] at hi
  exact two_pow_pred_cast_ne_zero hl hi

/-- For $k, l \ge 1$, the $((l+1) 2^{k-1} - 1)$-th Ducci iterate of the basic tuple in
$\mathbb{Z}_{2^l}^{2^k}$ is nonzero. -/
theorem ducciIterate_two_pow_basicTuple_pred_ne_zero {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (ducciHom (2 ^ k) (ZMod (2 ^ l)))^[(l + 1) * 2 ^ (k - 1) - 1]
        (basicTuple (2 ^ k) (ZMod (2 ^ l))) ≠ 0 := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa using ducciIterate_two_basicTuple_pred_ne_zero hl
  · have hk2 : 2 ≤ k := by omega
    by_cases hl1 : l = 1
    · subst hl1
      have hr : (1 + 1) * 2 ^ (k - 1) - 1 = 2 ^ k - 1 := by
        rw [show (1 + 1) * 2 ^ (k - 1) = 2 ^ k by
          rw [← pow_succ', Nat.sub_add_cancel hk]]
      intro h0
      have hi := congrFun h0 ⟨(-(1 : ZMod (2 ^ k))).val, ZMod.val_lt _⟩
      rw [ducciIterate_basicTuple_neg_val, hr, Pi.zero_apply] at hi
      have hcoeff : ducciCoeff (2 ^ k) (2 ^ k - 1) (1 : ZMod (2 ^ k)) = 1 := by
        have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
        have h1 : ducciCoeff (2 ^ k) (2 ^ k - 1) ((1 : ℕ) : ZMod (2 ^ k)) =
            (2 ^ k - 1).choose 0 :=
          ducciCoeff_eq_choose_of_lt hlt le_rfl Nat.one_le_two_pow
        rw [Nat.cast_one, Nat.choose_zero_right] at h1
        exact h1
      rw [hcoeff, Nat.cast_one] at hi
      exact absurd hi (by decide)
    · have hl2 : 2 ≤ l := by omega
      set s₁ : ZMod (2 ^ k) := ((l * 2 ^ (k - 2) + 1 : ℕ) : ZMod (2 ^ k))
      set r := 2 ^ (k - 1) - 1
      set t := l * 2 ^ (k - 1)
      have hrt : r + t = (l + 1) * 2 ^ (k - 1) - 1 := by
        have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        calc
          r + t = 2 ^ (k - 1) - 1 + l * 2 ^ (k - 1) := rfl
          _ = l * 2 ^ (k - 1) + (2 ^ (k - 1) - 1) := add_comm _ _
          _ = l * 2 ^ (k - 1) + 2 ^ (k - 1) - 1 := (Nat.add_sub_assoc hpos _).symm
          _ = (l + 1) * 2 ^ (k - 1) - 1 := by rw [add_mul, one_mul]
      have hr_lt : r < 2 ^ k :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsum : (ducciCoeff (2 ^ k) ((l + 1) * 2 ^ (k - 1) - 1) s₁ : ZMod (2 ^ l)) =
          ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) := by
        rw [← hrt, ducciCoeff_add, Nat.cast_sum]
        have hzero : ∀ i : ZMod (2 ^ k), i ≠ s₁ →
            ((ducciCoeff (2 ^ k) t i * ducciCoeff (2 ^ k) r (s₁ - i + 1) : ℕ) : ZMod (2 ^ l)) =
              0 := by
          intro i hi
          rw [Nat.cast_mul]
          by_cases hi2 : i = s₁ + (2 ^ (k - 1) : ZMod (2 ^ k))
          · have hsub : s₁ - i + 1 = ((2 ^ (k - 1) + 1 : ℕ) : ZMod (2 ^ k)) := by
              have h2k := halfShift_add_self hk
              calc
                s₁ - i + 1 = s₁ - (s₁ + (2 ^ (k - 1) : ZMod (2 ^ k))) + 1 := by rw [hi2]
                _ = -(2 ^ (k - 1) : ZMod (2 ^ k)) + 1 := by ring
                _ = -(2 ^ (k - 1) : ZMod (2 ^ k)) + 1 +
                    ((2 ^ (k - 1) : ZMod (2 ^ k)) + (2 ^ (k - 1) : ZMod (2 ^ k))) := by
                  rw [h2k, add_zero]
                _ = (2 ^ (k - 1) : ZMod (2 ^ k)) + 1 := by ring
                _ = ((2 ^ (k - 1) + 1 : ℕ) : ZMod (2 ^ k)) := by push_cast; rfl
            have hlt2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
            have h0c : ducciCoeff (2 ^ k) r (s₁ - i + 1) = 0 := by
              rw [hsub, ducciCoeff_natCast_add_one_eq_choose_of_lt hr_lt hlt2]
              exact Nat.choose_eq_zero_of_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
            rw [h0c, Nat.cast_zero, mul_zero]
          · have hdvd : 2 ^ l ∣ ducciCoeff (2 ^ k) t i :=
              ducciCoeff_two_pow_mul_half_dvd_of_ne hk2 hl2 hi hi2
            rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
        rw [Finset.sum_eq_single s₁ (fun i _ hi ↦ hzero i hi)
          (fun hs₁ ↦ absurd (Finset.mem_univ s₁) hs₁)]
        have hleft : (ducciCoeff (2 ^ k) t s₁ : ZMod (2 ^ l)) =
            ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            (ducciCoeff_two_pow_mid_modEq_two_pow_pred hk2 hl2)
        have hright : ducciCoeff (2 ^ k) r (s₁ - s₁ + 1) = 1 := by
          rw [sub_self, zero_add]
          have h1 : ducciCoeff (2 ^ k) r ((0 + 1 : ℕ) : ZMod (2 ^ k)) = r.choose 0 :=
            ducciCoeff_natCast_add_one_eq_choose_of_lt hr_lt (Nat.two_pow_pos k)
          simpa using h1
        rw [Nat.cast_mul, hleft, hright, Nat.cast_one, mul_one]
      intro h0
      have hi := congrFun h0 ⟨(-s₁).val, ZMod.val_lt _⟩
      rw [ducciIterate_basicTuple_neg_val, hsum, Pi.zero_apply] at hi
      exact two_pow_pred_cast_ne_zero hl hi

/-- For $k, l \ge 1$, the maximal Ducci length on $\mathbb{Z}_{2^l}^{2^k}$ is
$L_{2^l}(2^k) = (l + 1) 2^{k-1}$. -/
theorem ducciMaxLen_two_pow {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ducciMaxLen (2 ^ k) (2 ^ l) = (l + 1) * 2 ^ (k - 1) := by
  rw [ducciMaxLen_def]
  have hpos : 0 < (l + 1) * 2 ^ (k - 1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hsucc : (l + 1) * 2 ^ (k - 1) - 1 + 1 = (l + 1) * 2 ^ (k - 1) :=
    Nat.sub_add_cancel hpos
  rw [← hsucc]
  refine ducciLen_eq_of_iterate_succ_eq_zero ?_ (ducciIterate_two_pow_basicTuple_pred_ne_zero hk hl)
  rw [hsucc]
  exact ducciIterate_two_pow_basicTuple_eq_zero hk hl

/-- For $k, l \ge 1$, every Ducci sequence in $\mathbb{Z}_{2^l}^{2^k}$ vanishes. -/
theorem vanishes_two_pow {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (u : Fin (2 ^ k) → ZMod (2 ^ l)) :
    Vanishes (2 ^ k) (2 ^ l) u :=
  vanishes_forall_of_vanishes_basicTuple
    (vanishes_iff_exists_iterate_eq_zero.mpr
      ⟨(l + 1) * 2 ^ (k - 1), ducciIterate_two_pow_basicTuple_eq_zero hk hl⟩) u

/-- For $k, l \ge 1$, the maximal Ducci period on $\mathbb{Z}_{2^l}^{2^k}$ is
$P_{2^l}(2^k) = 1$. -/
theorem ducciMaxPer_two_pow {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ducciMaxPer (2 ^ k) (2 ^ l) = 1 := by
  rw [ducciMaxPer_def, ← vanishes_iff_ducciPer_eq_one]
  exact vanishes_two_pow hk hl (basicTuple (2 ^ k) (ZMod (2 ^ l)))

/-- For $k, l \ge 1$, every tuple $u \in \mathbb{Z}_{2^l}^{2^k}$ has Ducci length at most
$(l + 1) 2^{k-1}$. -/
theorem ducciLen_two_pow_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (u : Fin (2 ^ k) → ZMod (2 ^ l)) :
    ducciLen (2 ^ k) (2 ^ l) u ≤ (l + 1) * 2 ^ (k - 1) :=
  (ducciLen_le_ducciMaxLen (2 ^ k) (2 ^ l) u).trans_eq (ducciMaxLen_two_pow hk hl)

/-- For $k, l \ge 1$, every tuple $u \in \mathbb{Z}_{2^l}^{2^k}$ has Ducci period $1$. -/
theorem ducciPer_two_pow_eq_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (u : Fin (2 ^ k) → ZMod (2 ^ l)) :
    ducciPer (2 ^ k) (2 ^ l) u = 1 :=
  vanishes_iff_ducciPer_eq_one.mp (vanishes_two_pow hk hl u)

/-- For $k, l \ge 1$, the cycle subgroup $K(\mathbb{Z}_{2^l}^{2^k})$ is trivial. -/
theorem ducciCycleSubgroup_two_pow_eq_bot {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ducciCycleSubgroup (2 ^ k) (2 ^ l) = ⊥ :=
  (ducciCycleSubgroup_eq_bot_iff_forall_vanishes (2 ^ k) (2 ^ l)).mpr (vanishes_two_pow hk hl)

end MainTheorems

end Ducci
