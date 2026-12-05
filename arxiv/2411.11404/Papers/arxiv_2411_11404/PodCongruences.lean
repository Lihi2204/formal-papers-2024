module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, Roberto Tauraso,
   "Arithmetic properties of MacMahon-type sums of divisors", arXiv:2411.11404,
   https://arxiv.org/abs/2411.11404, DOI: https://doi.org/10.1007/s11139-025-01097-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence
import PaperLib.NumberTheory.QSeries.QuintupleProduct
import Mathlib.Data.ZMod.Basic

/-!
# Congruences for $\mathrm{pod}(n)$ Modulo $3$ and $5$

Formalization of the generating-series reciprocity and dissection congruences for $\mathrm{pod}(n)$
cited in Section 5 of `main.tex` (`arXiv:2411.11404`):

* `podSeries_mul_rescale_neg_one_ramanujanPsi`: `podSeries R * rescale (-1) (ramanujanPsi R) = 1`.
* `podCount_twenty_seven_mul_add_twenty_six_mod_three`: `podCount (27 * k + 26) ≡ 0 [MOD 3]`.
* `podCount_six_twenty_five_mul_add_one_seven_two_mod_five`: `podCount (625 * k + 172) ≡ 0 [MOD 5]`.
* `podCount_six_twenty_five_mul_add_two_nine_seven_mod_five`:
  `podCount (625 * k + 297) ≡ 0 [MOD 5]`.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11404

open PowerSeries
open scoped Finset PowerSeries

section SharedHelpers

private lemma rescale_neg_one_expand_two {R : Type*} [CommRing R] (f : R⟦X⟧) :
    rescale (-1 : R) (expand 2 (NeZero.ne 2) f) = expand 2 (NeZero.ne 2) f := by
  ext n; rw [coeff_rescale]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn; rw [pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) f hn, mul_zero]

private lemma charP_powerSeries_zmod (p : ℕ) : CharP ((ZMod p)⟦X⟧) p where
  cast_eq_zero_iff k := by
    rw [← map_natCast (C (R := ZMod p)) k]
    exact ⟨fun hk ↦ by simpa [CharP.cast_eq_zero_iff (ZMod p) p] using congrArg constantCoeff hk,
      fun hk ↦ by rw [← CharP.cast_eq_zero_iff (ZMod p) p] at hk; simp [hk]⟩

private lemma pow_prime_eq_expand (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    f ^ p = expand p (Fact.out : p.Prime).ne_zero f := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have : CharP ((ZMod p)⟦X⟧) p := charP_powerSeries_zmod p
  ext n; set S : (ZMod p)⟦X⟧ := ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * X ^ i
  have hsub : X ^ (n + 1) ∣ f - S := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero, map_sum, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; rw [coeff_C_mul_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd h.symm hik
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hcoeff : (f ^ p).coeff n = (S ^ p).coeff n := by
    have h0 := X_pow_dvd_iff.mp (hsub.trans (sub_dvd_pow_sub_pow f S p)) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  have hS : S ^ p = ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * X ^ (p * i) := by
    dsimp only [S]; rw [sum_pow_char]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm i p]
  rw [hcoeff, hS, map_sum]
  by_cases hd : p ∣ n
  · obtain ⟨q, rfl⟩ := hd; rw [Finset.sum_eq_single q]
    · simp [coeff_expand_mul]
    · intro i _ hiq; rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      exact fun h ↦ absurd (Nat.mul_left_cancel hp.pos h.symm) hiq
    · intro h; exact absurd (Finset.mem_range.mpr (by nlinarith [hp.pos])) h
  · rw [coeff_expand_of_not_dvd p hp.ne_zero f hd]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd ⟨i, h⟩ hd

private lemma dissect_X_pow_mul_expand {R : Type*} [CommRing R] {m r : ℕ}
    (hm : m ≠ 0) (hrm : r < m) (k : ℕ) (g : R⟦X⟧) :
    dissect m r (X ^ k * expand m hm g) = if k % m = r then X ^ (k / m) * g else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hmod : k % m = r <;> [rw [ite_eq_left hmod]; rw [ite_eq_right hmod]] <;>
    (ext n; rw [coeff_dissect, coeff_X_pow_mul'])
  · have hk : k = m * (k / m) + r := by rw [← hmod, Nat.div_add_mod]
    split_ifs with hle
    · have hq : k / m ≤ n := by nlinarith
      have hmq : m * (k / m) ≤ m * n := Nat.mul_le_mul_left m hq
      rw [show m * n + r - k = m * (n - k / m) by rw [Nat.mul_sub_left_distrib]; omega,
        coeff_expand_mul, coeff_X_pow_mul', ite_eq_left hq]
    · have hnot : ¬ k / m ≤ n := fun hq ↦ hle (by have := Nat.mul_le_mul_left m hq; omega)
      rw [coeff_X_pow_mul', ite_eq_right hnot]
  · rw [map_zero]; split_ifs with hle
    · refine coeff_expand_of_not_dvd m hm g fun ⟨q, hq⟩ ↦ hmod ?_
      have hmq : m * q ≤ m * n + r := by omega
      have hqle : q ≤ n := by nlinarith
      have hmqn : m * q ≤ m * n := Nat.mul_le_mul_left m hqle
      rw [show k = m * (n - q) + r by rw [Nat.mul_sub_left_distrib]; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
    · rfl

end SharedHelpers

section ReciprocalAndModThree

/-- Generating-series reciprocity for $\mathrm{pod}(n)$ over every commutative ring `R`:
`podSeries R * rescale (-1) (ramanujanPsi R) = 1`. -/
theorem podSeries_mul_rescale_neg_one_ramanujanPsi (R : Type*) [CommRing R] :
    Nat.Partition.podSeries R * rescale (-1) (ramanujanPsi R) = 1 := by
  have hpsi := congrArg (rescale (-1 : R)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, rescale_neg_one_expand_two] at hpsi
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2).mul_right_cancel ?_
  calc (Nat.Partition.podSeries R * rescale (-1) (ramanujanPsi R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2
      = (Nat.Partition.podSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R) := by ring
    _ = 1 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
          rw [Nat.Partition.podSeries_mul_expand_two_pentagonalSeries,
            Nat.Partition.oddDistinctsSeries_mul_expand_two_pentagonalSeries, hpsi, one_mul]

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma tri_mod_three_cases (k : ℕ) :
    (k % 3 = 1 ∧ k * (k + 1) / 2 = 9 * ((k / 3) * (k / 3 + 1) / 2) + 1) ∨
    k * (k + 1) / 2 % 3 = 0 := by
  set q := k / 3; have hq := two_mul_tri_nat q
  have hmul : 2 * (k * (k + 1) / 2) = (3 * q + k % 3) * (3 * q + k % 3 + 1) := by
    conv_lhs => rw [two_mul_tri_nat, ← Nat.div_add_mod k 3]
  rcases show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega with h | h | h <;> rw [h] at hmul
  · right; have : 2 * (k * (k + 1) / 2) = 3 * (q * (3 * q + 1)) := (by nlinarith); omega
  · left; exact ⟨h, by nlinarith⟩
  · right; have : 2 * (k * (k + 1) / 2) = 3 * ((3 * q + 2) * (q + 1)) := (by nlinarith); omega

private lemma dissect_three_two_rescale_psi :
    dissect 3 2 (rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))) = 0 := by
  ext n; rw [coeff_dissect, coeff_rescale, map_zero, coeff_ramanujanPsi_eq_zero (ZMod 3)
    fun k hk ↦ by rcases tri_mod_three_cases k with ⟨_, h⟩ | h <;> omega, mul_zero]

private lemma dissect_three_one_rescale_psi :
    dissect 3 1 (rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))) =
      -expand 3 (NeZero.ne 3) (rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))) := by
  set Ψ := rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))
  ext n; rw [coeff_dissect, map_neg, coeff_rescale]
  by_cases hd : 3 ∣ n
  · obtain ⟨r, rfl⟩ := hd; rw [coeff_expand_mul, coeff_rescale]
    by_cases hr : ∃ m : ℕ, m * (m + 1) / 2 = r
    · obtain ⟨m, rfl⟩ := hr
      have htri : (3 * m + 1) * ((3 * m + 1) + 1) / 2 = 3 * (3 * (m * (m + 1) / 2)) + 1 := by
        have := two_mul_tri_nat (3 * m + 1); have := two_mul_tri_nat m; nlinarith
      rw [← htri, coeff_ramanujanPsi_tri, coeff_ramanujanPsi_tri, mul_one, mul_one]
      have hpar : (3 * m + 1) * ((3 * m + 1) + 1) / 2 =
          2 * (4 * (m * (m + 1) / 2)) + (m * (m + 1) / 2) + 1 := by omega
      rw [hpar, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg_one]
    · push Not at hr
      rw [coeff_ramanujanPsi_eq_zero (ZMod 3) hr, mul_zero, neg_zero,
        coeff_ramanujanPsi_eq_zero (ZMod 3) fun k hk ↦ by
          rcases tri_mod_three_cases k with ⟨_, h⟩ | h <;> [exact hr (k / 3) (by omega); omega],
        mul_zero]
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) Ψ hd, neg_zero,
      coeff_ramanujanPsi_eq_zero (ZMod 3) fun k hk ↦ by
        rcases tri_mod_three_cases k with ⟨_, h⟩ | h <;>
          [exact hd ⟨k / 3 * (k / 3 + 1) / 2, by omega⟩; omega], mul_zero]

/-- **Hirschhorn–Sellers congruence**: `podCount (27 * k + 26) ≡ 0 [MOD 3]` for all `k : ℕ`. -/
theorem podCount_twenty_seven_mul_add_twenty_six_mod_three (k : ℕ) :
    Nat.Partition.podCount (27 * k + 26) ≡ 0 [MOD 3] := by
  set Ψ : (ZMod 3)⟦X⟧ := rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))
  set P : (ZMod 3)⟦X⟧ := Nat.Partition.podSeries (ZMod 3)
  have hPΨ : P * Ψ = 1 := podSeries_mul_rescale_neg_one_ramanujanPsi (ZMod 3)
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩; have hΨ3 := pow_prime_eq_expand 3 Ψ
  have hsplit : Ψ = expand 3 (NeZero.ne 3) (dissect 3 0 Ψ) +
      X * expand 3 (NeZero.ne 3) (-expand 3 (NeZero.ne 3) Ψ) := by
    have hs := eq_sum_expand_dissect (NeZero.ne 3) Ψ
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
      pow_one, dissect_three_two_rescale_psi, map_zero, mul_zero, add_zero,
      dissect_three_one_rescale_psi] at hs
  have hdis2_Ψ2 : dissect 3 2 (Ψ ^ 2) = expand 3 (NeZero.ne 3) (Ψ ^ 2) := by
    set E := expand (R := ZMod 3) 3 (NeZero.ne 3); set A₀ := dissect 3 0 Ψ; set B₀ := -E Ψ
    have hsq : Ψ ^ 2 = E (A₀ ^ 2) + X * E (2 * A₀ * B₀) + X ^ 2 * E (B₀ ^ 2) := by
      conv_lhs => rw [hsplit]
      simp only [map_mul, map_pow, map_ofNat]; ring
    nth_rw 1 [hsq]
    rw [dissect_add, dissect_add,
      dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add]
    nth_rw 1 [← pow_one (X : (ZMod 3)⟦X⟧)]
    rw [dissect_X_pow_mul_expand (NeZero.ne 3) (by decide), ite_eq_right (by decide), zero_add,
      dissect_X_pow_mul_expand (NeZero.ne 3) (by decide), ite_eq_left (by decide),
      show (2 : ℕ) / 3 = 0 by decide, pow_zero, one_mul]
    simp only [B₀, neg_sq, map_pow]
  have hPE : P * expand 3 (NeZero.ne 3) Ψ = Ψ ^ 2 := by
    rw [← hΨ3, show P * Ψ ^ 3 = (P * Ψ) * Ψ ^ 2 by ring, hPΨ, one_mul]
  have h1 : dissect 3 2 P = expand 3 (NeZero.ne 3) Ψ * Ψ ^ 2 := by
    have hd := congrArg (dissect 3 2) hPE
    rw [dissect_mul_expand (NeZero.ne 3) (by decide), hdis2_Ψ2] at hd
    rw [show dissect 3 2 P = (dissect 3 2 P * Ψ) * P by
        rw [mul_assoc, mul_comm Ψ P, hPΨ, mul_one],
      hd, map_pow, show expand 3 (NeZero.ne 3) Ψ ^ 2 * P =
        expand 3 (NeZero.ne 3) Ψ * (P * expand 3 (NeZero.ne 3) Ψ) by ring, hPE]
  have h3 : dissect 3 2 (dissect 3 2 (dissect 3 2 P)) = 0 := by
    rw [h1, dissect_expand_mul (NeZero.ne 3) (by decide), hdis2_Ψ2,
      dissect_mul_expand (NeZero.ne 3) (by decide), dissect_three_two_rescale_psi, zero_mul]
  have hcoeff := congrArg (coeff k) h3
  rw [coeff_dissect, coeff_dissect, coeff_dissect, map_zero,
    show 3 * (3 * (3 * k + 2) + 2) + 2 = 27 * k + 26 by ring] at hcoeff
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  simpa [P] using hcoeff

end ReciprocalAndModThree

section ModFivePsiIdentity

private noncomputable def psiA : ℤ⟦X⟧ := dissect 5 0 (ramanujanPsi ℤ)

private noncomputable def psiB : ℤ⟦X⟧ := dissect 5 1 (ramanujanPsi ℤ)

private lemma tri_mod_five_cases (k : ℕ) :
    (k % 5 = 0 ∧ k * (k + 1) / 2 = 5 * ((k / 5) * (5 * (k / 5) + 1) / 2)) ∨
    (k % 5 = 1 ∧ k * (k + 1) / 2 = 5 * ((k / 5) * (5 * (k / 5) + 3) / 2) + 1) ∨
    (k % 5 = 2 ∧ k * (k + 1) / 2 = 25 * ((k / 5) * (k / 5 + 1) / 2) + 3) ∨
    (k % 5 = 3 ∧ k * (k + 1) / 2 = 5 * ((k / 5 + 1) * (5 * (k / 5) + 2) / 2) + 1) ∨
    (k % 5 = 4 ∧ k * (k + 1) / 2 = 5 * ((k / 5 + 1) * (5 * (k / 5) + 4) / 2)) := by
  set q := k / 5
  have hmul : 2 * (k * (k + 1) / 2) = (5 * q + k % 5) * (5 * q + k % 5 + 1) := by
    conv_lhs => rw [two_mul_tri_nat, ← Nat.div_add_mod k 5]
  have hev : ∀ a b : ℕ, (a + b) % 2 = 1 → 2 * (a * b / 2) = a * b := fun a b h ↦
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul.mpr
      (by simp only [Nat.even_iff]; omega)))
  rcases show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega with
    h | h | h | h | h <;> rw [h] at hmul
  · exact Or.inl ⟨h, by have := hev q (5 * q + 1) (by omega); nlinarith⟩
  · exact Or.inr <| Or.inl ⟨h, by have := hev q (5 * q + 3) (by omega); nlinarith⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by have := two_mul_tri_nat q; nlinarith⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨h, by have := hev (q + 1) (5 * q + 2) (by omega); nlinarith⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨h, by have := hev (q + 1) (5 * q + 4) (by omega); nlinarith⟩

private lemma dissect_five_zero_of {r : ℕ} (hr : r = 2 ∨ r = 4) :
    dissect 5 r (ramanujanPsi ℤ) = 0 := by
  ext n; rw [coeff_dissect, map_zero]; refine coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ ?_
  rcases tri_mod_five_cases k with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma dissect_five_three_psi :
    dissect 5 3 (ramanujanPsi ℤ) = expand 5 (NeZero.ne 5) (ramanujanPsi ℤ) := by
  ext n; rw [coeff_dissect]
  by_cases hd : 5 ∣ n
  · obtain ⟨r, rfl⟩ := hd; rw [coeff_expand_mul]
    by_cases hr : ∃ m : ℕ, m * (m + 1) / 2 = r
    · obtain ⟨m, rfl⟩ := hr
      have htri : (5 * m + 2) * ((5 * m + 2) + 1) / 2 = 5 * (5 * (m * (m + 1) / 2)) + 3 := by
        have := two_mul_tri_nat (5 * m + 2); have := two_mul_tri_nat m; nlinarith
      rw [← htri, coeff_ramanujanPsi_tri, coeff_ramanujanPsi_tri]
    · push Not at hr
      rw [coeff_ramanujanPsi_eq_zero ℤ hr, coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ ?_]
      rcases tri_mod_five_cases k with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | omega | exact hr (k / 5) (by omega)
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) (ramanujanPsi ℤ) hd]
    refine coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ ?_
    rcases tri_mod_five_cases k with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma map_int_cast_ramanujanPsi (R : Type*) [CommRing R] :
    map (Int.castRingHom R) (ramanujanPsi ℤ) = ramanujanPsi R := by
  ext n; rw [coeff_map, coeff_ramanujanPsi, coeff_ramanujanPsi]; dsimp only; split_ifs <;> simp

private lemma map_int_cast_expand (R : Type*) [CommRing R] {m : ℕ} (hm0 : m ≠ 0) (f : ℤ⟦X⟧) :
    map (Int.castRingHom R) (expand m hm0 f) = expand m hm0 (map (Int.castRingHom R) f) := by
  ext n; rw [coeff_map]
  by_cases hd : m ∣ n
  · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_expand_of_not_dvd m hm0 _ hd, coeff_expand_of_not_dvd m hm0 _ hd, map_zero]

private lemma ramanujanPsi_eq_expand_five_add (R : Type*) [CommRing R] :
    ramanujanPsi R = expand 5 (NeZero.ne 5) (map (Int.castRingHom R) psiA) +
        X * expand 5 (NeZero.ne 5) (map (Int.castRingHom R) psiB) +
        X ^ 3 * expand 25 (NeZero.ne 25) (ramanujanPsi R) := by
  have hz : ramanujanPsi ℤ = expand 5 (NeZero.ne 5) psiA + X * expand 5 (NeZero.ne 5) psiB +
      X ^ 3 * expand 25 (NeZero.ne 25) (ramanujanPsi ℤ) := by
    have hs := eq_sum_expand_dissect (NeZero.ne 5) (ramanujanPsi ℤ)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      one_mul, pow_one, dissect_five_zero_of (Or.inl rfl), dissect_five_zero_of (Or.inr rfl),
      map_zero, mul_zero, mul_zero, add_zero, add_zero, dissect_five_three_psi,
      ← expand_mul 5 (NeZero.ne 5) 5 (NeZero.ne 5)] at hs
    simpa [psiA, psiB] using hs
  simpa only [map_add, map_mul, map_pow, map_X, map_int_cast_expand, map_int_cast_ramanujanPsi]
    using congrArg (fun g ↦ map (Int.castRingHom R) g) hz

private lemma two_mul_int_pent5A (m : ℤ) : 2 * (m * (5 * m - 1) / 2) = m * (5 * m - 1) := by
  refine Int.mul_ediv_cancel' ?_; rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ⟨k * (5 * (2 * k) - 1), by ring⟩
  · exact ⟨(2 * k + 1) * (5 * k + 2), by ring⟩

private lemma two_mul_int_pent5B (n : ℤ) : 2 * (n * (5 * n - 3) / 2) = n * (5 * n - 3) := by
  refine Int.mul_ediv_cancel' ?_; rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨k * (5 * (2 * k) - 3), by ring⟩
  · exact ⟨(2 * k + 1) * (5 * k + 1), by ring⟩

private lemma two_mul_tri_int (k : ℕ) :
    (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
  have h : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = ((k * (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast two_mul_tri_nat k
  push_cast at h; exact h

private lemma coeff_psi_of_iff {f : ℤ⟦X⟧} {m r : ℕ} (hm0 : m ≠ 0)
    (hf : f = dissect m r (ramanujanPsi ℤ)) {u : ℤ → ℤ} {a : ℕ}
    (hiff : (∃ x : ℤ, u x = (a : ℤ)) ↔ ∃ k : ℕ, k * (k + 1) / 2 = m * a + r) :
    ((∃ x : ℤ, u x = (a : ℤ)) → f.coeff a = 1) ∧
      ((¬ ∃ x : ℤ, u x = (a : ℤ)) → f.coeff a = 0) := by
  have _ := hm0; subst hf; rw [coeff_dissect]
  refine ⟨fun h ↦ ?_, fun h ↦ coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ h (hiff.mpr ⟨k, hk⟩)⟩
  obtain ⟨k, hk⟩ := hiff.mp h; rw [← hk, coeff_ramanujanPsi_tri]

private lemma coeff_ramanujanPsi_int_spec (a : ℕ) :
    ((∃ j : ℤ, 2 * j ^ 2 + j = (a : ℤ)) → (ramanujanPsi ℤ).coeff a = 1) ∧
      ((¬ ∃ j : ℤ, 2 * j ^ 2 + j = (a : ℤ)) → (ramanujanPsi ℤ).coeff a = 0) := by
  have h1 : ramanujanPsi ℤ = dissect 1 0 (ramanujanPsi ℤ) := by
    ext n; rw [coeff_dissect, one_mul, add_zero]
  refine coeff_psi_of_iff one_ne_zero h1 ?_; rw [one_mul, add_zero]; constructor
  · rintro ⟨j, hj⟩; rcases le_or_gt 0 j with hj0 | hj0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      exact ⟨2 * m, by have h := two_mul_tri_int (2 * m); push_cast at h; nlinarith⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j - 1 by omega)
      have h := two_mul_tri_int (2 * m + 1); push_cast at h
      exact ⟨2 * m + 1, by rw [show j = -(m : ℤ) - 1 by omega] at hj; nlinarith⟩
  · rintro ⟨k, hk⟩; have hc := two_mul_tri_int k; rw [hk] at hc
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;>
      [exact ⟨(m : ℤ), by push_cast at hc; linarith⟩;
       exact ⟨-((m : ℤ) + 1), by push_cast at hc; linarith⟩]

private lemma coeff_psiA_spec (a : ℕ) :
    ((∃ m : ℤ, m * (5 * m - 1) / 2 = (a : ℤ)) → psiA.coeff a = 1) ∧
      ((¬ ∃ m : ℤ, m * (5 * m - 1) / 2 = (a : ℤ)) → psiA.coeff a = 0) := by
  refine coeff_psi_of_iff (NeZero.ne 5) rfl ?_; rw [add_zero]; constructor
  · rintro ⟨m, hm⟩; have h2m := two_mul_int_pent5A m
    rcases le_or_gt m 0 with hm0 | hm0
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have h := two_mul_tri_int (5 * q); push_cast at h
      exact ⟨5 * q, by rw [show m = -(q : ℤ) by omega] at h2m hm; nlinarith⟩
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
      have h := two_mul_tri_int (5 * q + 4); push_cast at h
      exact ⟨5 * q + 4, by rw [show m = (q : ℤ) + 1 by omega] at h2m hm; nlinarith⟩
  · rintro ⟨k, hk⟩; set q := k / 5; have hc := two_mul_tri_int k; rw [hk] at hc
    rcases tri_mod_five_cases k with ⟨hmod, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hmod, _⟩ <;>
      [(have := two_mul_int_pent5A (-(q : ℤ)); rw [show k = 5 * q by omega] at hc
        push_cast at hc; exact ⟨-(q : ℤ), by linarith⟩); omega; omega; omega;
       (have := two_mul_int_pent5A ((q : ℤ) + 1); rw [show k = 5 * q + 4 by omega] at hc
        push_cast at hc; exact ⟨(q : ℤ) + 1, by linarith⟩)]

private lemma coeff_psiB_spec (b : ℕ) :
    ((∃ n : ℤ, n * (5 * n - 3) / 2 = (b : ℤ)) → psiB.coeff b = 1) ∧
      ((¬ ∃ n : ℤ, n * (5 * n - 3) / 2 = (b : ℤ)) → psiB.coeff b = 0) := by
  refine coeff_psi_of_iff (NeZero.ne 5) rfl ?_; constructor
  · rintro ⟨n, hn⟩; have h2n := two_mul_int_pent5B n
    rcases le_or_gt n 0 with hn0 | hn0
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have h := two_mul_tri_int (5 * q + 1); push_cast at h
      exact ⟨5 * q + 1, by rw [show n = -(q : ℤ) by omega] at h2n hn; nlinarith⟩
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 by omega)
      have h := two_mul_tri_int (5 * q + 3); push_cast at h
      exact ⟨5 * q + 3, by rw [show n = (q : ℤ) + 1 by omega] at h2n hn; nlinarith⟩
  · rintro ⟨k, hk⟩; set q := k / 5; have hc := two_mul_tri_int k; rw [hk] at hc
    rcases tri_mod_five_cases k with ⟨_, h⟩ | ⟨hmod, _⟩ | ⟨_, h⟩ | ⟨hmod, _⟩ | ⟨_, h⟩ <;>
      [omega;
       (have := two_mul_int_pent5B (-(q : ℤ)); rw [show k = 5 * q + 1 by omega] at hc
        push_cast at hc; exact ⟨-(q : ℤ), by linarith⟩); omega;
       (have := two_mul_int_pent5B ((q : ℤ) + 1); rw [show k = 5 * q + 3 by omega] at hc
        push_cast at hc; exact ⟨(q : ℤ) + 1, by linarith⟩); omega]

private lemma coeff_mul_eq_card_filter {f g : ℤ⟦X⟧} {u v : ℤ → ℤ}
    (hu_bd : ∀ x : ℤ, 0 ≤ u x ∧ x ≤ u x ∧ -x ≤ u x)
    (hv_bd : ∀ y : ℤ, 0 ≤ v y ∧ y ≤ v y ∧ -y ≤ v y)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hf : ∀ a : ℕ, ((∃ x : ℤ, u x = (a : ℤ)) → f.coeff a = 1) ∧
      ((¬ ∃ x : ℤ, u x = (a : ℤ)) → f.coeff a = 0))
    (hg : ∀ b : ℕ, ((∃ y : ℤ, v y = (b : ℤ)) → g.coeff b = 1) ∧
      ((¬ ∃ y : ℤ, v y = (b : ℤ)) → g.coeff b = 0)) (N : ℕ) :
    (f * g).coeff N =
      (((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
        fun p ↦ u p.1 + v p.2 = (N : ℤ)).card : ℤ) := by
  classical
  rw [coeff_mul]
  have hterm : ∀ ab : ℕ × ℕ, f.coeff ab.1 * g.coeff ab.2 =
      if (∃ x : ℤ, u x = (ab.1 : ℤ)) ∧ (∃ y : ℤ, v y = (ab.2 : ℤ)) then 1 else 0 := by
    intro ⟨a, b⟩; split_ifs with h
    · rw [(hf a).1 h.1, (hg b).1 h.2, mul_one]
    · by_cases ha : ∃ x : ℤ, u x = (a : ℤ) <;>
        [rw [(hg b).2 fun hb ↦ h ⟨ha, hb⟩, mul_zero]; rw [(hf a).2 ha, zero_mul]]
  simp_rw [hterm]; rw [Finset.sum_boole, Nat.cast_inj]; symm
  refine Finset.card_nbij (fun p : ℤ × ℤ ↦ ((u p.1).toNat, (v p.2).toNat)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
    have := (hu_bd p.1).1; have := (hv_bd p.2).1; exact ⟨by omega, ⟨p.1, by omega⟩, ⟨p.2, by omega⟩⟩
  · intro p₁ _ p₂ _ heq; simp only [Prod.mk.injEq] at heq
    have := (hu_bd p₁.1).1; have := (hu_bd p₂.1).1; have := (hv_bd p₁.2).1; have := (hv_bd p₂.2).1
    exact Prod.ext (hu_inj (by omega)) (hv_inj (by omega))
  · rintro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hab
    obtain ⟨hsum, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hab; have hbx := hu_bd x; have hby := hv_bd y
    refine ⟨(x, y), ?_, Prod.ext (by dsimp; rw [hx]; simp) (by dsimp; rw [hy]; simp)⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩

private lemma hex_bound_inj :
    (∀ x : ℤ, 0 ≤ 2 * x ^ 2 + x ∧ x ≤ 2 * x ^ 2 + x ∧ -x ≤ 2 * x ^ 2 + x) ∧
      Function.Injective (fun x : ℤ ↦ 2 * x ^ 2 + x) := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx <;> exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rcases mul_eq_zero.mp (show (x - y) * (2 * (x + y) + 1) = 0 by linarith) with h | h <;> omega

private lemma pent5A_bound_inj :
    (∀ m : ℤ, 0 ≤ m * (5 * m - 1) / 2 ∧ m ≤ m * (5 * m - 1) / 2 ∧ -m ≤ m * (5 * m - 1) / 2) ∧
      Function.Injective (fun m : ℤ ↦ m * (5 * m - 1) / 2) := by
  refine ⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
  · have := two_mul_int_pent5A m
    rcases lt_trichotomy m 0 with hm | rfl | hm <;> exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have := two_mul_int_pent5A m₁; have := two_mul_int_pent5A m₂
    rcases mul_eq_zero.mp (show (m₁ - m₂) * (5 * (m₁ + m₂) - 1) = 0 by linarith) with
      h | h <;> omega

private lemma pent5B_bound_inj :
    (∀ n : ℤ, 0 ≤ n * (5 * n - 3) / 2 ∧ n ≤ n * (5 * n - 3) / 2 ∧ -n ≤ n * (5 * n - 3) / 2) ∧
      Function.Injective (fun n : ℤ ↦ n * (5 * n - 3) / 2) := by
  refine ⟨fun n ↦ ?_, fun n₁ n₂ hn ↦ ?_⟩
  · have := two_mul_int_pent5B n
    rcases lt_trichotomy n 0 with hn | rfl | hn <;> exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have := two_mul_int_pent5B n₁; have := two_mul_int_pent5B n₂
    rcases mul_eq_zero.mp (show (n₁ - n₂) * (5 * (n₁ + n₂) - 3) = 0 by linarith) with
      h | h <;> omega

private def rotQuad : Fin 4 → ℤ × ℤ → ℤ × ℤ
  | 0, p => p | 1, p => (-p.2, p.1) | 2, p => (-p.1, -p.2) | 3, p => (p.2, -p.1)

private lemma rotQuad_sq_sum (r : Fin 4) (p : ℤ × ℤ) :
    (rotQuad r p).1 ^ 2 + (rotQuad r p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  fin_cases r <;> dsimp [rotQuad] <;> ring

private lemma gauss_parity {x y : ℤ} {N : ℕ} (h : x ^ 2 + y ^ 2 = 4 * (N : ℤ) + 1) :
    (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by
  have sq_mod : ∀ z : ℤ, z ^ 2 % 2 = z % 2 := fun z ↦ by
    rcases Int.even_or_odd' z with ⟨t, rfl | rfl⟩
    · rw [show (2 * t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
    · rw [show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
  have := sq_mod x; have := sq_mod y; omega

private def gaussSolSet (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(4 * (N : ℤ) + 1)) (4 * (N : ℤ) + 1) ×ˢ
      Finset.Icc (-(4 * (N : ℤ) + 1)) (4 * (N : ℤ) + 1)).filter
    fun p ↦ p.1 ^ 2 + p.2 ^ 2 = 4 * (N : ℤ) + 1

private lemma mem_gaussSolSet {N : ℕ} {p : ℤ × ℤ} :
    p ∈ gaussSolSet N ↔ p.1 ^ 2 + p.2 ^ 2 = 4 * (N : ℤ) + 1 := by
  simp only [gaussSolSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, h⟩⟩

private def unrotGauss (p : ℤ × ℤ) : Fin 4 × ℤ × ℤ :=
  if p.1 % 2 = 1 then
    if (p.1 + p.2) % 4 = 1 then (0, p) else (2, (-p.1, -p.2))
  else if (p.2 - p.1) % 4 = 1 then (1, (p.2, -p.1)) else (3, (-p.2, p.1))

private lemma unrotGauss_spec {x y : ℤ} {N : ℕ} (h : x ^ 2 + y ^ 2 = 4 * (N : ℤ) + 1) :
    let q := unrotGauss (x, y)
    rotQuad q.1 q.2 = (x, y) ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = 4 * (N : ℤ) + 1 ∧
      q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 0 ∧ (q.2.1 + q.2.2) % 4 = 1 := by
  dsimp only [unrotGauss]
  rcases gauss_parity h with ⟨hx1, hy0⟩ | ⟨hx0, hy1⟩
  · rw [ite_eq_left hx1]
    by_cases hm : (x + y) % 4 = 1 <;> [rw [ite_eq_left hm]; rw [ite_eq_right hm]]
    · exact ⟨rfl, h, hx1, hy0, hm⟩
    · exact ⟨by dsimp [rotQuad]; simp only [neg_neg], by dsimp; linarith,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · rw [ite_eq_right (by omega)]
    by_cases hm : (y - x) % 4 = 1 <;> [rw [ite_eq_left hm]; rw [ite_eq_right hm]] <;>
      exact ⟨by dsimp [rotQuad]; simp only [neg_neg], by dsimp; linarith,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private lemma unrotGauss_rotQuad (r : Fin 4) {a b : ℤ}
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hm : (a + b) % 4 = 1) :
    unrotGauss (rotQuad r (a, b)) = (r, (a, b)) := by
  fin_cases r <;> dsimp [rotQuad, unrotGauss] <;>
    [rw [ite_eq_left (by omega), ite_eq_left (by omega)];
     rw [ite_eq_right (by omega), ite_eq_left (by omega)];
     rw [ite_eq_left (by omega), ite_eq_right (by omega)];
     rw [ite_eq_right (by omega), ite_eq_right (by omega)]] <;>
    simp only [neg_neg]

private lemma four_mul_coeff_psi_sq (N : ℕ) :
    4 * (ramanujanPsi ℤ ^ 2).coeff N = ((gaussSolSet N).card : ℤ) := by
  rw [sq, coeff_mul_eq_card_filter hex_bound_inj.1 hex_bound_inj.1
    hex_bound_inj.2 hex_bound_inj.2 coeff_ramanujanPsi_int_spec coeff_ramanujanPsi_int_spec]
  norm_cast
  set S := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    fun p ↦ 2 * p.1 ^ 2 + p.1 + (2 * p.2 ^ 2 + p.2) = (N : ℤ)
  rw [show 4 * S.card = ((Finset.univ : Finset (Fin 4)) ×ˢ S).card by simp [Finset.card_product]]
  refine Finset.card_nbij' (fun rp ↦ rotQuad rp.1 (2 * rp.2.1 + 2 * rp.2.2 + 1,
      2 * rp.2.2 - 2 * rp.2.1))
    (fun xy ↦ let q := unrotGauss xy; (q.1, ((q.2.1 - q.2.2 - 1) / 4, (q.2.1 + q.2.2 - 1) / 4)))
    ?_ ?_ ?_ ?_
  · rintro ⟨r, ⟨j, k⟩⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, S,
      Finset.mem_filter] at hmem
    rw [Finset.mem_coe, mem_gaussSolSet, rotQuad_sq_sum]; dsimp only; linarith [hmem.2]
  · intro ⟨x, y⟩ hxy; rw [Finset.mem_coe, mem_gaussSolSet] at hxy
    obtain ⟨_, hsq, ha, hb, hm⟩ := unrotGauss_spec hxy
    set a := (unrotGauss (x, y)).2.1; set b := (unrotGauss (x, y)).2.2
    have ha' : a % 2 = 1 := ha; have hb' : b % 2 = 0 := hb; have hm' : (a + b) % 4 = 1 := hm
    set j := (a - b - 1) / 4; set k := (a + b - 1) / 4
    have hsum : 2 * j ^ 2 + j + (2 * k ^ 2 + k) = (N : ℤ) := by
      rw [show a = 2 * j + 2 * k + 1 by omega, show b = 2 * k - 2 * j by omega] at hsq; linarith
    have := hex_bound_inj.1 j; have := hex_bound_inj.1 k
    simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, S,
      Finset.mem_filter, Finset.mem_Icc] using ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsum⟩
  · rintro ⟨r, ⟨j, k⟩⟩ _; dsimp only
    rw [unrotGauss_rotQuad r (by omega) (by omega) (by omega)]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · intro ⟨x, y⟩ hxy; rw [Finset.mem_coe, mem_gaussSolSet] at hxy
    obtain ⟨hrot, _, ha, hb, hm⟩ := unrotGauss_spec hxy
    set a := (unrotGauss (x, y)).2.1; set b := (unrotGauss (x, y)).2.2
    have ha' : a % 2 = 1 := ha; have hb' : b % 2 = 0 := hb; have hm' : (a + b) % 4 = 1 := hm
    have heq : (2 * ((a - b - 1) / 4) + 2 * ((a + b - 1) / 4) + 1,
        2 * ((a + b - 1) / 4) - 2 * ((a - b - 1) / 4)) = (a, b) := Prod.ext (by omega) (by omega)
    dsimp only; rw [heq, hrot]

private lemma four_mul_coeff_psi_sq_div (N : ℕ) :
    4 * (X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)).coeff N =
      (((gaussSolSet N).filter fun p ↦ (5 : ℤ) ∣ p.1 - 2 * p.2).card : ℤ) := by
  by_cases hmod : N % 5 = 1
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = 5 * M + 1 := ⟨N / 5, by omega⟩
    have hc : (X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)).coeff (5 * M + 1) =
        (ramanujanPsi ℤ ^ 2).coeff M := by
      rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', ite_eq_left (by omega),
        show 5 * M + 1 - 1 = 5 * M by omega, coeff_expand_mul]
    rw [hc, four_mul_coeff_psi_sq M]; norm_cast; symm
    refine Finset.card_nbij' (fun p ↦ ((p.1 - 2 * p.2) / 5, (2 * p.1 + p.2) / 5))
      (fun uv ↦ (uv.1 + 2 * uv.2, -2 * uv.1 + uv.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter, mem_gaussSolSet] at hab ⊢
      obtain ⟨hsq, ⟨k, hk⟩⟩ := hab; have hk2 : 2 * a + b = 5 * (2 * k + b) := by linarith
      set u := (a - 2 * b) / 5; set v := (2 * a + b) / 5
      have hu : 5 * u = a - 2 * b := (by omega); have hv : 5 * v = 2 * a + b := (by omega)
      have h25 : 25 * (u ^ 2 + v ^ 2) = 25 * (4 * (M : ℤ) + 1) := by
        rw [show 25 * (u ^ 2 + v ^ 2) = (5 * u) ^ 2 + (5 * v) ^ 2 by ring, hu, hv,
          show (a - 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) by ring, hsq]
        push_cast; ring
      linarith
    · intro ⟨u, v⟩ huv; simp only [Finset.mem_coe, Finset.mem_filter, mem_gaussSolSet] at huv ⊢
      exact ⟨by push_cast; nlinarith, ⟨u, by ring⟩⟩
    · intro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter] at hab
      obtain ⟨_, ⟨k, hk⟩⟩ := hab; ext <;> dsimp <;> omega
    · intro ⟨u, v⟩ _; ext <;> dsimp <;> omega
  · have hc : (X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)).coeff N = 0 := by
      rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul']
      split_ifs with h1; exacts [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega), rfl]
    rw [hc, mul_zero]; symm; norm_cast; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨a, b⟩ hab ⟨k, hk⟩; rw [mem_gaussSolSet] at hab
    have h2 : 2 * a + b = 5 * (2 * k + b) := by linarith
    have h5 : (a - 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) := by ring
    rw [hk, h2, hab] at h5; have : 5 * (k ^ 2 + (2 * k + b) ^ 2) = 4 * (N : ℤ) + 1 := (by linarith)
    omega

private def unrotFive (p : ℤ × ℤ) : Fin 4 × ℤ × ℤ :=
  if (p.1 - 2 * p.2) % 5 = 1 then (0, p)
  else if (p.1 - 2 * p.2) % 5 = 3 then (1, (p.2, -p.1))
  else if (p.1 - 2 * p.2) % 5 = 4 then (2, (-p.1, -p.2))
  else (3, (-p.2, p.1))

private lemma unrotFive_spec {x y : ℤ} {N : ℕ} (h : x ^ 2 + y ^ 2 = 4 * (N : ℤ) + 1)
    (hnd : ¬ (5 : ℤ) ∣ x - 2 * y) :
    let q := unrotFive (x, y)
    rotQuad q.1 q.2 = (x, y) ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = 4 * (N : ℤ) + 1 ∧
      (q.2.1 - 2 * q.2.2) % 5 = 1 := by
  dsimp only [unrotFive]
  rcases show (x - 2 * y) % 5 = 1 ∨ (x - 2 * y) % 5 = 2 ∨ (x - 2 * y) % 5 = 3 ∨
      (x - 2 * y) % 5 = 4 by omega with hr | hr | hr | hr
  · rw [ite_eq_left hr]; exact ⟨rfl, h, hr⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨by dsimp [rotQuad]; simp only [neg_neg], by dsimp; linarith, by dsimp; omega⟩
  · rw [ite_eq_right (by omega), ite_eq_left hr]
    exact ⟨by dsimp [rotQuad]; simp only [neg_neg], by dsimp; linarith, by dsimp; omega⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
    exact ⟨by dsimp [rotQuad]; simp only [neg_neg], by dsimp; linarith, by dsimp; omega⟩

private lemma unrotFive_rotQuad (r : Fin 4) {a b : ℤ} (hm : (a - 2 * b) % 5 = 1) :
    unrotFive (rotQuad r (a, b)) = (r, (a, b)) := by
  fin_cases r <;> dsimp [rotQuad, unrotFive] <;>
    [rw [ite_eq_left hm];
     rw [ite_eq_right (by omega), ite_eq_left (by omega)];
     rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)];
     rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]] <;>
    simp only [neg_neg]

private lemma four_mul_coeff_psiA_mul_psiB (N : ℕ) :
    4 * (psiA * psiB).coeff N =
      (((gaussSolSet N).filter fun p ↦ ¬ (5 : ℤ) ∣ p.1 - 2 * p.2).card : ℤ) := by
  rw [coeff_mul_eq_card_filter pent5A_bound_inj.1 pent5B_bound_inj.1
    pent5A_bound_inj.2 pent5B_bound_inj.2 coeff_psiA_spec coeff_psiB_spec]
  norm_cast
  set S := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    fun p ↦ p.1 * (5 * p.1 - 1) / 2 + p.2 * (5 * p.2 - 3) / 2 = (N : ℤ)
  rw [show 4 * S.card = ((Finset.univ : Finset (Fin 4)) ×ˢ S).card by simp [Finset.card_product]]
  refine Finset.card_nbij'
    (fun rp ↦ rotQuad rp.1 (1 - rp.2.1 - 3 * rp.2.2, -3 * rp.2.1 + rp.2.2))
    (fun xy ↦ let q := unrotFive xy
      let d := (q.2.1 - 2 * q.2.2 - 1) / 5; let s := (2 - 2 * q.2.1 - q.2.2) / 5
      (q.1, ((s + d) / 2, (s - d) / 2))) ?_ ?_ ?_ ?_
  · rintro ⟨r, ⟨m, n⟩⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, S,
      Finset.mem_filter] at hmem
    rw [Finset.mem_coe, Finset.mem_filter, mem_gaussSolSet, rotQuad_sq_sum]
    have := two_mul_int_pent5A m; have := two_mul_int_pent5B n
    refine ⟨by dsimp only; linarith [hmem.2], ?_⟩
    fin_cases r <;> dsimp [rotQuad] <;> omega
  · intro ⟨x, y⟩ hxy; simp only [Finset.mem_coe, Finset.mem_filter, mem_gaussSolSet] at hxy
    obtain ⟨_, hsq, hm5⟩ := unrotFive_spec hxy.1 hxy.2
    set a := (unrotFive (x, y)).2.1; set b := (unrotFive (x, y)).2.2
    have hm5' : (a - 2 * b) % 5 = 1 := hm5
    set d := (a - 2 * b - 1) / 5; set s := (2 - 2 * a - b) / 5
    have hpar := gauss_parity hsq; set m := (s + d) / 2; set n := (s - d) / 2
    have := two_mul_int_pent5A m; have := two_mul_int_pent5B n
    have hsum : m * (5 * m - 1) / 2 + n * (5 * n - 3) / 2 = (N : ℤ) := by
      rw [show a = 1 - m - 3 * n by omega, show b = -3 * m + n by omega] at hsq; nlinarith
    have := pent5A_bound_inj.1 m; have := pent5B_bound_inj.1 n
    simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, S,
      Finset.mem_filter, Finset.mem_Icc] using ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsum⟩
  · rintro ⟨r, ⟨m, n⟩⟩ _; dsimp only
    rw [unrotFive_rotQuad r (by omega)]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · intro ⟨x, y⟩ hxy; simp only [Finset.mem_coe, Finset.mem_filter, mem_gaussSolSet] at hxy
    obtain ⟨hrot, hsq, hm5⟩ := unrotFive_spec hxy.1 hxy.2
    set a := (unrotFive (x, y)).2.1; set b := (unrotFive (x, y)).2.2
    have hm5' : (a - 2 * b) % 5 = 1 := hm5; have hpar := gauss_parity hsq
    set d := (a - 2 * b - 1) / 5; set s := (2 - 2 * a - b) / 5
    dsimp only; rw [show (1 - (s + d) / 2 - 3 * ((s - d) / 2), -3 * ((s + d) / 2) + (s - d) / 2)
      = (a, b) from Prod.ext (by omega) (by omega), hrot]

private lemma ramanujanPsi_sq_int_eq :
    ramanujanPsi ℤ ^ 2 = psiA * psiB + X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2) := by
  ext N; rw [map_add]
  have h4 : 4 * (ramanujanPsi ℤ ^ 2).coeff N = 4 * ((psiA * psiB).coeff N +
      (X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)).coeff N) := by
    rw [mul_add, four_mul_coeff_psi_sq, four_mul_coeff_psiA_mul_psiB, four_mul_coeff_psi_sq_div]
    norm_cast; rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := gaussSolSet N) _).symm
  linarith

end ModFivePsiIdentity

section ModFiveCongruences

private lemma dissect_five_sum (g₀ g₁ g₂ g₃ g₄ : (ZMod 5)⟦X⟧) :
    let s := expand 5 (NeZero.ne 5) g₀ + X * expand 5 (NeZero.ne 5) g₁ +
      X ^ 2 * expand 5 (NeZero.ne 5) g₂ + X ^ 3 * expand 5 (NeZero.ne 5) g₃ +
      X ^ 4 * expand 5 (NeZero.ne 5) g₄
    dissect 5 1 s = g₁ ∧ dissect 5 2 s = g₂ ∧ dissect 5 4 s = g₄ := by
  intro s
  have hk : ∀ (r k : ℕ) (g : (ZMod 5)⟦X⟧), r < 5 → k < 5 →
      dissect 5 r (X ^ k * expand 5 (NeZero.ne 5) g) = if r = k then g else 0 := by
    intro r k g hr hk5
    rw [dissect_X_pow_mul_expand (NeZero.ne 5) hr k g, Nat.mod_eq_of_lt hk5,
      Nat.div_eq_of_lt hk5, pow_zero, one_mul]
    rcases eq_or_ne r k with rfl | hrk <;> [simp; simp [hrk, Ne.symm hrk]]
  have h0 : ∀ r < 5, dissect 5 r (expand 5 (NeZero.ne 5) g₀) = if r = 0 then g₀ else 0 :=
    fun r hr ↦ by simpa using hk r 0 g₀ hr (by decide)
  have h1 : ∀ r < 5, dissect 5 r (X * expand 5 (NeZero.ne 5) g₁) = if r = 1 then g₁ else 0 :=
    fun r hr ↦ by simpa using hk r 1 g₁ hr (by decide)
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [dissect_add, dissect_add, dissect_add, dissect_add, h0 _ (by decide), h1 _ (by decide),
      hk _ 2 g₂ (by decide) (by decide), hk _ 3 g₃ (by decide) (by decide),
      hk _ 4 g₄ (by decide) (by decide)] <;> simp

private lemma podCount_mod_five_of_dissect_zero {n : ℕ}
    (h : (rescale (-1 : ZMod 5) (Nat.Partition.podSeries (ZMod 5))).coeff n = 0) :
    Nat.Partition.podCount n ≡ 0 [MOD 5] := by
  rw [coeff_rescale, Nat.Partition.coeff_podSeries] at h
  have h0 : (-1 : ZMod 5) ^ n * ((-1 : ZMod 5) ^ n * (Nat.Partition.podCount n : ZMod 5)) = 0 :=
    by rw [h, mul_zero]
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h0
  rwa [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]

private lemma dissect_five_psi_dissections :
    let F : (ZMod 5)⟦X⟧ := rescale (-1 : ZMod 5) (Nat.Partition.podSeries (ZMod 5))
    let D := dissect 5 1 (dissect 5 4 (dissect 5 2 F))
    dissect 5 1 D = 0 ∧ dissect 5 2 D = 0 := by
  intro F D
  set Ψ := ramanujanPsi (ZMod 5); set A₅ := map (Int.castRingHom (ZMod 5)) psiA
  set B₅ := map (Int.castRingHom (ZMod 5)) psiB
  set E := expand (R := ZMod 5) 5 (NeZero.ne 5); set c := E Ψ
  have hFΨ : F * Ψ = 1 := by
    simpa only [map_mul, rescale_rescale, neg_one_mul, neg_neg, rescale_one, RingHom.id_apply,
      map_one] using congrArg (fun g ↦ rescale (-1 : ZMod 5) g)
        (podSeries_mul_rescale_neg_one_ramanujanPsi (ZMod 5))
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩; have hΨ5 := pow_prime_eq_expand 5 Ψ
  have hFE : F * E Ψ = Ψ ^ 4 := by
    rw [← hΨ5, show F * Ψ ^ 5 = (F * Ψ) * Ψ ^ 4 by ring, hFΨ, one_mul]
  have hΨ_split : Ψ = E A₅ + X * E B₅ + X ^ 3 * E c := by
    have h := ramanujanPsi_eq_expand_five_add (ZMod 5)
    rwa [expand_mul 5 (NeZero.ne 5) 5 (NeZero.ne 5)] at h
  have hΨ2 : Ψ ^ 2 = A₅ * B₅ + X * E (Ψ ^ 2) := by
    simpa only [map_pow, map_add, map_mul, map_X, map_int_cast_expand, map_int_cast_ramanujanPsi]
      using congrArg (fun g ↦ map (Int.castRingHom (ZMod 5)) g) ramanujanPsi_sq_int_eq
  have hc2 : c ^ 2 = E (Ψ ^ 2) := (map_pow E Ψ 2).symm
  have h5 : (5 : (ZMod 5)⟦X⟧) = 0 := by
    simpa [show (5 : ZMod 5) = 0 from rfl] using (map_ofNat (C (R := ZMod 5)) 5).symm
  have h6 : (6 : (ZMod 5)⟦X⟧) = 1 := by linear_combination h5
  have h12 : (12 : (ZMod 5)⟦X⟧) = 2 := by linear_combination 2 * h5
  have hE_X : (X ^ 5 : (ZMod 5)⟦X⟧) = E X := by simp [E]
  have hΨ4_dis : dissect 5 2 (Ψ ^ 4) = Ψ ^ 4 := by
    have h4 : Ψ ^ 4 = E (A₅ ^ 4 + 12 * X * A₅ * B₅ ^ 2 * c + 4 * X ^ 2 * B₅ * c ^ 3) +
        X * E (4 * A₅ ^ 3 * B₅ + 4 * X * B₅ ^ 3 * c + 6 * X * A₅ ^ 2 * c ^ 2) +
        X ^ 2 * E (6 * A₅ ^ 2 * B₅ ^ 2 + 12 * X * A₅ * B₅ * c ^ 2 + X ^ 2 * c ^ 4) +
        X ^ 3 * E (4 * A₅ * B₅ ^ 3 + 4 * A₅ ^ 3 * c + 6 * X * B₅ ^ 2 * c ^ 2) +
        X ^ 4 * E (B₅ ^ 4 + 12 * A₅ ^ 2 * B₅ * c + 4 * X * A₅ * c ^ 3) := by
      conv_lhs => rw [hΨ_split]
      simp only [map_add, map_mul, map_pow, map_ofNat]; rw [← hE_X]; ring
    nth_rw 1 [h4]
    rw [(dissect_five_sum _ _ _ _ _).2.1, h6, h12,
      show c ^ 4 = E (Ψ ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2], hc2,
      show 1 * A₅ ^ 2 * B₅ ^ 2 + 2 * X * A₅ * B₅ * E (Ψ ^ 2) + X ^ 2 * E (Ψ ^ 2) ^ 2 =
        (A₅ * B₅ + X * E (Ψ ^ 2)) ^ 2 by ring, ← hΨ2]; ring
  have hD2 : dissect 5 2 F = Ψ ^ 3 := by
    have hd := congrArg (dissect 5 2) hFE
    rw [dissect_mul_expand (NeZero.ne 5) (by decide), hΨ4_dis] at hd
    rw [show dissect 5 2 F = (dissect 5 2 F * Ψ) * F by
        rw [mul_assoc, mul_comm Ψ F, hFΨ, mul_one],
      hd, show Ψ ^ 4 * F = Ψ ^ 3 * (F * Ψ) by ring, hFΨ, mul_one]
  have hΨ3_eq : Ψ ^ 3 = E (A₅ ^ 3 + 3 * X * B₅ ^ 2 * c) +
      X * E (3 * A₅ ^ 2 * B₅ + 3 * X * A₅ * c ^ 2) +
      X ^ 2 * E (3 * A₅ * B₅ ^ 2 + 3 * X * B₅ * c ^ 2) +
      X ^ 3 * E (B₅ ^ 3 + 3 * A₅ ^ 2 * c) + X ^ 4 * E (6 * A₅ * B₅ * c + X * c ^ 3) := by
    conv_lhs => rw [hΨ_split]
    simp only [map_add, map_mul, map_pow, map_ofNat]; rw [← hE_X]; ring
  have hD4 : dissect 5 4 (dissect 5 2 F) = Ψ ^ 2 * E Ψ := by
    rw [hD2, hΨ3_eq, (dissect_five_sum _ _ _ _ _).2.2, h6, one_mul, pow_succ, hc2,
      show A₅ * B₅ * c + X * (E (Ψ ^ 2) * c) = (A₅ * B₅ + X * E (Ψ ^ 2)) * E Ψ by
        dsimp only [c]; ring, ← hΨ2]
  have hΨ2_dis1 : dissect 5 1 (Ψ ^ 2) = 2 * Ψ ^ 2 - X * E (Ψ ^ 2) := by
    have h2eq : Ψ ^ 2 = E (A₅ ^ 2) + X * E (2 * A₅ * B₅ + X * c ^ 2) + X ^ 2 * E (B₅ ^ 2) +
        X ^ 3 * E (2 * A₅ * c) + X ^ 4 * E (2 * B₅ * c) := by
      conv_lhs => rw [hΨ_split]
      simp only [map_add, map_mul, map_pow, map_ofNat]; rw [← hE_X]; ring
    nth_rw 1 [h2eq]; rw [(dissect_five_sum _ _ _ _ _).1, hc2,
      show 2 * A₅ * B₅ + X * E (Ψ ^ 2) = 2 * (A₅ * B₅ + X * E (Ψ ^ 2)) - X * E (Ψ ^ 2) by
        ring, ← hΨ2]
  have hD1 : D = 2 * Ψ ^ 3 - X * E (Ψ ^ 2) * Ψ := by
    dsimp only [D]; rw [hD4, dissect_mul_expand (NeZero.ne 5) (by decide), hΨ2_dis1]; ring
  have hXE : X * E (Ψ ^ 2) * Ψ = E 0 + X * E (Ψ ^ 2 * A₅) + X ^ 2 * E (Ψ ^ 2 * B₅) +
      X ^ 3 * E 0 + X ^ 4 * E (Ψ ^ 2 * E Ψ) := by
    nth_rw 2 [hΨ_split]
    simp only [map_mul, map_zero, mul_zero, zero_add]; ring
  constructor
  · rw [hD1, dissect_sub, show (2 : (ZMod 5)⟦X⟧) * Ψ ^ 3 = C 2 * Ψ ^ 3 from rfl,
      dissect_C_mul, show C (2 : ZMod 5) = 2 from rfl, hΨ3_eq,
      (dissect_five_sum _ _ _ _ _).1, hXE, (dissect_five_sum _ _ _ _ _).1,
      show 2 * (3 * A₅ ^ 2 * B₅ + 3 * X * A₅ * c ^ 2) - Ψ ^ 2 * A₅ =
        6 * A₅ * (A₅ * B₅ + X * c ^ 2) - Ψ ^ 2 * A₅ by ring, h6, one_mul, hc2, ← hΨ2]; ring
  · rw [hD1, dissect_sub, show (2 : (ZMod 5)⟦X⟧) * Ψ ^ 3 = C 2 * Ψ ^ 3 from rfl,
      dissect_C_mul, show C (2 : ZMod 5) = 2 from rfl, hΨ3_eq,
      (dissect_five_sum _ _ _ _ _).2.1, hXE, (dissect_five_sum _ _ _ _ _).2.1,
      show 2 * (3 * A₅ * B₅ ^ 2 + 3 * X * B₅ * c ^ 2) - Ψ ^ 2 * B₅ =
        6 * B₅ * (A₅ * B₅ + X * c ^ 2) - Ψ ^ 2 * B₅ by ring, h6, one_mul, hc2, ← hΨ2]; ring

/-- **Cui–Gu–Ma congruence (first family)**: `podCount (625 * k + 172) ≡ 0 [MOD 5]` for all
`k : ℕ`. -/
theorem podCount_six_twenty_five_mul_add_one_seven_two_mod_five (k : ℕ) :
    Nat.Partition.podCount (625 * k + 172) ≡ 0 [MOD 5] := by
  have hc := congrArg (coeff k) dissect_five_psi_dissections.1
  rw [coeff_dissect, coeff_dissect, coeff_dissect, coeff_dissect, map_zero,
    show 5 * (5 * (5 * (5 * k + 1) + 1) + 4) + 2 = 625 * k + 172 by ring] at hc
  exact podCount_mod_five_of_dissect_zero hc

/-- **Cui–Gu–Ma congruence (second family)**: `podCount (625 * k + 297) ≡ 0 [MOD 5]` for all
`k : ℕ`. -/
theorem podCount_six_twenty_five_mul_add_two_nine_seven_mod_five (k : ℕ) :
    Nat.Partition.podCount (625 * k + 297) ≡ 0 [MOD 5] := by
  have hc := congrArg (coeff k) dissect_five_psi_dissections.2
  rw [coeff_dissect, coeff_dissect, coeff_dissect, coeff_dissect, map_zero,
    show 5 * (5 * (5 * (5 * k + 2) + 1) + 4) + 2 = 625 * k + 297 by ring] at hc
  exact podCount_mod_five_of_dissect_zero hc

end ModFiveCongruences

end Papers.arxiv_2411_11404
