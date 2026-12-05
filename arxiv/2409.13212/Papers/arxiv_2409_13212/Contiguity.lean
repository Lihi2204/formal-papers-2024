module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2409_13212.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13212.CartierManin
import Papers.arxiv_2409_13212.LauricellaSeries

/-!
# Contiguity Relations for Genus-Two Cartier–Manin Polynomials

This module establishes the characteristic-$p$ contiguity relations for the genus-two
Cartier–Manin polynomials $c_{ip - 1}$ and $c_{ip - 2}$ ($i = 1, 2$) over $\mathbb{F}_p$ and
over any field $K$ of odd prime characteristic $p$, their evaluation consequences on the
superspeciality zero locus $V(c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$, the two additional
contiguity relations predicted from Matsumoto's contiguity relations for Lauricella
hypergeometric series, and the unproved determinant-like expectation at superspecial points.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `thm:ContiguityRelation` (`Proof_ver.tex:1260-1782`): `contiguityRelation_one`,
  `contiguityRelation_one_field`, `contiguityRelation_two`, `contiguityRelation_two_field`,
  `contiguityRelation_one_eval`, `contiguityRelation_two_eval`.
- `rem:OriginalContiguityRelations` (`Proof_ver.tex:1787-1810`):
  `originalContiguityRelation_one`, `originalContiguityRelation_two`.
- `expect:DeterminantLike` (`Proof_ver.tex:1812-1818`): `determinantLikeExpectation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open MvPolynomial Finsupp

section Helpers

private theorem coeff_X_mul_eq {R : Type*} [CommRing R] (k : Fin 3)
    (f : MvPolynomial (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    (X k * f).coeff n = if n k = 0 then 0 else f.coeff (n - single k 1) := by
  rw [MvPolynomial.coeff_X_mul']; by_cases h : n k = 0 <;> simp [h, Finsupp.mem_support_iff]

private theorem coeff_X_mul_pderiv {R : Type*} [CommRing R] (k : Fin 3)
    (f : MvPolynomial (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    (X k * pderiv k f).coeff n = (n k : R) * f.coeff n := by
  rw [coeff_X_mul_eq]; split_ifs with h
  · simp [h]
  · have hle : single k 1 ≤ n := fun r ↦ by
      by_cases hr : r = k
      · subst hr; simpa using Nat.one_le_iff_ne_zero.mpr h
      · simp [single_eq_of_ne hr]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle, tsub_apply, single_eq_same, ← Nat.cast_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h), mul_comm]

private theorem coeff_X_sq_mul_pderiv {R : Type*} [CommRing R] (k : Fin 3)
    (f : MvPolynomial (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    (X k ^ 2 * pderiv k f).coeff n =
      if n k = 0 then 0 else ((n k : R) - 1) * f.coeff (n - single k 1) := by
  rw [sq, mul_assoc, coeff_X_mul_eq]; split_ifs with h
  · rfl
  · rw [coeff_X_mul_pderiv, tsub_apply, single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one]

private theorem sum_mul_pderiv_C_mul {R : Type*} [CommRing R]
    (g : Fin 3 → MvPolynomial (Fin 3) R) (a : R) (f : MvPolynomial (Fin 3) R) :
    (∑ k : Fin 3, g k * pderiv k (C a * f)) = C a * ∑ k : Fin 3, g k * pderiv k f := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pderiv_C_mul]; ring

private theorem odd_prime_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) + 1 = p ∧ 3 ≤ p := by
  have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have := (Fact.out : p.Prime).two_le; exact ⟨by omega, by omega⟩

private theorem two_ne_zero_charP {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) : (2 : K) ≠ 0 := fun h ↦ by
  have hle := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h))
  have := (Fact.out : p.Prime).two_le; omega

private theorem two_mul_half_add_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * (((p - 1) / 2 : ℕ) : ZMod p) + 1 = 0 := by
  obtain ⟨h2e, _⟩ := odd_prime_props hp2
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod p) h2e

private theorem half_add_inv_two_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (((p - 1) / 2 : ℕ) : ZMod p) + (2 : ZMod p)⁻¹ = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
  apply mul_left_cancel₀ h2; rw [mul_zero, mul_add, mul_inv_cancel₀ h2]
  exact two_mul_half_add_one_zmod hp2

private theorem one_add_two_mul_half_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (1 : ZMod p) + ((2 * ((p - 1) / 2) : ℕ) : ZMod p) = 0 := by
  have h := two_mul_half_add_one_zmod hp2; push_cast; linear_combination h

private theorem truncParamD_val (p : ℕ) (i j : Fin 2) :
    truncParamD p i j = (p - 1) / 2 * 5 + (j.val + 1) - (i.val + 1) * p := rfl

private theorem multiDeg_eq_three (n : Fin 3 →₀ ℕ) : multiDeg n = n 0 + n 1 + n 2 := by
  rw [multiDeg_eq_sum, Fin.sum_univ_three]

private theorem le_multiDeg (n : Fin 3 →₀ ℕ) (k : Fin 3) : n k ≤ multiDeg n := by
  rw [multiDeg_eq_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)

private theorem mem_truncSupport_00_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : Fin 3 →₀ ℕ} :
    n ∈ truncSupport p 0 0 ↔
      (∀ k : Fin 3, n k ≤ (p - 1) / 2) ∧ 2 * ((p - 1) / 2) ≤ multiDeg n := by
  obtain ⟨h2e, hge3⟩ := odd_prime_props hp2; rw [mem_truncSupport_iff, truncParamD_val]
  have hmd := multiDeg_eq_three n
  refine ⟨fun ⟨hbd, hlo, _⟩ ↦ ⟨hbd, by omega⟩, fun ⟨hbd, hlo⟩ ↦ ?_⟩
  have := hbd 0; have := hbd 1; have := hbd 2; exact ⟨hbd, by omega, by omega⟩

private theorem mem_truncSupport_01_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : Fin 3 →₀ ℕ} :
    n ∈ truncSupport p 0 1 ↔
      (∀ k : Fin 3, n k ≤ (p - 1) / 2) ∧ 2 * ((p - 1) / 2) + 1 ≤ multiDeg n := by
  obtain ⟨h2e, hge3⟩ := odd_prime_props hp2; rw [mem_truncSupport_iff, truncParamD_val]
  have hmd := multiDeg_eq_three n
  refine ⟨fun ⟨hbd, hlo, _⟩ ↦ ⟨hbd, by omega⟩, fun ⟨hbd, hlo⟩ ↦ ?_⟩
  have := hbd 0; have := hbd 1; have := hbd 2; exact ⟨hbd, by omega, by omega⟩

private theorem mem_truncSupport_10_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : Fin 3 →₀ ℕ} :
    n ∈ truncSupport p 1 0 ↔ multiDeg n + 1 ≤ (p - 1) / 2 := by
  obtain ⟨h2e, hge3⟩ := odd_prime_props hp2; rw [mem_truncSupport_iff, truncParamD_val]
  exact ⟨fun ⟨_, _, hhi⟩ ↦ by omega,
    fun hhi ↦ ⟨fun k ↦ le_trans (le_multiDeg n k) (by omega), by omega, by omega⟩⟩

private theorem mem_truncSupport_11_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : Fin 3 →₀ ℕ} :
    n ∈ truncSupport p 1 1 ↔ multiDeg n ≤ (p - 1) / 2 := by
  obtain ⟨h2e, hge3⟩ := odd_prime_props hp2; rw [mem_truncSupport_iff, truncParamD_val]
  exact ⟨fun ⟨_, _, hhi⟩ ↦ by omega,
    fun hhi ↦ ⟨fun k ↦ le_trans (le_multiDeg n k) hhi, by omega, by omega⟩⟩

private theorem coeff_truncLauricella_j0_mul_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin 2) (n : Fin 3 →₀ ℕ) :
    (1 + (multiDeg n : ZMod p)) * (truncLauricella p i 0).coeff n =
      (1 + 2 * (multiDeg n : ZMod p)) * (truncLauricella p i 1).coeff n := by
  simp only [coeff_truncLauricella]
  by_cases hn0 : n ∈ truncSupport p i 0 <;> by_cases hn1 : n ∈ truncSupport p i 1
  · simp only [hn0, hn1, ↓reduceIte]
    have hq : (((1 + multiDeg n : ℕ) : ℚ) * truncCoeffQ i 0 n) =
        (((1 + 2 * multiDeg n : ℕ) : ℚ) * truncCoeffQ i 1 n) := by
      push_cast; exact truncCoeffQ_j0_mul i n
    have hz := congrArg (ratToZMod p) hq
    have hnat (m : ℕ) : ¬ p ∣ (m : ℚ).den := by simpa using (Fact.out : p.Prime).not_dvd_one
    rw [ratToZMod_mul (hnat _) (not_dvd_den_truncCoeffQ hp2 hn0),
      ratToZMod_mul (hnat _) (not_dvd_den_truncCoeffQ hp2 hn1),
      ratToZMod_natCast, ratToZMod_natCast] at hz
    simpa [Nat.cast_add, Nat.cast_mul] using hz
  · simp only [hn0, hn1, ↓reduceIte, mul_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hn0 hn1 ⊢
    · rw [mem_truncSupport_00_iff hp2] at hn0; rw [mem_truncSupport_01_iff hp2] at hn1
      have hlt : ¬ (2 * ((p - 1) / 2) + 1 ≤ multiDeg n) := fun h ↦ hn1 ⟨hn0.1, h⟩
      rw [show multiDeg n = 2 * ((p - 1) / 2) by omega, one_add_two_mul_half_zmod hp2, zero_mul]
    · rw [mem_truncSupport_10_iff hp2] at hn0; rw [mem_truncSupport_11_iff hp2] at hn1; omega
  · simp only [hn0, hn1, ↓reduceIte, mul_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hn0 hn1 ⊢
    · rw [mem_truncSupport_01_iff hp2] at hn1; rw [mem_truncSupport_00_iff hp2] at hn0
      exact absurd ⟨hn1.1, by omega⟩ hn0
    · rw [mem_truncSupport_11_iff hp2] at hn1; rw [mem_truncSupport_10_iff hp2] at hn0
      rw [show multiDeg n = (p - 1) / 2 by omega,
        show (1 : ZMod p) + 2 * (((p - 1) / 2 : ℕ) : ZMod p) = 0 by
          linear_combination two_mul_half_add_one_zmod hp2, zero_mul]
  · simp [hn0, hn1]

private theorem coeff_truncLauricella_j1_add_single_mul_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin 2) (k : Fin 3) (m : Fin 3 →₀ ℕ) :
    2 * ((m k : ZMod p) + 1) * (truncLauricella p i 1).coeff (m + single k 1) =
      ((2 : ZMod p)⁻¹ + (m k : ZMod p)) * (truncLauricella p i 0).coeff m := by
  simp only [coeff_truncLauricella]
  by_cases hm0 : m ∈ truncSupport p i 0 <;> by_cases hm1 : m + single k 1 ∈ truncSupport p i 1
  · simp only [hm0, hm1, ↓reduceIte]
    have hq : (((4 * (1 + m k) : ℕ) : ℚ) * truncCoeffQ i 1 (m + single k 1)) =
        (((1 + 2 * m k : ℕ) : ℚ) * truncCoeffQ i 0 m) := by
      push_cast; linear_combination 2 * truncCoeffQ_j1_add_single_mul i k m
    have hz := congrArg (ratToZMod p) hq
    have hnat (r : ℕ) : ¬ p ∣ (r : ℚ).den := by simpa using (Fact.out : p.Prime).not_dvd_one
    rw [ratToZMod_mul (hnat _) (not_dvd_den_truncCoeffQ hp2 hm1),
      ratToZMod_mul (hnat _) (not_dvd_den_truncCoeffQ hp2 hm0),
      ratToZMod_natCast, ratToZMod_natCast] at hz
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
    push_cast at hz; apply mul_left_cancel₀ h2; field_simp [h2]; linear_combination hz
  · simp only [hm0, hm1, ↓reduceIte, mul_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hm0 hm1 ⊢
    · rw [mem_truncSupport_00_iff hp2] at hm0
      rw [mem_truncSupport_01_iff hp2, multiDeg_add, multiDeg_single] at hm1
      have hmk : m k = (p - 1) / 2 := by
        have hle_k := hm0.1 k; by_contra hne
        refine hm1 ⟨fun r ↦ ?_, by omega⟩
        by_cases hr : r = k
        · subst hr; simp only [Finsupp.add_apply, single_eq_same]; omega
        · simpa [Finsupp.add_apply, single_eq_of_ne hr] using hm0.1 r
      rw [hmk, add_comm, half_add_inv_two_zmod hp2, zero_mul]
    · rw [mem_truncSupport_10_iff hp2] at hm0
      rw [mem_truncSupport_11_iff hp2, multiDeg_add, multiDeg_single] at hm1; omega
  · simp only [hm0, hm1, ↓reduceIte, mul_zero]; exfalso
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hm0 hm1
    · rw [mem_truncSupport_01_iff hp2, multiDeg_add, multiDeg_single] at hm1
      rw [mem_truncSupport_00_iff hp2] at hm0
      refine hm0 ⟨fun r ↦ ?_, by omega⟩
      have := hm1.1 r; simp only [Finsupp.add_apply] at this; omega
    · rw [mem_truncSupport_11_iff hp2, multiDeg_add, multiDeg_single] at hm1
      rw [mem_truncSupport_10_iff hp2] at hm0; omega
  · simp [hm0, hm1]

private theorem coeff_truncLauricella_j1_sub_single_mul_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin 2) (k : Fin 3) (n : Fin 3 →₀ ℕ) :
    (if n k = 0 then 0
      else ((n k : ZMod p) - (2 : ZMod p)⁻¹) *
        (truncLauricella p i 0).coeff (n - single k 1)) =
      2 * (n k : ZMod p) * (truncLauricella p i 1).coeff n := by
  split_ifs with hk
  · simp [hk]
  · have hle : single k 1 ≤ n := fun r ↦ by
      by_cases hr : r = k
      · subst hr; simpa using Nat.one_le_iff_ne_zero.mpr hk
      · simp [single_eq_of_ne hr]
    have h := coeff_truncLauricella_j1_add_single_mul_eq hp2 i k (n - single k 1)
    rw [tsub_add_cancel_of_le hle, tsub_apply, single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one] at h
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
    have hinv : (2 : ZMod p)⁻¹ + ((n k : ZMod p) - 1) = (n k : ZMod p) - (2 : ZMod p)⁻¹ := by
      field_simp [h2]; ring
    rw [hinv, sub_add_cancel] at h; exact h.symm

private theorem cartierManinCoeff_j0_j1_smul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 2) :
    let s : ZMod p :=
      (-1 : ZMod p) ^ ((p - 1) / 2) * ((1 : ZMod p) / ((i.val + 1 : ℕ) : ZMod p))
    cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 1) = C s * truncLauricella p i 0 ∧
      cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 2) =
        C (2 * s) * truncLauricella p i 1 := by
  dsimp only
  have h0 := cartierManinCoeff_eq_smul_truncLauricella hp2 i 0
  have h1 := cartierManinCoeff_eq_smul_truncLauricella hp2 i 1
  simp only [Fin.val_zero, zero_add, Nat.cast_one] at h0
  simp only [Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat] at h1
  exact ⟨h0, by rw [h1]; congr 2; ring⟩

end Helpers

section ContiguityRelations

private theorem truncLauricella_contiguity_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3, (X k ^ 2 - X k) * pderiv k (truncLauricella p i 0)) +
      C ((2 : ZMod p)⁻¹) * (X 0 + X 1 + X 2 - 2) * truncLauricella p i 0 +
      truncLauricella p i 1 = 0 := by
  set F₁ := truncLauricella p i 0; set F₂ := truncLauricella p i 1
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
  ext n
  have hsplit : C ((2 : ZMod p)⁻¹) * (X 0 + X 1 + X 2 - 2) * F₁ =
      (∑ k : Fin 3, C ((2 : ZMod p)⁻¹) * (X k * F₁)) - F₁ := by
    rw [Fin.sum_univ_three]
    have h2inv : C ((2 : ZMod p)⁻¹) * (2 : MvPolynomial (Fin 3) (ZMod p)) = 1 := by
      rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    linear_combination -F₁ * h2inv
  rw [hsplit]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply, coeff_sum]
  have hsum1 :
      (∑ k : Fin 3, ((X k ^ 2 - X k) * pderiv k F₁).coeff n) =
        (∑ k : Fin 3, if n k = 0 then 0 else ((n k : ZMod p) - 1) * F₁.coeff (n - single k 1)) -
          (multiDeg n : ZMod p) * F₁.coeff n := by
    have ht (k : Fin 3) : ((X k ^ 2 - X k) * pderiv k F₁).coeff n =
        (if n k = 0 then 0 else ((n k : ZMod p) - 1) * F₁.coeff (n - single k 1)) -
          (n k : ZMod p) * F₁.coeff n := by
      rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        coeff_X_sq_mul_pderiv, coeff_X_mul_pderiv]
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ← multiDeg_eq_sum]
  have hsum2 : (∑ k : Fin 3, (C ((2 : ZMod p)⁻¹) * (X k * F₁)).coeff n) =
      ∑ k : Fin 3, if n k = 0 then 0 else (2 : ZMod p)⁻¹ * F₁.coeff (n - single k 1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [coeff_C_mul, coeff_X_mul_eq]; split_ifs <;> simp
  have hcomb :
      (∑ k : Fin 3, if n k = 0 then 0 else ((n k : ZMod p) - 1) * F₁.coeff (n - single k 1)) +
        (∑ k : Fin 3, if n k = 0 then 0 else (2 : ZMod p)⁻¹ * F₁.coeff (n - single k 1)) =
        2 * (multiDeg n : ZMod p) * F₂.coeff n := by
    rw [← Finset.sum_add_distrib]
    have ht (k : Fin 3) :
        (if n k = 0 then 0 else ((n k : ZMod p) - 1) * F₁.coeff (n - single k 1)) +
          (if n k = 0 then 0 else (2 : ZMod p)⁻¹ * F₁.coeff (n - single k 1)) =
          2 * (n k : ZMod p) * F₂.coeff n := by
      rw [← coeff_truncLauricella_j1_sub_single_mul_eq hp2 i k n]; split_ifs
      · simp
      · rw [← add_mul, show ((n k : ZMod p) - 1) + (2 : ZMod p)⁻¹ =
          (n k : ZMod p) - (2 : ZMod p)⁻¹ by field_simp [h2]; ring]
    simp_rw [ht, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, ← multiDeg_eq_sum]
  rw [hsum1, hsum2]; linear_combination hcomb - coeff_truncLauricella_j0_mul_eq hp2 i n

/-- First contiguity relation for the genus-two Cartier–Manin polynomials $c_{ip - 1}$ and
$c_{ip - 2}$ over $\mathbb{F}_p$ ($p > 2$):
$\sum_{k=1}^3 (z_k^2 - z_k) \partial_k c_{ip-1} = -\frac{1}{2}(z_1 + z_2 + z_3 - 2) c_{ip-1}
  - \frac{1}{2} c_{ip-2}$. -/
theorem contiguityRelation_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3,
        (MvPolynomial.X k ^ 2 - MvPolynomial.X k) *
          MvPolynomial.pderiv k (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 1))) =
      -MvPolynomial.C ((2 : ZMod p)⁻¹) *
          (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 2) *
          cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 1) -
        MvPolynomial.C ((2 : ZMod p)⁻¹) *
          cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 2) := by
  obtain ⟨hc1, hc2⟩ := cartierManinCoeff_j0_j1_smul hp2 i
  set s : ZMod p :=
    (-1 : ZMod p) ^ ((p - 1) / 2) * ((1 : ZMod p) / ((i.val + 1 : ℕ) : ZMod p))
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
  have h2s : (C ((2 : ZMod p)⁻¹) * C (2 * s) : MvPolynomial (Fin 3) (ZMod p)) = C s := by
    rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [hc1, hc2, sum_mul_pderiv_C_mul (fun k ↦ X k ^ 2 - X k),
    ← mul_assoc (C ((2 : ZMod p)⁻¹)), h2s]
  linear_combination C s * truncLauricella_contiguity_one hp2 i

/-- First contiguity relation for the genus-two Cartier–Manin polynomials $c_{ip - 1}$ and
$c_{ip - 2}$ over any field $K$ of odd prime characteristic $p$. -/
theorem contiguityRelation_one_field (K : Type*) [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3,
        (MvPolynomial.X k ^ 2 - MvPolynomial.X k) *
          MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1))) =
      -MvPolynomial.C ((2 : K)⁻¹) *
          (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 2) *
          cartierManinCoeff K p 2 ((i.val + 1) * p - 1) -
        MvPolynomial.C ((2 : K)⁻¹) *
          cartierManinCoeff K p 2 ((i.val + 1) * p - 2) := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have h := congrArg (MvPolynomial.map φ) (contiguityRelation_one hp2 i)
  simp only [map_sum, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, MvPolynomial.map_X,
    MvPolynomial.map_C, ← MvPolynomial.pderiv_map, map_inv₀] at h
  rw [map_cartierManinCoeff φ p 2, map_cartierManinCoeff φ p 2] at h; exact h

private theorem truncLauricella_contiguity_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3, (1 - X k) * pderiv k (truncLauricella p i 1)) -
      C ((2 : ZMod p)⁻¹) * truncLauricella p i 1 -
      C ((4 : ZMod p)⁻¹) * truncLauricella p i 0 = 0 := by
  set F₁ := truncLauricella p i 0; set F₂ := truncLauricella p i 1
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
  ext n
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
    Finsupp.zero_apply, coeff_sum, coeff_C_mul]
  have ht (k : Fin 3) : ((1 - X k) * pderiv k F₂).coeff n =
      ((n k : ZMod p) + 1) * F₂.coeff (n + single k 1) - (n k : ZMod p) * F₂.coeff n := by
    rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_pderiv,
      coeff_X_mul_pderiv, mul_comm]
  simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ← multiDeg_eq_sum]
  apply mul_left_cancel₀ h2; rw [mul_zero]
  have h4 : (2 : ZMod p) * (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hsum : (∑ k : Fin 3, 2 * (((n k : ZMod p) + 1) * F₂.coeff (n + single k 1))) =
      ((2 : ZMod p)⁻¹ + (1 + (multiDeg n : ZMod p))) * F₁.coeff n := by
    have hk (k : Fin 3) : 2 * (((n k : ZMod p) + 1) * F₂.coeff (n + single k 1)) =
        ((2 : ZMod p)⁻¹ + (n k : ZMod p)) * F₁.coeff n := by
      rw [← mul_assoc]; exact coeff_truncLauricella_j1_add_single_mul_eq hp2 i k n
    simp_rw [hk, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_sum, ← multiDeg_eq_sum]
    rw [show (3 : ℕ) • (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ + 1 by
      rw [nsmul_eq_mul]; field_simp [h2]; norm_num, add_assoc]
  rw [mul_sub, mul_sub, mul_sub, Finset.mul_sum, hsum]
  linear_combination coeff_truncLauricella_j0_mul_eq hp2 i n - F₂.coeff n * h2i - F₁.coeff n * h4

/-- Second contiguity relation for the genus-two Cartier–Manin polynomials $c_{ip - 1}$ and
$c_{ip - 2}$ over $\mathbb{F}_p$ ($p > 2$):
$\sum_{k=1}^3 (1 - z_k) \partial_k c_{ip-2} = \frac{1}{2}(c_{ip-1} + c_{ip-2})$. -/
theorem contiguityRelation_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3,
        (1 - MvPolynomial.X k) *
          MvPolynomial.pderiv k (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 2))) =
      MvPolynomial.C ((2 : ZMod p)⁻¹) *
        (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 1) +
          cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 2)) := by
  obtain ⟨hc1, hc2⟩ := cartierManinCoeff_j0_j1_smul hp2 i
  set s : ZMod p :=
    (-1 : ZMod p) ^ ((p - 1) / 2) * ((1 : ZMod p) / ((i.val + 1 : ℕ) : ZMod p))
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
  have h2s4 : (C (2 * s) * C ((4 : ZMod p)⁻¹) : MvPolynomial (Fin 3) (ZMod p)) =
      C ((2 : ZMod p)⁻¹) * C s := by
    rw [← map_mul, ← map_mul]; congr 1
    rw [show (4 : ZMod p) = 2 * 2 by norm_num, mul_inv]; field_simp [h2]
  rw [hc1, hc2, sum_mul_pderiv_C_mul (fun k ↦ 1 - X k)]
  linear_combination C (2 * s) * truncLauricella_contiguity_two hp2 i +
    truncLauricella p i 0 * h2s4

/-- Second contiguity relation for the genus-two Cartier–Manin polynomials $c_{ip - 1}$ and
$c_{ip - 2}$ over any field $K$ of odd prime characteristic $p$. -/
theorem contiguityRelation_two_field (K : Type*) [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3,
        (1 - MvPolynomial.X k) *
          MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 2))) =
      MvPolynomial.C ((2 : K)⁻¹) *
        (cartierManinCoeff K p 2 ((i.val + 1) * p - 1) +
          cartierManinCoeff K p 2 ((i.val + 1) * p - 2)) := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have h := congrArg (MvPolynomial.map φ) (contiguityRelation_two hp2 i)
  simp only [map_sum, map_sub, map_add, map_mul, map_one, map_ofNat, MvPolynomial.map_X,
    MvPolynomial.map_C, ← MvPolynomial.pderiv_map, map_inv₀] at h
  rw [map_cartierManinCoeff φ p 2, map_cartierManinCoeff φ p 2] at h; exact h

private theorem eval_cartierManinCoeff_eq_zero_of_mem_zeroLocus {K : Type*} [Field K]
    {p : ℕ} {lam : Fin 3 → K}
    (hlam : lam ∈ zeroLocus K (cartierManinIdeal K p)) (i j : Fin 2) :
    eval lam (cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1))) = 0 := by
  have hmem :
      cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1)) ∈ cartierManinIdeal K p := by
    rw [cartierManinIdeal_eq_span_four]
    fin_cases i <;> fin_cases j <;> exact Ideal.subset_span (by simp)
  simpa [aeval_def, eval₂_id] using (mem_zeroLocus_iff.mp hlam) _ hmem

/-- Evaluation of the first contiguity relation at a point of the superspeciality zero locus:
$\sum_{k=1}^3 (\lambda_k - \lambda_k^2) \frac{\partial c_{ip-1}}{\partial z_k}(\lambda) = 0$. -/
theorem contiguityRelation_one_eval {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : Fin 2) {lam : Fin 3 → K}
    (hlam : lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal K p)) :
    (∑ k : Fin 3,
        (lam k - lam k ^ 2) *
          MvPolynomial.eval lam
            (MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1)))) = 0 := by
  have h := congrArg (eval lam) (contiguityRelation_one_field K hp2 i)
  have hc1 := eval_cartierManinCoeff_eq_zero_of_mem_zeroLocus hlam i 0
  have hc2 := eval_cartierManinCoeff_eq_zero_of_mem_zeroLocus hlam i 1
  simp only [Fin.val_zero, zero_add] at hc1; simp only [Fin.val_one, Nat.reduceAdd] at hc2
  simp only [map_sum, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
    eval_X, eval_C, hc1, hc2, mul_zero, sub_self] at h
  rw [show (∑ k : Fin 3, (lam k - lam k ^ 2) *
        eval lam (pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1)))) =
      -(∑ k : Fin 3, (lam k ^ 2 - lam k) *
        eval lam (pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1)))) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring, h, neg_zero]

/-- Evaluation of the second contiguity relation at a point of the superspeciality zero locus:
$\sum_{k=1}^3 (1 - \lambda_k) \frac{\partial c_{ip-2}}{\partial z_k}(\lambda) = 0$. -/
theorem contiguityRelation_two_eval {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : Fin 2) {lam : Fin 3 → K}
    (hlam : lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal K p)) :
    (∑ k : Fin 3,
        (1 - lam k) *
          MvPolynomial.eval lam
            (MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 2)))) = 0 := by
  have h := congrArg (eval lam) (contiguityRelation_two_field K hp2 i)
  have hc1 := eval_cartierManinCoeff_eq_zero_of_mem_zeroLocus hlam i 0
  have hc2 := eval_cartierManinCoeff_eq_zero_of_mem_zeroLocus hlam i 1
  simp only [Fin.val_zero, zero_add] at hc1; simp only [Fin.val_one, Nat.reduceAdd] at hc2
  simpa only [map_sum, map_sub, map_add, map_mul, map_one,
    eval_X, eval_C, hc1, hc2, add_zero, mul_zero] using h

end ContiguityRelations

section OriginalContiguityAndExpectation

/-- First contiguity relation predicted from Matsumoto's Lauricella contiguity relations:
$-\bigl(\sum_{k=1}^3 (1 - z_k)\partial_k - 1\bigr) c_{ip-2} =
  \bigl(\sum_{k=1}^3 z_k(1 - z_k)\partial_k - \sum_{k=1}^3 \frac{1}{2} z_k + \frac{1}{2}\bigr)
  c_{ip-1}$. -/
theorem originalContiguityRelation_one (K : Type*) [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : Fin 2) :
    -((∑ k : Fin 3,
          (1 - MvPolynomial.X k) *
            MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 2))) -
        cartierManinCoeff K p 2 ((i.val + 1) * p - 2)) =
      (∑ k : Fin 3,
          MvPolynomial.X k * (1 - MvPolynomial.X k) *
            MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1))) -
        (∑ k : Fin 3, MvPolynomial.C ((2 : K)⁻¹) * MvPolynomial.X k) *
          cartierManinCoeff K p 2 ((i.val + 1) * p - 1) +
        MvPolynomial.C ((2 : K)⁻¹) * cartierManinCoeff K p 2 ((i.val + 1) * p - 1) := by
  have h1 := contiguityRelation_one_field K hp2 i
  have h2 := contiguityRelation_two_field K hp2 i
  have hhalf : (2 : MvPolynomial (Fin 3) K) * C ((2 : K)⁻¹) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero_charP hp2), map_one]
  have hsum_neg :
      (∑ k : Fin 3, X k * (1 - X k) * pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1))) =
        -(∑ k : Fin 3,
          (X k ^ 2 - X k) * pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h2, hsum_neg, h1, Fin.sum_univ_three]
  linear_combination -(cartierManinCoeff K p 2 ((i.val + 1) * p - 2)) * hhalf

private theorem originalContiguityRelation_two_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin 2) :
    (∑ k : Fin 3, X k * pderiv k (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 2))) +
      C ((2 : ZMod p)⁻¹) * cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 2) =
      (∑ k : Fin 3, X k * pderiv k (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 1))) +
        cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - 1) := by
  obtain ⟨hc1, hc2⟩ := cartierManinCoeff_j0_j1_smul hp2 i
  set s : ZMod p :=
    (-1 : ZMod p) ^ ((p - 1) / 2) * ((1 : ZMod p) / ((i.val + 1 : ℕ) : ZMod p))
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_charP hp2
  have hF : 2 * (∑ k : Fin 3, X k * pderiv k (truncLauricella p i 1)) + truncLauricella p i 1 =
      (∑ k : Fin 3, X k * pderiv k (truncLauricella p i 0)) + truncLauricella p i 0 := by
    ext n
    rw [show (2 : MvPolynomial (Fin 3) (ZMod p)) = C 2 from (map_ofNat C 2).symm]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_sum]
    simp_rw [coeff_X_mul_pderiv, ← Finset.sum_mul, ← Nat.cast_sum, ← multiDeg_eq_sum]
    linear_combination -(coeff_truncLauricella_j0_mul_eq hp2 i n)
  have h2s : (C ((2 : ZMod p)⁻¹) * C (2 * s) : MvPolynomial (Fin 3) (ZMod p)) = C s := by
    rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  have hC2s : (C (2 * s) : MvPolynomial (Fin 3) (ZMod p)) = 2 * C s := by rw [map_mul, map_ofNat]
  rw [hc1, hc2, sum_mul_pderiv_C_mul X (2 * s), sum_mul_pderiv_C_mul X s,
    ← mul_assoc (C ((2 : ZMod p)⁻¹)), h2s, hC2s]
  linear_combination C s * hF

/-- Second contiguity relation predicted from Matsumoto's Lauricella contiguity relations:
$\bigl(\sum_{k=1}^3 z_k \partial_k + \frac{1}{2}\bigr) c_{ip-2} =
  \bigl(\sum_{k=1}^3 z_k \partial_k + 1\bigr) c_{ip-1}$. -/
theorem originalContiguityRelation_two (K : Type*) [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : Fin 2) :
    (∑ k : Fin 3,
        MvPolynomial.X k *
          MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 2))) +
      MvPolynomial.C ((2 : K)⁻¹) * cartierManinCoeff K p 2 ((i.val + 1) * p - 2) =
      (∑ k : Fin 3,
        MvPolynomial.X k *
          MvPolynomial.pderiv k (cartierManinCoeff K p 2 ((i.val + 1) * p - 1))) +
        cartierManinCoeff K p 2 ((i.val + 1) * p - 1) := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have h := congrArg (MvPolynomial.map φ) (originalContiguityRelation_two_zmod hp2 i)
  simp only [map_sum, map_add, map_mul, map_ofNat, MvPolynomial.map_X, MvPolynomial.map_C,
    ← MvPolynomial.pderiv_map, map_inv₀] at h
  rw [map_cartierManinCoeff φ p 2, map_cartierManinCoeff φ p 2] at h; exact h

/-- Unproved determinant-like expectation for the partial derivatives of the genus-two
Cartier–Manin entries at every point $\lambda \in V(c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$:
$\frac{\partial c_{p-1}}{\partial z_r}(\lambda)\frac{\partial c_{2p-2}}{\partial z_r}(\lambda)
  - \frac{\partial c_{2p-1}}{\partial z_r}(\lambda)\frac{\partial c_{p-2}}{\partial z_r}(\lambda)
  = 0$. -/
def determinantLikeExpectation (K : Type*) [Field K] (p : ℕ) : Prop :=
  ∀ lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal K p), ∀ r : Fin 3,
    MvPolynomial.eval lam (MvPolynomial.pderiv r (cartierManinCoeff K p 2 (p - 1))) *
        MvPolynomial.eval lam (MvPolynomial.pderiv r (cartierManinCoeff K p 2 (2 * p - 2))) -
      MvPolynomial.eval lam (MvPolynomial.pderiv r (cartierManinCoeff K p 2 (2 * p - 1))) *
        MvPolynomial.eval lam (MvPolynomial.pderiv r (cartierManinCoeff K p 2 (p - 2))) = 0

end OriginalContiguityAndExpectation

end Papers.arxiv_2409_13212
