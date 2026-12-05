module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_06121.DualSeriesHelpers

import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Weighted Sum-of-Tails Identity `B(q)` and Odd-Base $q$-Difference Machinery

Formal power series helpers over topological T2 commutative rings and the Section 3.4 weighted
sum-of-tails evaluation `B(q)` in Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma (*"On new
minimal excludants of overpartitions related to some $q$-series of Ramanujan"*,
`arXiv:2409.06121`).

## Main declarations

- `hasSum_oddSq_qBinom_eq`: odd-base $q$-difference identity
  `\sum_{k=0}^{\infty} \frac{t^k q^{k^2}}{(-q; q^2)_{k+1}} = \sum_{k=0}^{\infty} (t; q^2)_k (-q)^k`.
- `sum_nat_mul_qPochhammer_neg_mul_pow_tri`: `B(q)` in Section 3.4.

## Source correspondence

- Section 3.4 (`B(q)` in `\label{thm:mexsum1}`): `sum_nat_mul_qPochhammer_neg_mul_pow_tri`.
- Section 3.5 (`\label{thm:mexsum2}` odd-base $q$-difference step): `hasSum_oddSq_qBinom_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_06121

open Nat.Partition
open PowerSeries (C X pentagonalSeries invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

section AuxIdentities

lemma invOfUnit_one_ds {A : Type*} [CommRing A] : invOfUnit (1 : A⟦X⟧) 1 = 1 := by
  have hu : IsUnit (1 : A⟦X⟧) := isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit 1 1 rfl, mul_one]

lemma invOfUnit_mul_invOfUnit_ds {A : Type*} [CommRing A] {f g : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    invOfUnit f 1 * invOfUnit g 1 = invOfUnit (f * g) 1 := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hu : IsUnit (f * g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hfg]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hfg]
  calc f * g * (invOfUnit f 1 * invOfUnit g 1)
      = (f * invOfUnit f 1) * (g * invOfUnit g 1) := by ring
    _ = 1 := by rw [PowerSeries.mul_invOfUnit _ 1 hf, PowerSeries.mul_invOfUnit _ 1 hg, mul_one]

lemma dvd_smul_of_dvd_ds {R₀ : Type*} [CommRing R₀] (c : R₀) {f g : R₀⟦X⟧} (h : f ∣ g) :
    f ∣ c • g := by
  obtain ⟨q, rfl⟩ := h; exact ⟨c • q, by rw [mul_smul_comm]⟩

lemma inlSeries_qPochhammer {R₀ : Type*} [CommRing R₀] (a q : R₀⟦X⟧) (n : ℕ) :
    inlSeries (QAnalogue.qPochhammer a q n) =
      QAnalogue.qPochhammer (inlSeries a) (inlSeries q) n := by
  rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

lemma hasSum_mul_left_of_X_pow_dvd_ds {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    (c : A⟦X⟧) {f : ℕ → A⟦X⟧} {g : A⟦X⟧}
    (hf : HasSum f g) (hdf : ∀ d, ∃ B, ∀ k, B ≤ k → (X : A⟦X⟧) ^ (d + 1) ∣ f k) :
    HasSum (fun k ↦ c * f k) (c * g) := by
  choose B hB using hdf
  refine hasSum_of_X_pow_dvd_ds B (fun d k hk ↦ dvd_mul_of_dvd_right (hB d k hk) c) fun d ↦ ?_
  rw [← Finset.mul_sum]
  refine coeff_eq_of_X_pow_dvd_sub_ds ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_dvd_sum_sub_ds hf (hB d)) c

lemma hasSum_add_of_X_pow_dvd_ds {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f₁ f₂ : ℕ → A⟦X⟧} {g₁ g₂ : A⟦X⟧}
    (hf₁ : HasSum f₁ g₁) (hf₂ : HasSum f₂ g₂)
    (hdf₁ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : A⟦X⟧) ^ (d + 1) ∣ f₁ k)
    (hdf₂ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : A⟦X⟧) ^ (d + 1) ∣ f₂ k) :
    HasSum (fun k ↦ f₁ k + f₂ k) (g₁ + g₂) := by
  choose B₁ hB₁ using hdf₁
  choose B₂ hB₂ using hdf₂
  refine hasSum_of_X_pow_dvd_ds (fun d ↦ max (B₁ d) (B₂ d))
    (fun d k hk ↦ dvd_add (hB₁ d k ((le_max_left _ _).trans hk))
      (hB₂ d k ((le_max_right _ _).trans hk))) fun d ↦ ?_
  rw [Finset.sum_add_distrib]
  refine coeff_eq_of_X_pow_dvd_sub_ds ?_
  rw [add_sub_add_comm]
  exact dvd_add (X_pow_dvd_sum_sub_ds hf₁ fun k hk ↦ hB₁ d k ((le_max_left _ _).trans hk))
    (X_pow_dvd_sum_sub_ds hf₂ fun k hk ↦ hB₂ d k ((le_max_right _ _).trans hk))

lemma hasSum_sub_of_X_pow_dvd_ds {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f₁ f₂ : ℕ → A⟦X⟧} {g₁ g₂ : A⟦X⟧}
    (hf₁ : HasSum f₁ g₁) (hf₂ : HasSum f₂ g₂)
    (hdf₁ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : A⟦X⟧) ^ (d + 1) ∣ f₁ k)
    (hdf₂ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : A⟦X⟧) ^ (d + 1) ∣ f₂ k) :
    HasSum (fun k ↦ f₁ k - f₂ k) (g₁ - g₂) := by
  choose B₁ hB₁ using hdf₁
  choose B₂ hB₂ using hdf₂
  refine hasSum_of_X_pow_dvd_ds (fun d ↦ max (B₁ d) (B₂ d))
    (fun d k hk ↦ dvd_sub (hB₁ d k ((le_max_left _ _).trans hk))
      (hB₂ d k ((le_max_right _ _).trans hk))) fun d ↦ ?_
  rw [Finset.sum_sub_distrib]
  refine coeff_eq_of_X_pow_dvd_sub_ds ?_
  rw [sub_sub_sub_comm]
  exact dvd_sub (X_pow_dvd_sum_sub_ds hf₁ fun k hk ↦ hB₁ d k ((le_max_left _ _).trans hk))
    (X_pow_dvd_sum_sub_ds hf₂ fun k hk ↦ hB₂ d k ((le_max_right _ _).trans hk))

lemma hasSum_shift_one_ds {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f : ℕ → A⟦X⟧} {g : A⟦X⟧} (hf : HasSum f g)
    (hdf : ∀ d, ∃ B, ∀ k, B ≤ k → (X : A⟦X⟧) ^ (d + 1) ∣ f k) :
    HasSum (fun n ↦ f (n + 1)) (g - f 0) := by
  choose B hB using hdf
  refine hasSum_of_X_pow_dvd_ds B (fun d k hk ↦ hB d (k + 1) (by omega)) fun d ↦ ?_
  refine coeff_eq_of_X_pow_dvd_sub_ds ?_
  have hsum : f 0 + ∑ k ∈ Finset.range (B d), f (k + 1) = ∑ k ∈ Finset.range (B d + 1), f k := by
    rw [Finset.sum_range_succ']
    ring
  rw [show (∑ k ∈ Finset.range (B d), f (k + 1)) - (g - f 0) =
      (∑ k ∈ Finset.range (B d + 1), f k) - g by rw [← hsum]; ring]
  exact X_pow_dvd_sum_sub_ds hf fun k hk ↦ hB d k (by omega)

private lemma X_pow_dvd_tprod_sub_prod_range_id {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {g : ℕ → A⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    (X : A⟦X⟧) ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (B n)) fun n i hi ↦
      hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk,
    sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : A⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma tprod_one_sub_mul_pow_eq_qPochhammer_mul_ds {A : Type*} [CommRing A]
    [TopologicalSpace A] [T2Space A] {t q : A⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (n : ℕ) :
    (∏' k : ℕ, (1 - t * q ^ k)) =
      QAnalogue.qPochhammer t q n * ∏' k : ℕ, (1 - (t * q ^ n) * q ^ k) := by
  have hXq : (X : A⟦X⟧) ∣ q := PowerSeries.X_dvd_iff.mpr hq
  ext d
  refine coeff_eq_of_X_pow_dvd_sub_ds ?_
  have hd1 := X_pow_dvd_tprod_sub_prod_range_id (g := fun k : ℕ ↦ 1 - t * q ^ k)
    (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hXq i)) t)⟩)
    d (n + d + 1) (fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (pow_dvd_pow_of_dvd hXq i)) t))
  have hd2 := X_pow_dvd_tprod_sub_prod_range_id (g := fun k : ℕ ↦ 1 - (t * q ^ n) * q ^ k)
    (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hXq i)) (t * q ^ n))⟩)
    d (d + 1) (fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (pow_dvd_pow_of_dvd hXq i))
          (t * q ^ n)))
  have hprod : (∏ k ∈ Finset.range (n + d + 1), (1 - t * q ^ k)) =
      QAnalogue.qPochhammer t q n * ∏ k ∈ Finset.range (d + 1), (1 - (t * q ^ n) * q ^ k) := by
    rw [show n + d + 1 = n + (d + 1) by omega, Finset.prod_range_add, QAnalogue.qPochhammer_def]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_add]; ring
  have hcomb : (∏' k : ℕ, (1 - t * q ^ k)) -
        QAnalogue.qPochhammer t q n * ∏' k : ℕ, (1 - (t * q ^ n) * q ^ k) =
      ((∏' k : ℕ, (1 - t * q ^ k)) - ∏ k ∈ Finset.range (n + d + 1), (1 - t * q ^ k)) -
        QAnalogue.qPochhammer t q n *
          ((∏' k : ℕ, (1 - (t * q ^ n) * q ^ k)) -
            ∏ k ∈ Finset.range (d + 1), (1 - (t * q ^ n) * q ^ k)) := by
    rw [hprod]; ring
  rw [hcomb]
  exact dvd_sub hd1 (dvd_mul_of_dvd_right hd2 _)

/-- Odd-base $q$-difference identity over any topological T2 commutative ring `A`:
`\sum_{k=0}^{\infty} \frac{t^k q^{k^2}}{(-q; q^2)_{k+1}} =
\sum_{k=0}^{\infty} (t; q^2)_k (-q)^k`. -/
lemma hasSum_oddSq_qBinom_eq {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A] (t : A⟦X⟧) :
    (∑' k : ℕ, t ^ k * (X : A⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) =
      ∑' k : ℕ, QAnalogue.qPochhammer t (X ^ 2) k * (-X) ^ k := by
  let q : A⟦X⟧ := X
  let termL : A⟦X⟧ → ℕ → A⟦X⟧ := fun u k ↦
    u ^ k * q ^ (k ^ 2) * invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1
  let termR : A⟦X⟧ → ℕ → A⟦X⟧ := fun u k ↦
    QAnalogue.qPochhammer u (q ^ 2) k * (-q) ^ k
  let L : A⟦X⟧ → A⟦X⟧ := fun u ↦ ∑' k : ℕ, termL u k
  let R₀ : A⟦X⟧ → A⟦X⟧ := fun u ↦ ∑' k : ℕ, termR u k
  have hL_sum : ∀ u : A⟦X⟧, HasSum (termL u) (L u) := fun u ↦
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _⟩).hasSum
  have hR_sum : ∀ u : A⟦X⟧, HasSum (termR u) (R₀ u) := fun u ↦
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_right (dvd_trans ⟨(-1 : A⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
        (pow_dvd_pow (-q) (by omega))) _⟩).hasSum
  have hL_eq : ∀ u : A⟦X⟧, L u + q * (1 - u) * L (u * q ^ 2) = 1 := by
    intro u
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_ds ?_
    let b : ℕ → A⟦X⟧ := fun k ↦
      u ^ k * q ^ ((k + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1
    have hd1 := X_pow_dvd_sum_sub_ds (d := d) (B := d + 2) (hL_sum u) fun k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _
    have hd2 := X_pow_dvd_sum_sub_ds (d := d) (B := d + 1) (hL_sum (u * q ^ 2)) fun k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _
    have hdb : q ^ (d + 1) ∣ b (d + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _
    have hstep0 : termL u 0 = 1 - b 0 := by
      dsimp only [termL, b]
      have hcc : PowerSeries.constantCoeff (1 + q) = 1 := by simp [q]
      have hpoch : QAnalogue.qPochhammer (-q) (q ^ 2) 1 = 1 + q := by
        rw [QAnalogue.qPochhammer_one]; ring
      simp only [zero_add, pow_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, one_pow, hpoch]
      have hu1 : IsUnit (1 + q) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
      refine hu1.mul_left_cancel ?_
      calc (1 + q) * invOfUnit (1 + q) 1
          = 1 := PowerSeries.mul_invOfUnit (1 + q) 1 hcc
        _ = (1 + q) - q * ((1 + q) * invOfUnit (1 + q) 1) := by
              rw [PowerSeries.mul_invOfUnit (1 + q) 1 hcc]; ring
        _ = (1 + q) * (1 - q ^ 1 * invOfUnit (1 + q) 1) := by ring
    have hstepk : ∀ k : ℕ, termL u (k + 1) + q * (1 - u) * termL (u * q ^ 2) k =
        b k - b (k + 1) := by
      intro k
      dsimp only [termL, b]
      have hcc : PowerSeries.constantCoeff (1 + q ^ (2 * k + 3)) = 1 := by
        dsimp only [q]
        rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]
      have hpoch : QAnalogue.qPochhammer (-q) (q ^ 2) (k + 2) =
          QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1) * (1 + q ^ (2 * k + 3)) := by
        rw [QAnalogue.qPochhammer_succ_right, ← pow_mul]
        have hexp : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        rw [neg_mul, sub_neg_eq_add, ← pow_succ', hexp]
      have hu1 : IsUnit (1 + q ^ (2 * k + 3)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
      refine hu1.mul_left_cancel ?_
      rw [hpoch, ← invOfUnit_mul_invOfUnit_ds (cc_qPochhammer_ds (by simp [q]) (k + 1)) hcc]
      have hfac1 : (1 + q ^ (2 * k + 3)) *
            (u ^ (k + 1) * q ^ ((k + 1) ^ 2) *
              (invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
                invOfUnit (1 + q ^ (2 * k + 3)) 1)) =
          u ^ (k + 1) * q ^ ((k + 1) ^ 2) *
            invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 := by
        calc (1 + q ^ (2 * k + 3)) *
              (u ^ (k + 1) * q ^ ((k + 1) ^ 2) *
                (invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
                  invOfUnit (1 + q ^ (2 * k + 3)) 1))
            = ((1 + q ^ (2 * k + 3)) * invOfUnit (1 + q ^ (2 * k + 3)) 1) *
                (u ^ (k + 1) * q ^ ((k + 1) ^ 2) *
                  invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1) := by ring
          _ = _ := by rw [PowerSeries.mul_invOfUnit _ 1 hcc, one_mul]
      have hfac2 : (1 + q ^ (2 * k + 3)) *
            (u ^ (k + 1) * q ^ ((k + 2) ^ 2) *
              (invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
                invOfUnit (1 + q ^ (2 * k + 3)) 1)) =
          u ^ (k + 1) * q ^ ((k + 2) ^ 2) *
            invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 := by
        calc (1 + q ^ (2 * k + 3)) *
              (u ^ (k + 1) * q ^ ((k + 2) ^ 2) *
                (invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
                  invOfUnit (1 + q ^ (2 * k + 3)) 1))
            = ((1 + q ^ (2 * k + 3)) * invOfUnit (1 + q ^ (2 * k + 3)) 1) *
                (u ^ (k + 1) * q ^ ((k + 2) ^ 2) *
                  invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1) := by ring
          _ = _ := by rw [PowerSeries.mul_invOfUnit _ 1 hcc, one_mul]
      have hk2 : k + 1 + 1 = k + 2 := by omega
      rw [mul_add, mul_sub, mul_sub, hk2, hfac1, hfac2, mul_pow, ← pow_mul]
      have he1 : 1 + (2 * k + k ^ 2) = (k + 1) ^ 2 := by ring
      have he2 : (2 * k + 3) + (k + 1) ^ 2 = (k + 2) ^ 2 := by ring
      calc u ^ (k + 1) * q ^ ((k + 1) ^ 2) *
              invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 +
            (1 + q ^ (2 * k + 3)) *
              ((q * 1 - q * u) * (u ^ k * q ^ (2 * k) * q ^ (k ^ 2) *
                invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1))
          = u ^ k * invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
              (u * q ^ ((k + 1) ^ 2) +
                (1 - u) * (1 + q ^ (2 * k + 3)) * (q * (q ^ (2 * k) * q ^ (k ^ 2)))) := by
              rw [pow_succ]; ring
        _ = u ^ k * invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
              (u * q ^ ((k + 1) ^ 2) +
                (1 - u) * (1 + q ^ (2 * k + 3)) * (q ^ (1 + (2 * k + k ^ 2)))) := by
              rw [← pow_add, ← pow_succ', show 2 * k + k ^ 2 + 1 = 1 + (2 * k + k ^ 2) by ring]
        _ = u ^ k * invOfUnit (QAnalogue.qPochhammer (-q) (q ^ 2) (k + 1)) 1 *
              ((1 + q ^ (2 * k + 3)) * q ^ ((k + 1) ^ 2) -
                u * (q ^ ((2 * k + 3) + (k + 1) ^ 2))) := by
              rw [he1, pow_add]; ring
        _ = _ := by rw [he2, pow_succ]; ring
    have hfin : (∑ k ∈ Finset.range (d + 2), termL u k) +
          q * (1 - u) * (∑ k ∈ Finset.range (d + 1), termL (u * q ^ 2) k) =
        1 - b (d + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm _ (termL u 0), add_assoc,
        ← Finset.sum_add_distrib]
      have hsum : (∑ k ∈ Finset.range (d + 1),
            (termL u (k + 1) + q * (1 - u) * termL (u * q ^ 2) k)) =
          b 0 - b (d + 1) := by
        rw [Finset.sum_congr rfl fun k _ ↦ hstepk k, Finset.sum_range_sub']
      rw [hsum, hstep0]; ring
    have hcomb : L u + q * (1 - u) * L (u * q ^ 2) - 1 =
        -((∑ k ∈ Finset.range (d + 2), termL u k) - L u) -
          q * (1 - u) * ((∑ k ∈ Finset.range (d + 1), termL (u * q ^ 2) k) - L (u * q ^ 2)) -
          b (d + 1) := by
      calc L u + q * (1 - u) * L (u * q ^ 2) - 1
          = ((∑ k ∈ Finset.range (d + 2), termL u k) +
              q * (1 - u) * ∑ k ∈ Finset.range (d + 1), termL (u * q ^ 2) k) -
              ((∑ k ∈ Finset.range (d + 2), termL u k) - L u) -
              q * (1 - u) * ((∑ k ∈ Finset.range (d + 1), termL (u * q ^ 2) k) - L (u * q ^ 2)) -
              1 := by ring
        _ = _ := by rw [hfin]; ring
    rw [hcomb]
    exact dvd_sub (dvd_sub (dvd_neg.mpr hd1) (dvd_mul_of_dvd_right hd2 _)) hdb
  have hR_eq : ∀ u : A⟦X⟧, R₀ u + q * (1 - u) * R₀ (u * q ^ 2) = 1 := by
    intro u
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_ds ?_
    have hd1 := X_pow_dvd_sum_sub_ds (d := d) (B := d + 2) (hR_sum u) fun k hk ↦
      dvd_mul_of_dvd_right (dvd_trans ⟨(-1 : A⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
        (pow_dvd_pow (-q) (by omega))) _
    have hd2 := X_pow_dvd_sum_sub_ds (d := d) (B := d + 1) (hR_sum (u * q ^ 2)) fun k hk ↦
      dvd_mul_of_dvd_right (dvd_trans ⟨(-1 : A⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
        (pow_dvd_pow (-q) (by omega))) _
    have hfin : (∑ k ∈ Finset.range (d + 2), termR u k) +
          q * (1 - u) * (∑ k ∈ Finset.range (d + 1), termR (u * q ^ 2) k) = 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [termR, QAnalogue.qPochhammer_zero, pow_zero, mul_one]
      rw [add_comm _ (1 : A⟦X⟧), add_assoc, ← Finset.sum_add_distrib]
      have hz : (∑ k ∈ Finset.range (d + 1),
            (termR u (k + 1) + q * (1 - u) * termR (u * q ^ 2) k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          dsimp only [termR]
          rw [QAnalogue.qPochhammer_succ_left, pow_succ]
          ring
      rw [hz, add_zero]
    have hcomb : R₀ u + q * (1 - u) * R₀ (u * q ^ 2) - 1 =
        -((∑ k ∈ Finset.range (d + 2), termR u k) - R₀ u) -
          q * (1 - u) * ((∑ k ∈ Finset.range (d + 1), termR (u * q ^ 2) k) - R₀ (u * q ^ 2)) := by
      calc R₀ u + q * (1 - u) * R₀ (u * q ^ 2) - 1
          = ((∑ k ∈ Finset.range (d + 2), termR u k) +
              q * (1 - u) * ∑ k ∈ Finset.range (d + 1), termR (u * q ^ 2) k) -
              ((∑ k ∈ Finset.range (d + 2), termR u k) - R₀ u) -
              q * (1 - u) * ((∑ k ∈ Finset.range (d + 1), termR (u * q ^ 2) k) - R₀ (u * q ^ 2)) -
              1 := by ring
        _ = _ := by rw [hfin]; ring
    rw [hcomb]
    exact dvd_sub (dvd_neg.mpr hd1) (dvd_mul_of_dvd_right hd2 _)
  have hdvd : ∀ (d : ℕ) (u : A⟦X⟧), q ^ d ∣ L u - R₀ u := by
    intro d
    induction d with
    | zero => intro u; simp
    | succ d ih =>
      intro u
      have hdiff : L u - R₀ u = -(q * (1 - u)) * (L (u * q ^ 2) - R₀ (u * q ^ 2)) := by
        have h1 := hL_eq u
        have h2 := hR_eq u
        calc L u - R₀ u = (L u + q * (1 - u) * L (u * q ^ 2)) -
              (R₀ u + q * (1 - u) * R₀ (u * q ^ 2)) -
              q * (1 - u) * (L (u * q ^ 2) - R₀ (u * q ^ 2)) := by ring
          _ = _ := by rw [h1, h2, sub_self, zero_sub]; ring
      rw [hdiff, pow_succ']
      exact mul_dvd_mul (dvd_neg.mpr (dvd_mul_of_dvd_left dvd_rfl _)) (ih (u * q ^ 2))
  ext d
  exact coeff_eq_of_X_pow_dvd_sub_ds (hdvd (d + 1) t)

end AuxIdentities

/-! ### Weighted Sum-of-Tails Identity (Section 3.4) -/

section Section34

private lemma dual_sum_tri_eq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
    (∑' m : ℕ, (1 + C (DualNumber.eps : DualNumber R)) ^ m *
        (X : (DualNumber R)⟦X⟧) ^ (m * (m + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X m) 1) =
      (pentagonalSeries (DualNumber R) *
          invOfUnit (∏' k : ℕ, (1 + (X : (DualNumber R)⟦X⟧) ^ (k + 1))) 1) *
        ∑' n : ℕ, QAnalogue.qPochhammer (-1) X n *
          (∏' k : ℕ, (1 + ((1 + C (DualNumber.eps : DualNumber R)) *
            (X : (DualNumber R)⟦X⟧) ^ (n + 1)) * (X : (DualNumber R)⟦X⟧) ^ k)) *
          (X : (DualNumber R)⟦X⟧) ^ n * invOfUnit (QAnalogue.qPochhammer X X n) 1 := by
  let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
  let _ : T2Space (DualNumber R) := inferInstanceAs (T2Space (R × R))
  let z : (DualNumber R)⟦X⟧ := 1 + C DualNumber.eps
  let q : (DualNumber R)⟦X⟧ := X
  let tL : ℕ → (DualNumber R)⟦X⟧ := fun m ↦
    z ^ m * q ^ (m * (m + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-q) q m) 1
  let Pplus : (DualNumber R)⟦X⟧ := ∏' k : ℕ, (1 + q ^ (k + 1))
  let pref : (DualNumber R)⟦X⟧ := pentagonalSeries (DualNumber R) * invOfUnit Pplus 1
  let tR : ℕ → (DualNumber R)⟦X⟧ := fun n ↦
    QAnalogue.qPochhammer (-1) q n * (∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) *
      q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1
  have htL_sum : HasSum tL (∑' m : ℕ, tL m) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_ds m; omega)) _) _⟩).hasSum
  have htR_sum : HasSum tR (∑' n : ℕ, tR n) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _⟩).hasSum
  have hcoeff : ∀ d : ℕ,
      PowerSeries.coeff d (∑' m : ℕ, tL m) = PowerSeries.coeff d (pref * ∑' n : ℕ, tR n) := by
    intro d
    refine coeff_eq_of_X_pow_dvd_sub_ds ?_
    set B := d + 1
    have hdL := X_pow_dvd_sum_sub_ds (d := d) (B := B) htL_sum fun m hm ↦
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_ds m; omega)) _) _
    have hdR := X_pow_dvd_sum_sub_ds (d := d) (B := B) htR_sum fun n hn ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
    have heul : ∀ n : ℕ, q ^ (d + 1) ∣
        (∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) -
          ∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
            invOfUnit (QAnalogue.qPochhammer q q m) 1 := by
      intro n
      have he := PowerSeries.hasSum_euler_qExp (z * q ^ n)
      have hprod_eq : (∏' k : ℕ, (1 + (z * q ^ n) * q ^ (k + 1))) =
          ∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k) := by
        congr 1; funext k; rw [pow_succ']; ring
      rw [hprod_eq] at he
      have htr := X_pow_dvd_sum_sub_ds (d := d) (B := B) he fun m hm ↦
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_ds m; omega)) _) _
      have hqp_eq : ∀ m : ℕ, (∏ i ∈ Finset.range m, (1 - (X : (DualNumber R)⟦X⟧) ^ (i + 1))) =
          QAnalogue.qPochhammer q q m := fun m ↦ by
        rw [QAnalogue.qPochhammer_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [q]; rw [← pow_succ']
      simp_rw [hqp_eq] at htr
      have hcongr : (∑ m ∈ Finset.range B,
            (z * q ^ n) ^ m * (X : (DualNumber R)⟦X⟧) ^ (m * (m + 1) / 2) *
              invOfUnit (QAnalogue.qPochhammer q q m) 1) =
          ∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
            invOfUnit (QAnalogue.qPochhammer q q m) 1 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [q]; rw [mul_pow, ← pow_mul, pow_add]; ring
      rw [hcongr] at htr
      exact dvd_neg.mp (by simpa using htr)
    have hqb_inner : ∀ m : ℕ, q ^ (d + 1) ∣
        (pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
          (∑ n ∈ Finset.range B, QAnalogue.qPochhammer (-1) q n *
            invOfUnit (QAnalogue.qPochhammer q q n) 1 * (q ^ (m + 1)) ^ n) -
        invOfUnit (QAnalogue.qPochhammer (-q) q m) 1 := by
      intro m
      have hqb := hasSum_qBinom_series (-1 : (DualNumber R)⟦X⟧) (q := q) (z := q ^ (m + 1))
        (by simp [q]) (by simp [q, zero_pow (Nat.succ_ne_zero m)])
      have hqb_tr := X_pow_dvd_sum_sub_ds (d := d) (B := B) hqb fun n hn ↦ by
        rw [← pow_mul]
        exact dvd_mul_of_dvd_right
          (pow_dvd_pow _ (hn.trans (Nat.le_mul_of_pos_left n (Nat.succ_pos m)))) _
      have hprod_id :
          (pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
            ((∏' k : ℕ, (1 - (-1 * q ^ (m + 1)) * q ^ k)) *
              invOfUnit (∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) 1) =
          invOfUnit (QAnalogue.qPochhammer (-q) q m) 1 := by
        have h1 : Pplus = QAnalogue.qPochhammer (-q) q m *
            ∏' k : ℕ, (1 + q ^ (m + 1) * q ^ k) := by
          have hsh := tprod_one_sub_mul_pow_eq_qPochhammer_mul_ds (t := -q) (q := q) (by simp [q]) m
          have hp1 : (∏' k : ℕ, (1 - -q * q ^ k)) = Pplus := by
            congr 1; funext k; rw [neg_mul, sub_neg_eq_add, pow_succ']
          have hp2 : (∏' k : ℕ, (1 - (-q * q ^ m) * q ^ k)) =
              ∏' k : ℕ, (1 + q ^ (m + 1) * q ^ k) := by
            congr 1; funext k; rw [pow_succ']; ring
          rw [← hp1, hsh, hp2]
        have h2 : pentagonalSeries (DualNumber R) = QAnalogue.qPochhammer q q m *
            ∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k) := by
          have hp := PowerSeries.WithPiTopology.tprod_one_sub_X_pow (DualNumber R)
          have hsh := tprod_one_sub_mul_pow_eq_qPochhammer_mul_ds (t := q) (q := q) (by simp [q]) m
          have hp_eq : (∏' k : ℕ, (1 - q * q ^ k)) = pentagonalSeries (DualNumber R) := by
            rw [← hp]; congr 1; funext k; rw [← pow_succ']
          rw [← hp_eq, hsh]; congr 1; congr 1; funext k; rw [pow_succ']
        have hcq : PowerSeries.constantCoeff q = 0 := PowerSeries.constantCoeff_X
        have hcc_Pplus : PowerSeries.constantCoeff Pplus = 1 := by
          have hp_eq : Pplus = ∏' k : ℕ, (1 - (-q) * q ^ k) := by
            dsimp only [Pplus]
            congr 1; funext k; rw [pow_succ']; ring
          rw [hp_eq, PowerSeries.constantCoeff_tprod_one_sub_mul_pow (-q) hcq]
          simp [hcq]
        have hcc_denom : PowerSeries.constantCoeff (∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) = 1 := by
          rw [PowerSeries.constantCoeff_tprod_one_sub_mul_pow (q ^ (m + 1)) hcq]
          simp [hcq]
        have hcc_neg : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-q) q m) = 1 :=
          cc_qPochhammer_ds (by simp [q]) m
        have hcc_pos : PowerSeries.constantCoeff (QAnalogue.qPochhammer q q m) = 1 :=
          cc_qPochhammer_ds (by simp [q]) m
        have h_num : (∏' k : ℕ, (1 - (-1 * q ^ (m + 1)) * q ^ k)) =
            ∏' k : ℕ, (1 + q ^ (m + 1) * q ^ k) := by
          congr 1; funext k; ring
        have hu1 : IsUnit Pplus := by
          rw [PowerSeries.isUnit_iff_constantCoeff, hcc_Pplus]; exact isUnit_one
        have hu2 : IsUnit (∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, hcc_denom]; exact isUnit_one
        have hu3 : IsUnit (QAnalogue.qPochhammer (-q) q m) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, hcc_neg]; exact isUnit_one
        have hu4 : IsUnit (QAnalogue.qPochhammer q q m) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, hcc_pos]; exact isUnit_one
        refine (hu1.mul (hu2.mul (hu3.mul hu4))).mul_left_cancel ?_
        dsimp only [pref]
        rw [h_num]
        calc Pplus * ((∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) *
              (QAnalogue.qPochhammer (-q) q m * QAnalogue.qPochhammer q q m)) *
              (pentagonalSeries (DualNumber R) * invOfUnit Pplus 1 *
                invOfUnit (QAnalogue.qPochhammer q q m) 1 *
                ((∏' k : ℕ, (1 + q ^ (m + 1) * q ^ k)) *
                  invOfUnit (∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) 1))
            = (Pplus * invOfUnit Pplus 1) *
                ((∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) *
                  invOfUnit (∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) 1) *
                (QAnalogue.qPochhammer q q m * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
                (pentagonalSeries (DualNumber R) *
                  (QAnalogue.qPochhammer (-q) q m * ∏' k : ℕ, (1 + q ^ (m + 1) * q ^ k))) := by
                ring
          _ = pentagonalSeries (DualNumber R) * Pplus := by
                rw [PowerSeries.mul_invOfUnit _ 1 hcc_Pplus,
                  PowerSeries.mul_invOfUnit _ 1 hcc_denom,
                  PowerSeries.mul_invOfUnit _ 1 hcc_pos, ← h1]; ring
          _ = (QAnalogue.qPochhammer q q m * ∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) * Pplus := by
                rw [h2]
          _ = Pplus * ((∏' k : ℕ, (1 - q ^ (m + 1) * q ^ k)) *
                ((QAnalogue.qPochhammer (-q) q m * invOfUnit (QAnalogue.qPochhammer (-q) q m) 1) *
                  QAnalogue.qPochhammer q q m)) := by
                rw [PowerSeries.mul_invOfUnit _ 1 hcc_neg]; ring
          _ = _ := by ring
      rw [← hprod_id, ← mul_sub]
      exact dvd_mul_of_dvd_right hqb_tr _
    have hdbl : (∑ m ∈ Finset.range B, tL m) - pref * ∑ n ∈ Finset.range B, tR n =
        -(pref * ∑ n ∈ Finset.range B,
          QAnalogue.qPochhammer (-1) q n *
            ((∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) -
              ∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
                invOfUnit (QAnalogue.qPochhammer q q m) 1) *
            q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1) -
        ∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
          ((pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
            (∑ n ∈ Finset.range B, QAnalogue.qPochhammer (-1) q n *
              invOfUnit (QAnalogue.qPochhammer q q n) 1 * (q ^ (m + 1)) ^ n) -
            invOfUnit (QAnalogue.qPochhammer (-q) q m) 1) := by
      have hswap : pref * ∑ n ∈ Finset.range B,
            QAnalogue.qPochhammer (-1) q n *
              (∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
                invOfUnit (QAnalogue.qPochhammer q q m) 1) *
              q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1 =
          ∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
            ((pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
              (∑ n ∈ Finset.range B, QAnalogue.qPochhammer (-1) q n *
                invOfUnit (QAnalogue.qPochhammer q q n) 1 * (q ^ (m + 1)) ^ n)) := by
        simp_rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← pow_mul, pow_add]; ring
      dsimp only [tL, tR]
      have hdiffR : (∑ n ∈ Finset.range B,
            QAnalogue.qPochhammer (-1) q n *
              (∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) *
              q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1) -
          (∑ n ∈ Finset.range B,
            QAnalogue.qPochhammer (-1) q n *
              (∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
                invOfUnit (QAnalogue.qPochhammer q q m) 1) *
              q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1) =
          ∑ n ∈ Finset.range B,
            QAnalogue.qPochhammer (-1) q n *
              ((∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) -
                ∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
                  invOfUnit (QAnalogue.qPochhammer q q m) 1) *
              q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      have hsub_tL : (∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
            ((pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
              (∑ n ∈ Finset.range B, QAnalogue.qPochhammer (-1) q n *
                invOfUnit (QAnalogue.qPochhammer q q n) 1 * (q ^ (m + 1)) ^ n) -
              invOfUnit (QAnalogue.qPochhammer (-q) q m) 1)) =
          (∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
            ((pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
              (∑ n ∈ Finset.range B, QAnalogue.qPochhammer (-1) q n *
                invOfUnit (QAnalogue.qPochhammer q q n) 1 * (q ^ (m + 1)) ^ n))) -
          ∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
            invOfUnit (QAnalogue.qPochhammer (-q) q m) 1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      calc (∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-q) q m) 1) -
            pref * ∑ n ∈ Finset.range B,
              QAnalogue.qPochhammer (-1) q n * (∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) *
                q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1
          = -(pref * ((∑ n ∈ Finset.range B,
                QAnalogue.qPochhammer (-1) q n * (∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) *
                  q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1) -
              ∑ n ∈ Finset.range B,
                QAnalogue.qPochhammer (-1) q n *
                  (∑ m ∈ Finset.range B, z ^ m * q ^ (m * n + m * (m + 1) / 2) *
                    invOfUnit (QAnalogue.qPochhammer q q m) 1) *
                  q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1)) -
            ((∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
                ((pref * invOfUnit (QAnalogue.qPochhammer q q m) 1) *
                  (∑ n ∈ Finset.range B, QAnalogue.qPochhammer (-1) q n *
                    invOfUnit (QAnalogue.qPochhammer q q n) 1 * (q ^ (m + 1)) ^ n))) -
              ∑ m ∈ Finset.range B, z ^ m * q ^ (m * (m + 1) / 2) *
                invOfUnit (QAnalogue.qPochhammer (-q) q m) 1) := by rw [← hswap]; ring
        _ = _ := by rw [hdiffR, hsub_tL]
    have hcomb : (∑' m : ℕ, tL m) - pref * ∑' n : ℕ, tR n =
        -((∑ m ∈ Finset.range B, tL m) - ∑' m : ℕ, tL m) +
          pref * ((∑ n ∈ Finset.range B, tR n) - ∑' n : ℕ, tR n) +
          ((∑ m ∈ Finset.range B, tL m) - pref * ∑ n ∈ Finset.range B, tR n) := by
      rw [mul_sub]; ring
    rw [hcomb, hdbl]
    refine dvd_add (dvd_add (dvd_neg.mpr hdL) (dvd_mul_of_dvd_right hdR _)) ?_
    refine dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right (Finset.dvd_sum fun n _ ↦ ?_) _))
      (Finset.dvd_sum fun m _ ↦ ?_)
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (heul n) _) _) _
    · exact dvd_mul_of_dvd_right (hqb_inner m) _
  ext d
  · exact congrArg TrivSqZeroExt.fst (hcoeff d)
  · exact congrArg TrivSqZeroExt.snd (hcoeff d)

/-- Section 3.4 weighted sum-of-tails identity (`B(q)` in `\label{thm:mexsum1}`):
`\sum_{m=1}^{\infty} \frac{m q^{m(m+1)/2}}{(-q)_m} =
(q)_\infty \left(G_0(q) + 2 \sum_{n=1}^{\infty} \frac{q^n}{(q)_n (1 + q^n)} G_n(q)\right)`. -/
theorem sum_nat_mul_qPochhammer_neg_mul_pow_tri
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' m : ℕ, ((m + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)) =
      pentagonalSeries R * (qSeriesTailG R 0 +
        2 * ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) *
          invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
          qSeriesTailG R (n + 1)) := by
  let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
  let _ : T2Space (DualNumber R) := inferInstanceAs (T2Space (R × R))
  let z : (DualNumber R)⟦X⟧ := 1 + C DualNumber.eps
  let q : (DualNumber R)⟦X⟧ := X
  let tL : ℕ → (DualNumber R)⟦X⟧ := fun m ↦
    z ^ m * q ^ (m * (m + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-q) q m) 1
  let Pplus : (DualNumber R)⟦X⟧ := ∏' k : ℕ, (1 + q ^ (k + 1))
  let pref : (DualNumber R)⟦X⟧ := pentagonalSeries (DualNumber R) * invOfUnit Pplus 1
  let tR : ℕ → (DualNumber R)⟦X⟧ := fun n ↦
    QAnalogue.qPochhammer (-1) q n * (∏' k : ℕ, (1 + (z * q ^ (n + 1)) * q ^ k)) *
      q ^ n * invOfUnit (QAnalogue.qPochhammer q q n) 1
  have htL_sum : HasSum tL (∑' m : ℕ, tL m) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_ds m; omega)) _) _⟩).hasSum
  have htR_sum : HasSum tR (∑' n : ℕ, tR n) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _⟩).hasSum
  have hmain_dual : (∑' m : ℕ, tL m) = pref * ∑' n : ℕ, tR n := dual_sum_tri_eq R
  -- Extract `\varepsilon`-components of both sides of `hmain_dual`.
  have hsum_L := hasSum_sndSeries htL_sum
  have h0_L : sndSeries (tL 0) = 0 := by
    have ht0 : tL 0 = inlSeries 1 := by simp [tL, invOfUnit_one_ds]
    rw [ht0, sndSeries_inlSeries]
  have hsh_L := hasSum_shift_one_ds hsum_L fun d ↦ ⟨d + 1, fun m hm ↦ by
    have hdvd : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣ tL m :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_ds m; omega)) _) _
    obtain ⟨u, hu⟩ := hdvd
    refine ⟨sndSeries u, ?_⟩
    ext k
    rw [PowerSeries.coeff_mul, coeff_sndSeries, hu, PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_X_pow, coeff_sndSeries]
    by_cases hp : p.1 = d + 1 <;> simp [hp]⟩
  rw [h0_L, sub_zero] at hsh_L
  have hcongr_L : (fun m : ℕ ↦ sndSeries (tL (m + 1))) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) := by
    funext m
    have ht_eq : tL (m + 1) =
        (1 + C (DualNumber.eps : DualNumber R)) ^ (m + 1) *
          inlSeries ((X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) := by
      dsimp only [tL, z, q]
      rw [map_mul, map_pow, inlSeries_X,
        inlSeries_invOfUnit (cc_qPochhammer_ds (by simp) (m + 1)),
        inlSeries_qPochhammer, map_neg, inlSeries_X,
        show (m + 1) * (m + 1 + 1) / 2 = (m + 1) * (m + 2) / 2 by ring, mul_assoc]
    rw [ht_eq, sndSeries_one_add_C_eps_pow_mul]
  rw [hcongr_L] at hsh_L
  let PplusR : R⟦X⟧ := ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))
  let prefR : R⟦X⟧ := pentagonalSeries R * invOfUnit PplusR 1
  have hcc_PplusR : PowerSeries.constantCoeff PplusR = 1 := by
    have hp_eq : (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) =
        ∏' k : ℕ, (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ k) := by
      congr 1; funext k; rw [neg_mul, sub_neg_eq_add, pow_succ']
    dsimp only [PplusR]
    rw [hp_eq, PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ (by simp)]; simp
  have hinl_Pplus : inlSeries PplusR = Pplus := by
    have hcoeff : ∀ d : ℕ, PowerSeries.coeff d (inlSeries PplusR) = PowerSeries.coeff d Pplus := by
      intro d
      refine coeff_eq_of_X_pow_dvd_sub_ds ?_
      have hd1 := X_pow_dvd_tprod_sub_prod_range_id (g := fun k : ℕ ↦ 1 + (X : R⟦X⟧) ^ (k + 1))
        (fun e ↦ ⟨e, fun i hi ↦ by simpa using pow_dvd_pow (X : R⟦X⟧) (by omega)⟩)
        d (d + 1) (fun i hi ↦ by simpa using pow_dvd_pow (X : R⟦X⟧) (by omega))
      have hd2 := X_pow_dvd_tprod_sub_prod_range_id (g := fun k : ℕ ↦ 1 + q ^ (k + 1))
        (fun e ↦ ⟨e, fun i hi ↦ by simpa [q] using pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by omega)⟩)
        d (d + 1) (fun i hi ↦ by simpa [q] using pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by omega))
      have hfin_p : inlSeries (∏ k ∈ Finset.range (d + 1), (1 + (X : R⟦X⟧) ^ (k + 1))) =
          ∏ k ∈ Finset.range (d + 1), (1 + q ^ (k + 1)) := by
        rw [map_prod]; refine Finset.prod_congr rfl fun k _ ↦ by simp [q]
      have hsub1 : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣
          inlSeries PplusR - ∏ k ∈ Finset.range (d + 1), (1 + q ^ (k + 1)) := by
        rw [← hfin_p, ← map_sub]
        obtain ⟨u, hu⟩ := hd1
        refine ⟨inlSeries u, ?_⟩
        rw [hu, ← inlSeries_X, ← map_pow, ← map_mul]
      rw [show inlSeries PplusR - Pplus =
          (inlSeries PplusR - ∏ k ∈ Finset.range (d + 1), (1 + q ^ (k + 1))) -
            (Pplus - ∏ k ∈ Finset.range (d + 1), (1 + q ^ (k + 1))) by ring]
      exact dvd_sub hsub1 hd2
    ext d
    · exact congrArg TrivSqZeroExt.fst (hcoeff d)
    · exact congrArg TrivSqZeroExt.snd (hcoeff d)
  have hinl_pent : inlSeries (pentagonalSeries R) = pentagonalSeries (DualNumber R) := by
    rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
      ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow (DualNumber R)]
    have hcoeff : ∀ d : ℕ,
        PowerSeries.coeff d (inlSeries (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1)))) =
          PowerSeries.coeff d (∏' k : ℕ, (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1))) := by
      intro d
      refine coeff_eq_of_X_pow_dvd_sub_ds ?_
      have hd1 := X_pow_dvd_tprod_sub_prod_range_id (g := fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k + 1))
        (fun e ↦ ⟨e, fun i hi ↦ by simpa using pow_dvd_pow (X : R⟦X⟧) (by omega)⟩)
        d (d + 1) (fun i hi ↦ by simpa using pow_dvd_pow (X : R⟦X⟧) (by omega))
      have hd2 := X_pow_dvd_tprod_sub_prod_range_id
        (g := fun k : ℕ ↦ 1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1))
        (fun e ↦ ⟨e, fun i hi ↦ by simpa using pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by omega)⟩)
        d (d + 1) (fun i hi ↦ by simpa using pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by omega))
      have hfin_p : inlSeries (∏ k ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ (k + 1))) =
          ∏ k ∈ Finset.range (d + 1), (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1)) := by
        rw [map_prod]; refine Finset.prod_congr rfl fun k _ ↦ by simp
      have hsub1 : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣
          inlSeries (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) -
            ∏ k ∈ Finset.range (d + 1), (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1)) := by
        rw [← hfin_p, ← map_sub]
        obtain ⟨u, hu⟩ := hd1
        refine ⟨inlSeries u, ?_⟩
        rw [hu, ← inlSeries_X, ← map_pow, ← map_mul]
      rw [show inlSeries (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) -
            ∏' k : ℕ, (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1)) =
          (inlSeries (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) -
            ∏ k ∈ Finset.range (d + 1), (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1))) -
            ((∏' k : ℕ, (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1))) -
              ∏ k ∈ Finset.range (d + 1), (1 - (X : (DualNumber R)⟦X⟧) ^ (k + 1))) by ring]
      exact dvd_sub hsub1 hd2
    ext d
    · exact congrArg TrivSqZeroExt.fst (hcoeff d)
    · exact congrArg TrivSqZeroExt.snd (hcoeff d)
  have hinl_pref : inlSeries prefR = pref := by
    dsimp only [prefR, pref]
    rw [map_mul, hinl_pent, inlSeries_invOfUnit hcc_PplusR, hinl_Pplus]
  have hsum_R := hasSum_sndSeries htR_sum
  have hsh_R := hasSum_shift_one_ds hsum_R fun d ↦ ⟨d + 1, fun n hn ↦ by
    have hdvd : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣ tR n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
    obtain ⟨u, hu⟩ := hdvd
    refine ⟨sndSeries u, ?_⟩
    ext k
    rw [PowerSeries.coeff_mul, coeff_sndSeries, hu, PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_X_pow, coeff_sndSeries]
    by_cases hp : p.1 = d + 1 <;> simp [hp]⟩
  have hR0 : sndSeries (tR 0) = PplusR * qSeriesTailG R 0 := by
    have ht0 : tR 0 =
        ∏' k : ℕ, (1 + (1 + C (DualNumber.eps : DualNumber R)) *
          inlSeries ((X : R⟦X⟧) ^ (k + 1))) := by
      dsimp only [tR, z, q]
      simp only [QAnalogue.qPochhammer_zero, pow_zero, invOfUnit_one_ds, one_mul, mul_one]
      congr 1; funext k; rw [map_pow, inlSeries_X, pow_succ']; ring
    have hprod_snd := sndSeries_tprod_one_add_C_eps_mul (g := fun k : ℕ ↦ (X : R⟦X⟧) ^ (k + 1))
      (fun k ↦ by simp) (fun d ↦ ⟨d, fun k hk ↦ pow_dvd_pow _ (by omega)⟩)
    rw [ht0]
    refine hprod_snd.trans ?_
    rw [qSeriesTailG_def]
    congr 1; congr 1; funext k; rw [zero_add, add_comm 1 k]
  have hRsucc : ∀ n : ℕ, sndSeries (tR (n + 1)) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (n + 2 + k))) * qSeriesTailG R (n + 1) *
        (QAnalogue.qPochhammer (-1) X (n + 1) * (X : R⟦X⟧) ^ (n + 1) *
          invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1) := by
    intro n
    have htn : tR (n + 1) =
        (∏' k : ℕ, (1 + (1 + C (DualNumber.eps : DualNumber R)) *
          inlSeries ((X : R⟦X⟧) ^ (n + 2 + k)))) *
        inlSeries (QAnalogue.qPochhammer (-1) X (n + 1) * (X : R⟦X⟧) ^ (n + 1) *
          invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1) := by
      dsimp only [tR, z, q]
      rw [map_mul, map_mul, map_pow, inlSeries_X,
        inlSeries_invOfUnit (cc_qPochhammer_ds (by simp) (n + 1)),
        inlSeries_qPochhammer, inlSeries_qPochhammer, map_neg, map_one, inlSeries_X]
      have hp_eq : (∏' k : ℕ, (1 + (1 + C (DualNumber.eps : DualNumber R)) *
            (X : (DualNumber R)⟦X⟧) ^ (n + 1 + 1) * (X : (DualNumber R)⟦X⟧) ^ k)) =
          ∏' k : ℕ, (1 + (1 + C (DualNumber.eps : DualNumber R)) *
            inlSeries ((X : R⟦X⟧) ^ (n + 2 + k))) := by
        congr 1; funext k; rw [map_pow, inlSeries_X, show n + 2 + k = n + 1 + 1 + k by omega,
          pow_add]; ring
      rw [← hp_eq]; ring
    have hprod_snd := sndSeries_tprod_one_add_C_eps_mul
      (g := fun k : ℕ ↦ (X : R⟦X⟧) ^ (n + 2 + k))
      (fun k ↦ by simp) (fun d ↦ ⟨d, fun k hk ↦ pow_dvd_pow _ (by omega)⟩)
    rw [htn, sndSeries_mul_inlSeries]
    refine (congrArg (· * _) hprod_snd).trans ?_
    rw [qSeriesTailG_def]
  have hprefR0 : prefR * sndSeries (tR 0) = pentagonalSeries R * qSeriesTailG R 0 := by
    rw [hR0]
    dsimp only [prefR]
    calc pentagonalSeries R * invOfUnit PplusR 1 * (PplusR * qSeriesTailG R 0)
        = pentagonalSeries R * (PplusR * invOfUnit PplusR 1) * qSeriesTailG R 0 := by ring
      _ = _ := by rw [PowerSeries.mul_invOfUnit PplusR 1 hcc_PplusR, mul_one]
  have hprefRsucc : ∀ n : ℕ, prefR * sndSeries (tR (n + 1)) =
      pentagonalSeries R * (2 * ((X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
        qSeriesTailG R (n + 1))) := by
    intro n
    rw [hRsucc n]
    have hq_neg1 : QAnalogue.qPochhammer (-1 : R⟦X⟧) X (n + 1) =
        2 * QAnalogue.qPochhammer (-X) X n := by
      rw [QAnalogue.qPochhammer_succ_left]
      simp only [neg_mul, one_mul, sub_neg_eq_add]
      ring
    have hPplus_split : PplusR =
        QAnalogue.qPochhammer (-X) X n * (1 + (X : R⟦X⟧) ^ (n + 1)) *
          ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (n + 2 + k)) := by
      have hsh := tprod_one_sub_mul_pow_eq_qPochhammer_mul_ds
        (t := (-X : R⟦X⟧)) (q := X) (by simp) (n + 1)
      have hp1 : (∏' k : ℕ, (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ k)) = PplusR := by
        congr 1; funext k; rw [neg_mul, sub_neg_eq_add, pow_succ']
      have hp2 : (∏' k : ℕ, (1 - (-X * (X : R⟦X⟧) ^ (n + 1)) * (X : R⟦X⟧) ^ k)) =
          ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (n + 2 + k)) := by
        congr 1; funext k
        rw [neg_mul, neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_add,
          show n + 2 + k = n + 1 + 1 + k by omega]
      rw [← hp1, hsh, hp2, QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_succ']
    have hcc_qX : PowerSeries.constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X (n + 1)) = 1 :=
      cc_qPochhammer_ds (by simp) (n + 1)
    have hcc_1p : PowerSeries.constantCoeff (1 + (X : R⟦X⟧) ^ (n + 1)) = 1 := by simp
    rw [hq_neg1, ← invOfUnit_mul_invOfUnit_ds hcc_qX hcc_1p]
    have hu1 : IsUnit PplusR := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc_PplusR]; exact isUnit_one
    have hu2 : IsUnit (1 + (X : R⟦X⟧) ^ (n + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc_1p]; exact isUnit_one
    refine (hu1.mul hu2).mul_left_cancel ?_
    dsimp only [prefR]
    calc PplusR * (1 + (X : R⟦X⟧) ^ (n + 1)) *
          (pentagonalSeries R * invOfUnit PplusR 1 *
            ((∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (n + 2 + k))) * qSeriesTailG R (n + 1) *
              (2 * QAnalogue.qPochhammer (-X) X n * (X : R⟦X⟧) ^ (n + 1) *
                invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1)))
        = (PplusR * invOfUnit PplusR 1) *
            (QAnalogue.qPochhammer (-X) X n * (1 + (X : R⟦X⟧) ^ (n + 1)) *
              ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (n + 2 + k))) *
            (pentagonalSeries R * (2 * ((X : R⟦X⟧) ^ (n + 1) *
              invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1 *
              qSeriesTailG R (n + 1)))) := by ring
      _ = PplusR * (pentagonalSeries R * (2 * ((X : R⟦X⟧) ^ (n + 1) *
            invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1 *
            qSeriesTailG R (n + 1)))) := by
            rw [PowerSeries.mul_invOfUnit PplusR 1 hcc_PplusR, one_mul, ← hPplus_split]
      _ = PplusR * (1 + (X : R⟦X⟧) ^ (n + 1)) *
            (pentagonalSeries R * (2 * ((X : R⟦X⟧) ^ (n + 1) *
              (invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1 *
                invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1) *
              qSeriesTailG R (n + 1)))) := by
            calc PplusR * (pentagonalSeries R * (2 * ((X : R⟦X⟧) ^ (n + 1) *
                    invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1 *
                    qSeriesTailG R (n + 1))))
                = PplusR * (pentagonalSeries R * (2 * ((X : R⟦X⟧) ^ (n + 1) *
                    (invOfUnit (QAnalogue.qPochhammer X X (n + 1)) 1 *
                      ((1 + (X : R⟦X⟧) ^ (n + 1)) * invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1)) 1)) *
                    qSeriesTailG R (n + 1)))) := by
                    rw [PowerSeries.mul_invOfUnit _ 1 hcc_1p, mul_one]
              _ = _ := by ring
  have hRHS_tail : (∑' n : ℕ, sndSeries (tR (n + 1))) =
      (∑' n : ℕ, sndSeries (tR n)) - sndSeries (tR 0) := by
    rw [hsh_R.tsum_eq, ← hsum_R.tsum_eq]
  have hsnd := congrArg sndSeries hmain_dual
  rw [hsh_L.tsum_eq.symm, ← hinl_pref, sndSeries_inlSeries_mul, hsum_R.tsum_eq.symm] at hsnd
  have hsum_tail := hasSum_mul_left_of_X_pow_dvd_ds prefR hsh_R
    (fun d ↦ ⟨d + 1, fun n hn ↦ by
      rw [hRsucc n]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (by omega)) _) _) _⟩)
  let rhsTerm : ℕ → R⟦X⟧ := fun n ↦
    (X : R⟦X⟧) ^ (n + 1) *
      invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
      qSeriesTailG R (n + 1)
  have hsum_rhs := hasSum_mul_left_of_X_pow_dvd_ds (pentagonalSeries R * 2)
    (summable_of_X_pow_dvd_ds (f := rhsTerm) fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _⟩).hasSum
    (fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _⟩)
  have hcongr_tail : (fun n : ℕ ↦ prefR * sndSeries (tR (n + 1))) =
      fun n : ℕ ↦ (pentagonalSeries R * 2) *
        ((X : R⟦X⟧) ^ (n + 1) *
          invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
          qSeriesTailG R (n + 1)) := by
    funext n; rw [hprefRsucc n]; ring
  rw [hcongr_tail] at hsum_tail
  calc (∑' m : ℕ, ((m + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1))
      = prefR * ∑' n : ℕ, sndSeries (tR n) := hsnd
    _ = prefR * (sndSeries (tR 0) + ∑' n : ℕ, sndSeries (tR (n + 1))) := by
          rw [hRHS_tail, add_sub_cancel]
    _ = prefR * sndSeries (tR 0) + ∑' n : ℕ, (pentagonalSeries R * 2) * rhsTerm n := by
          rw [mul_add, hRHS_tail, hsum_tail.tsum_eq, hsum_R.tsum_eq]
    _ = pentagonalSeries R * qSeriesTailG R 0 +
          (pentagonalSeries R * 2) * ∑' n : ℕ, rhsTerm n := by
          rw [hprefR0, hsum_rhs.tsum_eq]
    _ = _ := by dsimp only [rhsTerm]; ring

end Section34

end Papers.arxiv_2409_06121
