module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_06121.DualSeriesIdentities

import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Weighted Odd-Base $q$-Series Identities `C(q)` and `D(q)` (Section 3.5)

Evaluations of the differentiated odd-base series `C(q)` and `D(q)` in Section 3.5 of Aritram
Dhar, Avi Mukhopadhyay, and Rishabh Sarma (*"On new minimal excludants of overpartitions related to
some $q$-series of Ramanujan"*, `arXiv:2409.06121`).

## Main declarations

- `sum_nat_mul_qPochhammer_neg_odd_sq`: `C(q) = 1 + F(-q)` in Section 3.5.
- `sum_nat_mul_qPochhammer_neg_odd_sq_succ`: `D(q)` in Section 3.5.

## Source correspondence

- Section 3.5 (`C(q)` and `D(q)` in `\label{thm:mexsum2}`): `sum_nat_mul_qPochhammer_neg_odd_sq`,
  `sum_nat_mul_qPochhammer_neg_odd_sq_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_06121

open PowerSeries (C X invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

private local instance instTopologicalSpaceDualNumber {R : Type*} [TopologicalSpace R] :
    TopologicalSpace (DualNumber R) :=
  inferInstanceAs (TopologicalSpace (R × R))

private local instance instT2SpaceDualNumber {R : Type*} [TopologicalSpace R] [T2Space R] :
    T2Space (DualNumber R) :=
  inferInstanceAs (T2Space (R × R))

section Section35Helpers

variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

private lemma companionFNeg_eq_odd_tsum :
    companionFNeg R =
      ∑' m : ℕ, ((-1 : R) ^ m) •
        ((X : R⟦X⟧) ^ (m + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) m) := by
  have hqR := congrArg ((X : R⟦X⟧) * ·) (hasSum_oddSq_qBinom_eq ((X : R⟦X⟧) ^ 2))
  have hsL := hasSum_mul_left_of_X_pow_dvd_ds (X : R⟦X⟧)
    (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ ((X : R⟦X⟧) ^ 2) ^ k * (X : R⟦X⟧) ^ (k ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) _⟩).hasSum
    (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) _⟩)
  have hsR := hasSum_mul_left_of_X_pow_dvd_ds (X : R⟦X⟧)
    (summable_of_X_pow_dvd_ds (f := fun m : ℕ ↦
      QAnalogue.qPochhammer (X ^ 2) (X ^ 2) m * (-X) ^ m) fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_right (dvd_trans ⟨(-1 : R⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
        (pow_dvd_pow (-X) (by omega))) _⟩).hasSum
    (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_right
      (dvd_trans ⟨(-1 : R⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
        (pow_dvd_pow (-X) (by omega))) _⟩)
  rw [← hsL.tsum_eq, ← hsR.tsum_eq] at hqR
  rw [companionFNeg_def]
  convert hqR using 2
  · funext k
    rw [← pow_mul, ← mul_assoc, ← pow_add, ← pow_succ']
    congr 2; ring
  · funext m
    rw [PowerSeries.smul_eq_C_mul]
    have hneg : (-X : R⟦X⟧) ^ m = C ((-1 : R) ^ m) * (X : R⟦X⟧) ^ m := by
      rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
    rw [hneg, pow_succ']; ring

private lemma sndSeries_oddSq_qBinom_eq_companionFNeg :
    sndSeries (∑' k : ℕ,
      QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
        ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) =
      companionFNeg R := by
  have hR_sum : HasSum (fun k : ℕ ↦
      QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
        ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k)
      (∑' k : ℕ, QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
        ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_right
        (dvd_trans ⟨(-1 : (DualNumber R)⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
          (pow_dvd_pow (-X) (by omega))) _⟩).hasSum
  have hs := hasSum_sndSeries hR_sum
  have h0 : sndSeries (QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
      ((X : (DualNumber R)⟦X⟧) ^ 2) 0 * (-X) ^ 0) = 0 := by
    have ht0 : QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
        ((X : (DualNumber R)⟦X⟧) ^ 2) 0 * (-X) ^ 0 = inlSeries 1 := by simp
    rw [ht0, sndSeries_inlSeries]
  have hsh := hasSum_shift_one_ds hs fun d ↦ ⟨d + 1, fun k hk ↦ by
    have hdvd : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣
        QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
          ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k :=
      dvd_mul_of_dvd_right
        (dvd_trans ⟨(-1 : (DualNumber R)⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
          (pow_dvd_pow (-X) (by omega))) _
    obtain ⟨u, hu⟩ := hdvd
    refine ⟨sndSeries u, ?_⟩
    ext j
    rw [PowerSeries.coeff_mul, coeff_sndSeries, hu, PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_X_pow, coeff_sndSeries]
    by_cases hp : p.1 = d + 1 <;> simp [hp]⟩
  rw [h0, sub_zero] at hsh
  rw [companionFNeg_eq_odd_tsum, hsh.tsum_eq.symm]
  congr 1; funext m
  have heps : C (DualNumber.eps : DualNumber R) * C (DualNumber.eps : DualNumber R) = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hpoch : QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
      ((X : (DualNumber R)⟦X⟧) ^ 2) (m + 1) =
      -C DualNumber.eps * inlSeries (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) m) := by
    rw [QAnalogue.qPochhammer_succ_left]
    have h1mz : 1 - (1 + C (DualNumber.eps : DualNumber R)) = -C DualNumber.eps := by
      rw [sub_add_cancel_left]
    have hqp := one_add_C_eps_qPochhammer (u := (X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 2) (by simp) m
    rw [map_pow, inlSeries_X] at hqp
    rw [h1mz, hqp, mul_sub, neg_mul, neg_mul, ← mul_assoc, heps, zero_mul, neg_zero, sub_zero]
  have hnegX : (-X : (DualNumber R)⟦X⟧) ^ (m + 1) =
      inlSeries (((-1 : R) ^ (m + 1)) • (X : R⟦X⟧) ^ (m + 1)) := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow inlSeries, inlSeries_X,
      map_pow (C : R →+* R⟦X⟧), map_pow inlSeries, map_neg, map_one, ← mul_pow, map_neg, map_one,
      neg_one_mul]
  have hprod : -C DualNumber.eps * inlSeries (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) m) *
      inlSeries (((-1 : R) ^ (m + 1)) • (X : R⟦X⟧) ^ (m + 1)) =
      0 - C DualNumber.eps * inlSeries (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) m *
        (((-1 : R) ^ (m + 1)) • (X : R⟦X⟧) ^ (m + 1))) := by
    rw [map_mul]; ring
  rw [hpoch, hnegX, hprod, sndSeries_sub, ← map_zero inlSeries, sndSeries_inlSeries, zero_sub,
    sndSeries_C_eps_mul_inlSeries, mul_smul_comm, pow_succ, mul_comm ((-1 : R) ^ m),
    neg_one_mul, neg_smul, neg_neg, mul_comm]

end Section35Helpers

/-- Section 3.5 weighted identity
`C(q) = \sum_{k=0}^{\infty} \frac{(k+1) q^{k^2}}{(-q; q^2)_{k+1}} = 1 + F(-q)`. -/
theorem sum_nat_mul_qPochhammer_neg_odd_sq
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, ((k + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ (k ^ 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)) =
      1 + companionFNeg R := by
  let u : ℕ → R⟦X⟧ := fun k ↦
    (X : R⟦X⟧) ^ (k ^ 2) * invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1
  have hu_dvd : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ u k :=
    fun d ↦ ⟨d + 1, fun k hk ↦ by
      dsimp only [u]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _⟩
  have h1 : (∑' k : ℕ, u k) = 1 := (hasSum_qPochhammer_neg_odd_sq R).tsum_eq
  have hsplit : (∑' k : ℕ, ((k + 1 : ℕ) : R) • u k) =
      (∑' k : ℕ, ((k : ℕ) : R) • u k) + ∑' k : ℕ, u k := by
    have hs1 := (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ ((k : ℕ) : R) • u k)
      fun d ↦ ⟨d + 1, fun k hk ↦ dvd_smul_of_dvd_ds ((k : ℕ) : R)
        (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)⟩).hasSum
    have hs2 := hasSum_qPochhammer_neg_odd_sq R
    have hadd := hasSum_add_of_X_pow_dvd_ds hs1 hs2
      (fun d ↦ ⟨d + 1, fun k hk ↦
        dvd_smul_of_dvd_ds ((k : ℕ) : R)
          (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)⟩) hu_dvd
    rw [h1, ← hadd.tsum_eq]
    congr 1; funext k; rw [Nat.cast_add_one, add_smul, one_smul]
  have hdual := congrArg sndSeries
    (hasSum_oddSq_qBinom_eq (1 + C (DualNumber.eps : DualNumber R)))
  have hL_sum : HasSum (fun k : ℕ ↦ (1 + C (DualNumber.eps : DualNumber R)) ^ k *
      (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)
      (∑' k : ℕ, (1 + C (DualNumber.eps : DualNumber R)) ^ k *
        (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by nlinarith)) _) _⟩).hasSum
  have hL_snd : sndSeries (∑' k : ℕ, (1 + C (DualNumber.eps : DualNumber R)) ^ k *
      (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) =
      ∑' k : ℕ, ((k : ℕ) : R) • u k := by
    rw [(hasSum_sndSeries hL_sum).tsum_eq.symm]
    congr 1; funext k
    have ht_eq : (1 + C (DualNumber.eps : DualNumber R)) ^ k *
        (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1 =
        (1 + C (DualNumber.eps : DualNumber R)) ^ k * inlSeries (u k) := by
      dsimp only [u]
      rw [map_mul, map_pow, inlSeries_X,
        inlSeries_invOfUnit (cc_qPochhammer_ds (by simp) (k + 1)),
        inlSeries_qPochhammer, map_neg, map_pow, inlSeries_X, mul_assoc]
    rw [ht_eq, sndSeries_one_add_C_eps_pow_mul]
  have hF_eq : sndSeries (∑' k : ℕ,
      QAnalogue.qPochhammer (1 + C (DualNumber.eps : DualNumber R))
        ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) = companionFNeg R :=
    sndSeries_oddSq_qBinom_eq_companionFNeg
  rw [hL_snd, hF_eq] at hdual
  rw [hsplit, hdual, h1, add_comm]

section Section35Helpers2

variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

private lemma hasSum_neg_of_X_pow_dvd_ds {f : ℕ → R⟦X⟧} {g : R⟦X⟧} (hf : HasSum f g)
    (hdf : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ f k) :
    HasSum (fun k ↦ -f k) (-g) := by
  choose B hB using hdf
  refine hasSum_of_X_pow_dvd_ds B (fun d k hk ↦ dvd_neg.mpr (hB d k hk)) fun d ↦ ?_
  rw [Finset.sum_neg_distrib, map_neg, map_neg, neg_inj]
  exact coeff_eq_of_X_pow_dvd_sub_ds (X_pow_dvd_sum_sub_ds hf (hB d))

omit [TopologicalSpace R] [T2Space R] in
private lemma sndSeries_oddSq_qBinom_succ_term (n : ℕ) :
    sndSeries ((X : (DualNumber R)⟦X⟧) *
      (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
          (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) (n + 1) *
        (-X) ^ (n + 1))) =
      -((X : R⟦X⟧) * (((-1 : R) ^ (n + 1)) •
        ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1))) := by
  have hqp := one_add_C_eps_qPochhammer
    (u := (X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 2) (by simp) (n + 1)
  rw [map_pow, inlSeries_X] at hqp
  have hfactor : (X : (DualNumber R)⟦X⟧) * (-X) ^ (n + 1) =
      inlSeries (((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 2)) := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow inlSeries, inlSeries_X,
      map_pow (C : R →+* R⟦X⟧), map_pow inlSeries, map_neg, map_one, map_neg, map_one,
      pow_succ' (X : (DualNumber R)⟦X⟧)]
    ring
  have hsum_eq : (∑ i ∈ Finset.range (n + 1), (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ i *
        invOfUnit (1 - (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ i) 1) =
      ∑ i ∈ Finset.range (n + 1),
        (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← pow_add, show 2 + 2 * i = 2 * (i + 1) by omega]
  have hprod_eq : (X : (DualNumber R)⟦X⟧) *
      (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
          (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) (n + 1) *
        (-X) ^ (n + 1)) =
      inlSeries (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          (((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 2))) -
        C DualNumber.eps * inlSeries ((X : R⟦X⟧) * (((-1 : R) ^ (n + 1)) •
          ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1))) := by
    calc (X : (DualNumber R)⟦X⟧) *
          (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
              (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) (n + 1) *
            (-X) ^ (n + 1))
        = QAnalogue.qPochhammer ((1 + C DualNumber.eps) * (X : (DualNumber R)⟦X⟧) ^ 2)
              ((X : (DualNumber R)⟦X⟧) ^ 2) (n + 1) *
            ((X : (DualNumber R)⟦X⟧) * (-X) ^ (n + 1)) := by ring
      _ = (inlSeries (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1)) -
            C DualNumber.eps * inlSeries (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
              ∑ i ∈ Finset.range (n + 1), X ^ 2 * (X ^ 2) ^ i *
                invOfUnit (1 - X ^ 2 * (X ^ 2) ^ i) 1)) *
            inlSeries (((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 2)) := by
            rw [hqp, hfactor]
      _ = _ := by
            rw [sub_mul, ← map_mul, mul_assoc (C DualNumber.eps), ← map_mul, hsum_eq]
            congr 2
            congr 1
            rw [mul_smul_comm, mul_smul_comm, pow_succ']
            congr 1; ring
  rw [hprod_eq, sndSeries_sub, sndSeries_inlSeries, zero_sub, sndSeries_C_eps_mul_inlSeries]

private lemma sndSeries_oddSq_qBinom_succ_eq_qHarmonic :
    sndSeries ((X : (DualNumber R)⟦X⟧) * ∑' k : ℕ,
      QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
        (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) =
      -((X : R⟦X⟧) * ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
        ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1)) := by
  have hR_sum : HasSum (fun k : ℕ ↦ (X : (DualNumber R)⟦X⟧) *
      (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
        (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k))
      ((X : (DualNumber R)⟦X⟧) * ∑' k : ℕ,
        QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
          (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) :=
    hasSum_mul_left_of_X_pow_dvd_ds (X : (DualNumber R)⟦X⟧)
      (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
        dvd_mul_of_dvd_right
          (dvd_trans ⟨(-1 : (DualNumber R)⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
            (pow_dvd_pow (-X) (by omega))) _⟩).hasSum
      (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_right
        (dvd_trans ⟨(-1 : (DualNumber R)⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
          (pow_dvd_pow (-X) (by omega))) _⟩)
  have hs := hasSum_sndSeries hR_sum
  have h0 : sndSeries ((X : (DualNumber R)⟦X⟧) *
      (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
        (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) 0 * (-X) ^ 0)) = 0 := by
    have ht0 : (X : (DualNumber R)⟦X⟧) *
        (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
          (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) 0 * (-X) ^ 0) =
        inlSeries X := by simp
    rw [ht0, sndSeries_inlSeries]
  have hsh := hasSum_shift_one_ds hs fun d ↦ ⟨d + 1, fun k hk ↦ by
    have hdvd : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣
        (X : (DualNumber R)⟦X⟧) *
          (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
            (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_trans ⟨(-1 : (DualNumber R)⟦X⟧) ^ (d + 1), by rw [neg_pow, mul_comm]⟩
          (pow_dvd_pow (-X) (by omega))) _) _
    obtain ⟨u, hu⟩ := hdvd
    refine ⟨sndSeries u, ?_⟩
    ext j
    rw [PowerSeries.coeff_mul, coeff_sndSeries, hu, PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_X_pow, coeff_sndSeries]
    by_cases hp : p.1 = d + 1 <;> simp [hp]⟩
  rw [h0, sub_zero] at hsh
  have hcongr : (fun n : ℕ ↦ sndSeries ((X : (DualNumber R)⟦X⟧) *
      (QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
          (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) (n + 1) *
        (-X) ^ (n + 1)))) =
      fun n : ℕ ↦ -((X : R⟦X⟧) * (((-1 : R) ^ (n + 1)) •
        ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1))) :=
    funext sndSeries_oddSq_qBinom_succ_term
  rw [hcongr] at hsh
  have hdvd_inner : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      ((X : R⟦X⟧) * (((-1 : R) ^ (n + 1)) •
        ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1))) :=
    fun d ↦ ⟨d, fun n hn ↦ dvd_mul_of_dvd_right
      (dvd_smul_of_dvd_ds ((-1 : R) ^ (n + 1))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn)) _) _)) _⟩
  have hsum_inner := hasSum_mul_left_of_X_pow_dvd_ds (X : R⟦X⟧)
    (summable_of_X_pow_dvd_ds
      (f := fun n : ℕ ↦ ((-1 : R) ^ (n + 1)) •
        ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1))
      fun d ↦ ⟨d, fun n hn ↦ dvd_smul_of_dvd_ds ((-1 : R) ^ (n + 1))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn)) _) _)⟩).hasSum
    (fun d ↦ ⟨d, fun n hn ↦ dvd_smul_of_dvd_ds ((-1 : R) ^ (n + 1))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn)) _) _)⟩)
  rw [hsh.tsum_eq.symm, (hasSum_neg_of_X_pow_dvd_ds hsum_inner hdvd_inner).tsum_eq]

end Section35Helpers2

/-- Section 3.5 weighted identity
`D(q) = \sum_{k=0}^{\infty} \frac{(k+1) q^{(k+1)^2}}{(-q; q^2)_{k+1}} =
F(-q) - q \sum_{n=1}^{\infty} (-1)^n (q^2; q^2)_n q^n \sum_{i=1}^{n} \frac{q^{2i}}{1 - q^{2i}}`. -/
theorem sum_nat_mul_qPochhammer_neg_odd_sq_succ
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, ((k + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ ((k + 1) ^ 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)) =
      companionFNeg R -
        (X : R⟦X⟧) * ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
          ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1) := by
  let v : ℕ → R⟦X⟧ := fun k ↦
    (X : R⟦X⟧) ^ ((k + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1
  have hv_dvd : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ v k :=
    fun d ↦ ⟨d, fun k hk ↦ by
      dsimp only [v]
      exact dvd_mul_of_dvd_left
        (pow_dvd_pow (X : R⟦X⟧) (show d + 1 ≤ (k + 1) ^ 2 by nlinarith)) _⟩
  have hsplit : (∑' k : ℕ, ((k + 1 : ℕ) : R) • v k) =
      (∑' k : ℕ, ((k : ℕ) : R) • v k) + ∑' k : ℕ, v k := by
    have hs1 := (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ ((k : ℕ) : R) • v k)
      fun d ↦ ⟨d, fun k hk ↦ dvd_smul_of_dvd_ds ((k : ℕ) : R)
        (dvd_mul_of_dvd_left
          (pow_dvd_pow (X : R⟦X⟧) (show d + 1 ≤ (k + 1) ^ 2 by nlinarith)) _)⟩).hasSum
    have hs2 := (summable_of_X_pow_dvd_ds hv_dvd).hasSum
    have hadd := hasSum_add_of_X_pow_dvd_ds hs1 hs2
      (fun d ↦ ⟨d, fun k hk ↦
        dvd_smul_of_dvd_ds ((k : ℕ) : R)
          (dvd_mul_of_dvd_left
            (pow_dvd_pow (X : R⟦X⟧) (show d + 1 ≤ (k + 1) ^ 2 by nlinarith)) _)⟩)
      hv_dvd
    rw [← hadd.tsum_eq]
    congr 1; funext k; rw [Nat.cast_add_one, add_smul, one_smul]
  have h2 : (∑' k : ℕ, v k) = companionFNeg R := companionFNeg_def R
  have hdual := congrArg (fun F ↦ sndSeries ((X : (DualNumber R)⟦X⟧) * F))
    (hasSum_oddSq_qBinom_eq ((1 + C (DualNumber.eps : DualNumber R)) *
      (X : (DualNumber R)⟦X⟧) ^ 2))
  have hL_sum : HasSum (fun k : ℕ ↦ (X : (DualNumber R)⟦X⟧) *
      (((1 + C (DualNumber.eps : DualNumber R)) * (X : (DualNumber R)⟦X⟧) ^ 2) ^ k *
        (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1))
      ((X : (DualNumber R)⟦X⟧) * ∑' k : ℕ,
        ((1 + C (DualNumber.eps : DualNumber R)) * (X : (DualNumber R)⟦X⟧) ^ 2) ^ k *
        (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) :=
    hasSum_mul_left_of_X_pow_dvd_ds (X : (DualNumber R)⟦X⟧)
      (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by nlinarith)) _) _⟩).hasSum
      (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : (DualNumber R)⟦X⟧) (by nlinarith)) _) _⟩)
  have hL_snd : sndSeries ((X : (DualNumber R)⟦X⟧) * ∑' k : ℕ,
      ((1 + C (DualNumber.eps : DualNumber R)) * (X : (DualNumber R)⟦X⟧) ^ 2) ^ k *
        (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) =
      ∑' k : ℕ, ((k : ℕ) : R) • v k := by
    rw [(hasSum_sndSeries hL_sum).tsum_eq.symm]
    congr 1; funext k
    have ht_eq : (X : (DualNumber R)⟦X⟧) *
        (((1 + C (DualNumber.eps : DualNumber R)) * (X : (DualNumber R)⟦X⟧) ^ 2) ^ k *
          (X : (DualNumber R)⟦X⟧) ^ (k ^ 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) =
        (1 + C (DualNumber.eps : DualNumber R)) ^ k * inlSeries (v k) := by
      dsimp only [v]
      rw [map_mul, map_pow, inlSeries_X,
        inlSeries_invOfUnit (cc_qPochhammer_ds (by simp) (k + 1)),
        inlSeries_qPochhammer, map_neg, map_pow, inlSeries_X, mul_pow, ← pow_mul]
      calc (X : (DualNumber R)⟦X⟧) *
            ((1 + C DualNumber.eps) ^ k * X ^ (2 * k) * X ^ k ^ 2 *
              invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)
          = (1 + C DualNumber.eps) ^ k *
              ((X * X ^ (2 * k)) * X ^ k ^ 2 *
                invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by ring
        _ = (1 + C DualNumber.eps) ^ k *
              (X ^ (1 + (2 * k + k ^ 2)) *
                invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by
              rw [← pow_succ', ← pow_add, show 2 * k + 1 + k ^ 2 = 1 + (2 * k + k ^ 2) by ring]
        _ = _ := by rw [show 1 + (2 * k + k ^ 2) = (k + 1) ^ 2 by ring]
    rw [ht_eq, sndSeries_one_add_C_eps_pow_mul]
  have hH_eq : sndSeries ((X : (DualNumber R)⟦X⟧) * ∑' k : ℕ,
      QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) *
        (X : (DualNumber R)⟦X⟧) ^ 2) ((X : (DualNumber R)⟦X⟧) ^ 2) k * (-X) ^ k) =
      -((X : R⟦X⟧) * ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
        ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1)) :=
    sndSeries_oddSq_qBinom_succ_eq_qHarmonic
  rw [hL_snd, hH_eq] at hdual
  rw [hsplit, hdual, h2, add_comm, ← sub_eq_add_neg]

end Papers.arxiv_2409_06121
