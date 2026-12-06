module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121v2, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.QSeries.Lebesgue
public import Papers.arxiv_2409_06121.GeneratingSeries

import Mathlib.Algebra.DualNumber

/-!
# Ramanujan $q$-Series, Mock Theta Functions, and Basic Hypergeometric Transformations

Canonical formal power series definitions and identities in `R⟦X⟧` (under
`PowerSeries.WithPiTopology`) for Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma (*"On new
minimal excludants of overpartitions related to some $q$-series of Ramanujan"*,
`arXiv:2409.06121v2`):

1. Canonical $q$-series definitions (`ramanujanR1`, `ramanujanR2`, `ramanujanR3`, `companionF`,
   `companionFNeg`, `mockThetaF0`, `mockThetaCapF1`, `mockThetaCapF1Neg`, `qSeriesTailG`,
   `qHarmonicH`), rescaling identities, and Remark 5's $q$-harmonic binomial formula
   `qHarmonicH_eq_sum_qBinom`.
2. Telescoping summations (`hasSum_telescoping_qPochhammer`, `hasSum_qPochhammer_neg_mul_pow_tri`,
   `hasSum_qPochhammer_neg_left_mul_pow_tri`, `hasSum_qPochhammer_neg_odd_sq`,
   `hasSum_qPochhammer_neg_odd_sub_one_sub`), the formal $q$-binomial theorem
   `hasSum_qBinom_series`, Gupta's sum-of-tails identity `hasSum_qPochhammer_sub_tprod`, and the
   three-way equality `ramanujanR1 R = ramanujanR2 R = ramanujanR3 R`.
3. Weighted sum-of-tails and $q$-harmonic derivative identities
   (`sum_nat_mul_qPochhammer_neg_mul_pow_tri`, `sum_nat_mul_qPochhammer_neg_odd_sq`,
   `sum_nat_mul_qPochhammer_neg_odd_sq_succ`) establishing Sections 3.4--3.5.

## Main declarations

- Ramanujan & mock-theta series: `ramanujanR1`, `ramanujanR2`, `ramanujanR3`, `companionF`,
  `companionFNeg`, `mockThetaF0`, `mockThetaCapF1`, `mockThetaCapF1Neg`, `qSeriesTailG`,
  `qHarmonicH`.
- Three-way identity & Remark 5: `ramanujanR1_eq_ramanujanR2`, `ramanujanR2_eq_ramanujanR3`,
  `ramanujanR1_eq_ramanujanR3`, `rescale_neg_one_companionF`, `rescale_neg_one_mockThetaCapF1`,
  `qHarmonicH_eq_sum_qBinom`.
- Hypergeometric & weighted sum identities: `hasSum_telescoping_qPochhammer`,
  `hasSum_qPochhammer_neg_mul_pow_tri`, `hasSum_qPochhammer_neg_left_mul_pow_tri`,
  `hasSum_qPochhammer_neg_odd_sq`, `hasSum_qPochhammer_neg_odd_sub_one_sub`,
  `hasSum_qBinom_series`, `hasSum_qPochhammer_sub_tprod`,
  `sum_nat_mul_qPochhammer_neg_mul_pow_tri`, `sum_nat_mul_qPochhammer_neg_odd_sq`,
  `sum_nat_mul_qPochhammer_neg_odd_sq_succ`.

## Source correspondence

- Section 2 (Theorem 2.1, Remark 5): `ramanujanR1`, `ramanujanR2`,
  `ramanujanR3`, `ramanujanR1_eq_ramanujanR2`, `ramanujanR2_eq_ramanujanR3`, `companionF`,
  `companionFNeg`, `mockThetaF0`, `mockThetaCapF1`, `mockThetaCapF1Neg`, `qSeriesTailG`,
  `qHarmonicH`, `qHarmonicH_eq_sum_qBinom`.
- Section 3 (Eq. (3.1), and Sections 3.4--3.5):
  `hasSum_qBinom_series`, `hasSum_qPochhammer_neg_left_mul_pow_tri`,
  `hasSum_qPochhammer_sub_tprod`, `sum_nat_mul_qPochhammer_neg_mul_pow_tri`,
  `sum_nat_mul_qPochhammer_neg_odd_sq`, `sum_nat_mul_qPochhammer_neg_odd_sq_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06121

open Nat.Partition
open PowerSeries (C X rescale pentagonalSeries invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Private Power Series Helpers -/

private lemma two_mul_tri_qs (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_qs (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_qs m

private lemma le_tri_qs (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have := two_mul_tri_qs k; rcases k with _ | _ <;> [simp; nlinarith]

private lemma invOfUnit_one_qs {R : Type*} [CommRing R] : invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  simpa using PowerSeries.mul_invOfUnit (1 : R⟦X⟧) 1 rfl

private lemma dvd_smul_of_dvd_qs {R : Type*} [CommRing R] {c : R} {a b : R⟦X⟧}
    (h : a ∣ b) : a ∣ c • b := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨c • k, (mul_smul_comm c a k).symm⟩

private lemma cc_qPochhammer_of_cc_zero {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer a q k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [ha]

private lemma invOfUnit_mul_invOfUnit_qs {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 1) (hb : PowerSeries.constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hu : IsUnit (a * b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, ha, hb, mul_one]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 (by rw [map_mul, ha, hb, mul_one]; rfl),
    show a * b * (invOfUnit a 1 * invOfUnit b 1) =
      (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    PowerSeries.mul_invOfUnit _ 1 ha, PowerSeries.mul_invOfUnit _ 1 hb, mul_one]

private lemma hasSum_of_X_pow_dvd_qs {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧} (B : ℕ → ℕ)
    (hsupp : ∀ d m, B d ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f m)
    (heq : ∀ d, PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m) = PowerSeries.coeff d g) :
    HasSum f g := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

private lemma summable_of_X_pow_dvd_qs {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hsupp : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f m) :
    Summable f := by
  choose B hB using hsupp
  refine ⟨PowerSeries.mk fun d ↦ PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m), ?_⟩
  refine hasSum_of_X_pow_dvd_qs B hB fun d ↦ ?_
  rw [PowerSeries.coeff_mk]

private lemma X_pow_dvd_sum_sub_qs {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧} (hf : HasSum f g) {d B : ℕ}
    (hB : ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [PowerSeries.X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf e)

private lemma coeff_eq_of_X_pow_dvd_sub_qs {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : (X : R⟦X⟧) ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma hasSum_sub_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f g : ℕ → R⟦X⟧} {a b : R⟦X⟧} (hf : HasSum f a) (hg : HasSum g b)
    (hdf : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n)
    (hdg : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    HasSum (fun n ↦ f n - g n) (a - b) := by
  choose Bf hBf using hdf
  choose Bg hBg using hdg
  refine hasSum_of_X_pow_dvd_qs (fun d ↦ max (Bf d) (Bg d))
    (fun d n hn ↦ dvd_sub (hBf d n ((le_max_left _ _).trans hn))
      (hBg d n ((le_max_right _ _).trans hn))) fun d ↦ ?_
  rw [Finset.sum_sub_distrib, map_sub, map_sub]
  congr 1
  · exact coeff_eq_of_X_pow_dvd_sub_qs
      (X_pow_dvd_sum_sub_qs hf fun n hn ↦ hBf d n ((le_max_left _ _).trans hn))
  · exact coeff_eq_of_X_pow_dvd_sub_qs
      (X_pow_dvd_sum_sub_qs hg fun n hn ↦ hBg d n ((le_max_right _ _).trans hn))

private lemma hasSum_add_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f g : ℕ → R⟦X⟧} {a b : R⟦X⟧} (hf : HasSum f a) (hg : HasSum g b)
    (hdf : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n)
    (hdg : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    HasSum (fun n ↦ f n + g n) (a + b) := by
  choose Bf hBf using hdf
  choose Bg hBg using hdg
  refine hasSum_of_X_pow_dvd_qs (fun d ↦ max (Bf d) (Bg d))
    (fun d n hn ↦ dvd_add (hBf d n ((le_max_left _ _).trans hn))
      (hBg d n ((le_max_right _ _).trans hn))) fun d ↦ ?_
  rw [Finset.sum_add_distrib, map_add, map_add]
  congr 1
  · exact coeff_eq_of_X_pow_dvd_sub_qs
      (X_pow_dvd_sum_sub_qs hf fun n hn ↦ hBf d n ((le_max_left _ _).trans hn))
  · exact coeff_eq_of_X_pow_dvd_sub_qs
      (X_pow_dvd_sum_sub_qs hg fun n hn ↦ hBg d n ((le_max_right _ _).trans hn))

private lemma hasSum_mul_left_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : R⟦X⟧) {f : ℕ → R⟦X⟧} {a : R⟦X⟧} (hf : HasSum f a)
    (hdf : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum (fun n ↦ c * f n) (c * a) := by
  choose B hB using hdf
  refine hasSum_of_X_pow_dvd_qs B (fun d n hn ↦ dvd_mul_of_dvd_right (hB d n hn) c) fun d ↦ ?_
  rw [← Finset.mul_sum]
  refine coeff_eq_of_X_pow_dvd_sub_qs ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_dvd_sum_sub_qs hf (hB d)) c

private lemma hasSum_unique_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ℕ → R⟦X⟧} {a b : R⟦X⟧} (ha : HasSum f a) (hb : HasSum f b)
    (hdf : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    a = b := by
  choose B hB using hdf
  ext d
  refine coeff_eq_of_X_pow_dvd_sub_qs ?_
  have h1 := X_pow_dvd_sum_sub_qs ha (hB d)
  have h2 := X_pow_dvd_sum_sub_qs hb (hB d)
  convert dvd_sub h2 h1 using 1; ring

private lemma hasSum_rescale_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : R) {f : ℕ → R⟦X⟧} {a : R⟦X⟧} (hf : HasSum f a)
    (hdf : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum (fun n ↦ rescale r (f n)) (rescale r a) := by
  choose B hB using hdf
  have hres : ∀ d n, B d ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ rescale r (f n) := by
    intro d n hn
    obtain ⟨g, hg⟩ := hB d n hn
    refine ⟨C r ^ (d + 1) * rescale r g, ?_⟩
    rw [hg, map_mul, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
    ring
  refine hasSum_of_X_pow_dvd_qs B hres fun d ↦ ?_
  rw [← map_sum]
  refine coeff_eq_of_X_pow_dvd_sub_qs ?_
  rw [← map_sub]
  obtain ⟨g, hg⟩ := X_pow_dvd_sum_sub_qs hf (hB d)
  refine ⟨C r ^ (d + 1) * rescale r g, ?_⟩
  rw [hg, map_mul, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
  ring

private lemma X_pow_dvd_tprod_sub_prod_range_qs {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    (X : R⟦X⟧) ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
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
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma tprod_one_sub_mul_pow_eq_qPochhammer_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {t q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (n : ℕ) :
    (∏' k : ℕ, (1 - t * q ^ k)) =
      QAnalogue.qPochhammer t q n * ∏' k : ℕ, (1 - (t * q ^ n) * q ^ k) := by
  have hXq : (X : R⟦X⟧) ∣ q := PowerSeries.X_dvd_iff.mpr hq
  ext d
  refine coeff_eq_of_X_pow_dvd_sub_qs ?_
  have hd1 := X_pow_dvd_tprod_sub_prod_range_qs (g := fun k : ℕ ↦ 1 - t * q ^ k)
    (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hXq i)) _)⟩)
    d (n + (d + 1)) fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right
        ((pow_dvd_pow _ (by omega : d + 1 ≤ i)).trans (pow_dvd_pow_of_dvd hXq i)) _)
  have hd2 := X_pow_dvd_tprod_sub_prod_range_qs (g := fun k : ℕ ↦ 1 - (t * q ^ n) * q ^ k)
    (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hXq i)) _)⟩)
    d (d + 1) fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hXq i)) _)
  have hfin : (∏ i ∈ Finset.range (n + (d + 1)), (1 - t * q ^ i)) =
      QAnalogue.qPochhammer t q n * ∏ i ∈ Finset.range (d + 1), (1 - (t * q ^ n) * q ^ i) := by
    rw [Finset.prod_range_add, QAnalogue.qPochhammer_def]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_add, mul_assoc]
  have hcomb : (∏' k : ℕ, (1 - t * q ^ k)) -
        QAnalogue.qPochhammer t q n * ∏' k : ℕ, (1 - (t * q ^ n) * q ^ k) =
      ((∏' k : ℕ, (1 - t * q ^ k)) - ∏ i ∈ Finset.range (n + (d + 1)), (1 - t * q ^ i)) -
        QAnalogue.qPochhammer t q n *
          ((∏' k : ℕ, (1 - (t * q ^ n) * q ^ k)) -
            ∏ i ∈ Finset.range (d + 1), (1 - (t * q ^ n) * q ^ i)) := by
    rw [hfin]; ring
  rw [hcomb]
  exact dvd_sub hd1 (dvd_mul_of_dvd_right hd2 _)

private lemma X_pow_dvd_qPochhammer_sub_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {t q : R⟦X⟧}
    (ht : PowerSeries.constantCoeff t = 0) (hq : PowerSeries.constantCoeff q = 0)
    {d n : ℕ} (hn : d + 1 ≤ n) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      QAnalogue.qPochhammer t q n - ∏' k : ℕ, (1 - t * q ^ k) := by
  have hX_t : (X : R⟦X⟧) ∣ t := PowerSeries.X_dvd_iff.mpr ht
  have hX_q : (X : R⟦X⟧) ∣ q := PowerSeries.X_dvd_iff.mpr hq
  rw [tprod_one_sub_mul_pow_eq_qPochhammer_mul hq n,
    show QAnalogue.qPochhammer t q n -
        QAnalogue.qPochhammer t q n * ∏' k : ℕ, (1 - (t * q ^ n) * q ^ k) =
      QAnalogue.qPochhammer t q n * (1 - ∏' k : ℕ, (1 - (t * q ^ n) * q ^ k)) by ring]
  refine dvd_mul_of_dvd_right ?_ _
  have htr := X_pow_dvd_tprod_sub_prod_range_qs (g := fun k : ℕ ↦ 1 - (t * q ^ n) * q ^ k)
    (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hX_q i)) _)⟩)
    d 0 fun i _ ↦ by
      rw [sub_sub_cancel_left]
      have h1 : (X : R⟦X⟧) ^ (1 + n) ∣ t * q ^ n := by
        rw [pow_add, pow_one]; exact mul_dvd_mul hX_t (pow_dvd_pow_of_dvd hX_q n)
      exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans h1) _)
  rw [Finset.prod_range_zero] at htr
  exact dvd_neg.mp (by simpa using htr)

/-! ### Canonical $q$-Series of Ramanujan and Auxiliary Identities -/

section CanonicalQSeries

/-- First series representation of Ramanujan's function
`R(q) = \sum_{n=0}^{\infty} \frac{q^{n(n+1)/2}}{(-q)_n}`. -/
@[expose]
noncomputable def ramanujanR1 (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (n * (n + 1) / 2) *
    invOfUnit (QAnalogue.qPochhammer (-X) X n) 1

lemma ramanujanR1_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    ramanujanR1 R = ∑' n : ℕ, (X : R⟦X⟧) ^ (n * (n + 1) / 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) X n) 1 := rfl

/-- Second series representation of Ramanujan's function
`R(q) = 1 + \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q)_{n-1}`. -/
@[expose]
noncomputable def ramanujanR2 (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  1 + ∑' n : ℕ, ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n)

lemma ramanujanR2_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    ramanujanR2 R =
      1 + ∑' n : ℕ, ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n) := rfl

/-- Third series representation of Ramanujan's function
`R(q) = (q)_{\infty} + 2(q)_{\infty} \sum_{n=1}^{\infty} \frac{q^n}{(q)_n (1 + q^n)}`. -/
@[expose]
noncomputable def ramanujanR3 (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  pentagonalSeries R + 2 * pentagonalSeries R *
    ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) *
      invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1

lemma ramanujanR3_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    ramanujanR3 R = pentagonalSeries R + 2 * pentagonalSeries R *
      ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 := rfl

/-- Companion function `F(q) = \sum_{n=1}^{\infty} \frac{(-1)^n q^{n^2}}{(q; q^2)_n}`. -/
@[expose]
noncomputable def companionF (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
    ((X : R⟦X⟧) ^ ((n + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (n + 1)) 1)

lemma companionF_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    companionF R = ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
      ((X : R⟦X⟧) ^ ((n + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (n + 1)) 1) := rfl

/-- Sign-inverted companion function `F(-q) = \sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n}`. -/
@[expose]
noncomputable def companionFNeg (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ ((n + 1) ^ 2) *
    invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1

lemma companionFNeg_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    companionFNeg R = ∑' n : ℕ, (X : R⟦X⟧) ^ ((n + 1) ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1 := rfl

/-- Ramanujan's fifth-order mock theta function
`f_0(q) = \sum_{n=0}^{\infty} \frac{q^{n^2}}{(-q)_n}`. -/
@[expose]
noncomputable def mockThetaF0 (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (n ^ 2) * invOfUnit (QAnalogue.qPochhammer (-X) X n) 1

lemma mockThetaF0_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaF0 R =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (n ^ 2) * invOfUnit (QAnalogue.qPochhammer (-X) X n) 1 := rfl

/-- Ramanujan's fifth-order mock theta function
`F_1(q) = \sum_{n=0}^{\infty} \frac{q^{2n^2 + 2n}}{(q; q^2)_{n+1}}`. -/
@[expose]
noncomputable def mockThetaCapF1 (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2 + 2 * n) *
    invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (n + 1)) 1

lemma mockThetaCapF1_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaCapF1 R = ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2 + 2 * n) *
      invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (n + 1)) 1 := rfl

/-- Sign-inverted fifth-order mock theta function
`F_1(-q) = \sum_{n=0}^{\infty} \frac{q^{2n^2 + 2n}}{(-q; q^2)_{n+1}}`. -/
@[expose]
noncomputable def mockThetaCapF1Neg (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2 + 2 * n) *
    invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1

lemma mockThetaCapF1Neg_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaCapF1Neg R = ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2 + 2 * n) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1 := rfl

/-- The $q$-series tail `G_n(q) = \sum_{i=n+1}^{\infty} \frac{q^i}{1 + q^i}`. -/
@[expose]
noncomputable def qSeriesTailG (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) : R⟦X⟧ :=
  ∑' i : ℕ, (X : R⟦X⟧) ^ (n + 1 + i) * invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1 + i)) 1

lemma qSeriesTailG_def (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    qSeriesTailG R n =
      ∑' i : ℕ, (X : R⟦X⟧) ^ (n + 1 + i) * invOfUnit (1 + (X : R⟦X⟧) ^ (n + 1 + i)) 1 := rfl

/-- The $q$-harmonic number `H_n(q) = \sum_{i=1}^{n} \frac{q^i}{1 - q^i}`.
-/
@[expose]
noncomputable def qHarmonicH (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  ∑ i ∈ Finset.range n, (X : R⟦X⟧) ^ (i + 1) * invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1

lemma qHarmonicH_def (R : Type*) [CommRing R] (n : ℕ) :
    qHarmonicH R n =
      ∑ i ∈ Finset.range n, (X : R⟦X⟧) ^ (i + 1) * invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1 := rfl

@[simp]
lemma qHarmonicH_zero (R : Type*) [CommRing R] : qHarmonicH R 0 = 0 := by
  simp [qHarmonicH_def]

lemma qHarmonicH_succ (R : Type*) [CommRing R] (n : ℕ) :
    qHarmonicH R (n + 1) =
      qHarmonicH R n + (X : R⟦X⟧) ^ (n + 1) * invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 :=
  Finset.sum_range_succ _ n

private lemma rescale_neg_one_invOfUnit {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    rescale (-1 : R) (invOfUnit f 1) = invOfUnit (rescale (-1 : R) f) 1 := by
  have hf' : PowerSeries.constantCoeff (rescale (-1 : R) f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp [hf]
  have hu : IsUnit (rescale (-1 : R) f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hf']; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [← map_mul, PowerSeries.mul_invOfUnit f 1 hf, map_one,
    PowerSeries.mul_invOfUnit (rescale (-1 : R) f) 1 hf']

private lemma rescale_neg_one_qPochhammer_odd {R : Type*} [CommRing R] (m : ℕ) :
    rescale (-1 : R) (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
      QAnalogue.qPochhammer (-X) (X ^ 2) m := by
  rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_sub, map_one, map_mul, map_pow, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
  simp only [map_neg, map_one, neg_mul, one_mul, neg_pow_two, one_pow, sub_neg_eq_add]

private lemma rescale_C_qs {R : Type*} [CommRing R] (r a : R) :
    rescale r (C a) = C a := by
  ext d; cases d <;> simp [PowerSeries.coeff_rescale]

/-- Rescaling identity `F(-q) = \mathrm{rescale}(-1)(F(q))`. -/
theorem rescale_neg_one_companionF (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rescale (-1 : R) (companionF R) = companionFNeg R := by
  rw [companionF_def, companionFNeg_def]
  have hdf : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ ((-1 : R) ^ (m + 1)) •
      ((X : R⟦X⟧) ^ ((m + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (m + 1)) 1) :=
    fun d ↦ ⟨d, fun m hm ↦ dvd_smul_of_dvd_qs
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _)⟩
  have hdf' : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣
      (X : R⟦X⟧) ^ ((m + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (m + 1)) 1 :=
    fun d ↦ ⟨d, fun m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩
  have hs : Summable fun n : ℕ ↦ ((-1 : R) ^ (n + 1)) •
      ((X : R⟦X⟧) ^ ((n + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (n + 1)) 1) :=
    summable_of_X_pow_dvd_qs hdf
  have hs' : Summable fun n : ℕ ↦ (X : R⟦X⟧) ^ ((n + 1) ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1 :=
    summable_of_X_pow_dvd_qs hdf'
  refine hasSum_unique_of_X_pow_dvd
    ((hasSum_rescale_of_X_pow_dvd (-1 : R) hs.hasSum hdf).congr_fun fun n ↦ ?_)
    hs'.hasSum hdf'
  rw [PowerSeries.smul_eq_C_mul, map_mul, rescale_C_qs, map_mul,
    map_pow _ (X : R⟦X⟧) ((n + 1) ^ 2),
    PowerSeries.rescale_X (-1 : R), rescale_neg_one_invOfUnit
      (cc_qPochhammer_of_cc_zero (by simp : PowerSeries.constantCoeff (X : R⟦X⟧) = 0) _),
    rescale_neg_one_qPochhammer_odd, mul_pow]
  calc (X : R⟦X⟧) ^ (n + 1) ^ 2 *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1
      = (PowerSeries.C ((-1 : R) ^ ((n + 1) * (n + 2)))) *
          ((X : R⟦X⟧) ^ (n + 1) ^ 2 *
            invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1) := by
          have hev : Even ((n + 1) * (n + 2)) := Nat.even_mul_succ_self (n + 1)
          rw [hev.neg_one_pow, map_one, one_mul]
    _ = _ := by
          rw [show (n + 1) * (n + 2) = n + 1 + (n + 1) ^ 2 by ring,
            pow_add, map_mul, map_pow, map_pow]
          ring

/-- Rescaling identity `F_1(-q) = \mathrm{rescale}(-1)(F_1(q))`. -/
theorem rescale_neg_one_mockThetaCapF1 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rescale (-1 : R) (mockThetaCapF1 R) = mockThetaCapF1Neg R := by
  rw [mockThetaCapF1_def, mockThetaCapF1Neg_def]
  have hdf : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣
      (X : R⟦X⟧) ^ (2 * m ^ 2 + 2 * m) *
        invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (m + 1)) 1 :=
    fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩
  have hdf' : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣
      (X : R⟦X⟧) ^ (2 * m ^ 2 + 2 * m) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (m + 1)) 1 :=
    fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩
  have hs : Summable fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * n ^ 2 + 2 * n) *
      invOfUnit (QAnalogue.qPochhammer X (X ^ 2) (n + 1)) 1 :=
    summable_of_X_pow_dvd_qs hdf
  have hs' : Summable fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * n ^ 2 + 2 * n) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (n + 1)) 1 :=
    summable_of_X_pow_dvd_qs hdf'
  refine hasSum_unique_of_X_pow_dvd
    ((hasSum_rescale_of_X_pow_dvd (-1 : R) hs.hasSum hdf).congr_fun fun n ↦ ?_)
    hs'.hasSum hdf'
  rw [map_mul, map_pow, PowerSeries.rescale_X (-1 : R), rescale_neg_one_invOfUnit
    (cc_qPochhammer_of_cc_zero (by simp : PowerSeries.constantCoeff (X : R⟦X⟧) = 0) _),
    rescale_neg_one_qPochhammer_odd, mul_pow, ← map_pow]
  have hev : Even (2 * n ^ 2 + 2 * n) := ⟨n ^ 2 + n, by ring⟩
  rw [hev.neg_one_pow, map_one, one_mul]

/-- Remark 5 finite $q$-harmonic binomial identity:
`H_n(q) = \sum_{i=1}^{n} \frac{(-1)^{i-1}}{1 - q^i} q^{i(i+1)/2} \binom{n}{i}_q`. -/
theorem qHarmonicH_eq_sum_qBinom (R : Type*) [CommRing R] (n : ℕ) :
    qHarmonicH R n =
      ∑ i ∈ Finset.range n, ((-1 : R) ^ i) •
        ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) * QAnalogue.qBinom (X : R⟦X⟧) n (i + 1) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qHarmonicH_succ, ih, Finset.sum_range_succ]
    have hstep : ∀ i ∈ Finset.range n,
        ((-1 : R) ^ i) • ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          QAnalogue.qBinom (X : R⟦X⟧) n (i + 1) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) +
        ((-1 : R) ^ i) • ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) =
        ((-1 : R) ^ i) • ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) := by
      intro i _
      rw [← smul_add, QAnalogue.qBinom_succ_succ']
      congr 1; ring
    have hsplit : ∑ i ∈ Finset.range n,
        ((-1 : R) ^ i) • ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) =
        qHarmonicH R n + ∑ i ∈ Finset.range n,
          ((-1 : R) ^ i) • ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
            ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
            invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) := by
      rw [ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ (hstep i hi).symm
    rw [hsplit, ih, add_assoc]
    congr 1
    have htop_eq :
        ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ ((n + 1) * (n + 2) / 2) *
          QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (n + 1) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1) =
        ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ ((n + 1) * (n + 2) / 2) *
          ((X : R⟦X⟧) ^ (n - n) * QAnalogue.qBinom (X : R⟦X⟧) n n) *
          invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1) := by
      simp
    rw [htop_eq, ← Finset.sum_range_succ (fun i ↦ ((-1 : R) ^ i) •
      ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
        ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
        invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1)) n]
    have hrel : ∀ i ∈ Finset.range (n + 1),
        (1 - (X : R⟦X⟧) ^ (n + 1)) *
          ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
            ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
            invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) =
        (X : R⟦X⟧) ^ (n + 1) * ((X : R⟦X⟧) ^ ((i + 1) * i / 2) *
          QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1)) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hqb : (1 - (X : R⟦X⟧) ^ (n + 1)) * QAnalogue.qBinom (X : R⟦X⟧) n i =
          (1 - (X : R⟦X⟧) ^ (i + 1)) * QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1) := by
        have h1 := congrArg ((1 - (X : R⟦X⟧)) * ·)
          (QAnalogue.qBinom_succ_mul_qInt (X : R⟦X⟧) n i)
        rw [← mul_assoc (1 - (X : R⟦X⟧)), mul_comm (1 - (X : R⟦X⟧)) (QAnalogue.qBinom _ _ _),
          mul_assoc (QAnalogue.qBinom _ _ _), QAnalogue.one_sub_mul_qInt, mul_comm,
          ← mul_assoc (1 - (X : R⟦X⟧)), QAnalogue.one_sub_mul_qInt] at h1
        exact h1.symm
      have hexp : (i + 1) * (i + 2) / 2 + (n - i) = (n + 1) + (i + 1) * i / 2 := by
        have ht1 := two_mul_tri_qs (i + 1)
        have ht2 := two_mul_tri_qs i
        have hcomm : (i + 1) * i = i * (i + 1) := Nat.mul_comm _ _
        have hassoc : (i + 1) * (i + 1 + 1) = (i + 1) * (i + 2) := by ring
        have hlin : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
        omega
      calc (1 - (X : R⟦X⟧) ^ (n + 1)) *
            ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
              ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
              invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1)
          = (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2 + (n - i)) *
              ((1 - (X : R⟦X⟧) ^ (n + 1)) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
              invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1 := by
              rw [pow_add]; ring
        _ = (X : R⟦X⟧) ^ ((n + 1) + (i + 1) * i / 2) *
              ((1 - (X : R⟦X⟧) ^ (i + 1)) *
                invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1) *
              QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1) := by
              rw [hexp, hqb]; ring
        _ = _ := by
              rw [PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one, pow_add]; ring
    have hvan : ∑ i ∈ Finset.range (n + 1), ((-1 : R) ^ i) •
        ((X : R⟦X⟧) ^ ((i + 1) * i / 2) * QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1)) = 1 := by
      have hp := QAnalogue.prod_one_add_mul_pow (X : R⟦X⟧) (-1 : R⟦X⟧) (n + 1)
      have hzero : ∏ i ∈ Finset.range (n + 1), (1 + (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp)
      rw [hzero, Finset.sum_range_succ'] at hp
      simp only [QAnalogue.qBinom_zero_right, Nat.zero_sub, Nat.zero_mul, Nat.zero_div,
        pow_zero, mul_one, Nat.add_sub_cancel] at hp
      have hterm : ∀ i ∈ Finset.range (n + 1),
          QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1) *
            (X : R⟦X⟧) ^ ((i + 1) * i / 2) * (-1 : R⟦X⟧) ^ (i + 1) =
          -(((-1 : R) ^ i) • ((X : R⟦X⟧) ^ ((i + 1) * i / 2) *
            QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1))) := by
        intro i _
        rw [pow_succ, PowerSeries.smul_eq_C_mul]
        simp only [map_pow, map_neg, map_one]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_comm, ← sub_eq_add_neg] at hp
      exact (sub_eq_zero.mp hp.symm).symm
    have hu : IsUnit (1 - (X : R⟦X⟧) ^ (n + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    refine hu.mul_left_cancel ?_
    rw [Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (1 - (X : R⟦X⟧) ^ (n + 1)) * (((-1 : R) ^ i) •
          ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
            ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
            invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1)) =
        (X : R⟦X⟧) ^ (n + 1) := by
      calc ∑ i ∈ Finset.range (n + 1),
            (1 - (X : R⟦X⟧) ^ (n + 1)) * (((-1 : R) ^ i) •
              ((X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
                ((X : R⟦X⟧) ^ (n - i) * QAnalogue.qBinom (X : R⟦X⟧) n i) *
                invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1))
          = (X : R⟦X⟧) ^ (n + 1) * ∑ i ∈ Finset.range (n + 1), ((-1 : R) ^ i) •
              ((X : R⟦X⟧) ^ ((i + 1) * i / 2) *
                QAnalogue.qBinom (X : R⟦X⟧) (n + 1) (i + 1)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [mul_smul_comm, hrel i hi, mul_smul_comm]
        _ = (X : R⟦X⟧) ^ (n + 1) := by rw [hvan, mul_one]
    calc (1 - (X : R⟦X⟧) ^ (n + 1)) *
          ((X : R⟦X⟧) ^ (n + 1) * invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1)
        = ((1 - (X : R⟦X⟧) ^ (n + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1) *
            (X : R⟦X⟧) ^ (n + 1) := by ring
      _ = (X : R⟦X⟧) ^ (n + 1) := by
            rw [PowerSeries.mul_invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 (by simp), one_mul]
      _ = _ := hsum.symm

section TelescopingAndGupta

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Master telescoping summation `\sum_{k=0}^{\infty} w_k / (a; q)_{k+1} = 1` in `R⟦X⟧` whenever
`w_0 = 1`, `w_{k+1} = -a q^k w_k`, and `X^{d+1} ∣ w_k` for large `k`. -/
theorem hasSum_telescoping_qPochhammer {a q : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (w : ℕ → R⟦X⟧) (hw0 : w 0 = 1) (hwsucc : ∀ k, w (k + 1) = -(a * q ^ k) * w k)
    (hdvd : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ w k) :
    HasSum (fun k : ℕ ↦ w k * invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1) 1 := by
  let T : ℕ → R⟦X⟧ := fun k ↦ w k * invOfUnit (QAnalogue.qPochhammer a q k) 1
  have hdiff : ∀ k : ℕ, T k - T (k + 1) =
      w k * invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1 := by
    intro k
    have hcc0 := cc_qPochhammer_of_cc_zero (q := q) ha k
    have hcc1 := cc_qPochhammer_of_cc_zero (q := q) ha (k + 1)
    have hu : IsUnit (QAnalogue.qPochhammer a q (k + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc1]; exact isUnit_one
    refine hu.mul_left_cancel ?_
    rw [mul_sub, show QAnalogue.qPochhammer a q (k + 1) * T k =
        (QAnalogue.qPochhammer a q k * invOfUnit (QAnalogue.qPochhammer a q k) 1) *
          (w k * (1 - a * q ^ k)) by
          dsimp only [T]; rw [QAnalogue.qPochhammer_succ_right]; ring,
      PowerSeries.mul_invOfUnit (QAnalogue.qPochhammer a q k) 1 hcc0, one_mul,
      show QAnalogue.qPochhammer a q (k + 1) * T (k + 1) =
        (QAnalogue.qPochhammer a q (k + 1) * invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1) *
          w (k + 1) by dsimp only [T]; ring,
      PowerSeries.mul_invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1 hcc1, one_mul, hwsucc k,
      show QAnalogue.qPochhammer a q (k + 1) *
          (w k * invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1) =
        (QAnalogue.qPochhammer a q (k + 1) * invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1) *
          w k by ring,
      PowerSeries.mul_invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1 hcc1, one_mul]
    ring
  choose B hB using hdvd
  refine hasSum_of_X_pow_dvd_qs B (fun d k hk ↦ dvd_mul_of_dvd_left (hB d k hk) _) fun d ↦ ?_
  have htel : ∑ k ∈ Finset.range (B d),
      w k * invOfUnit (QAnalogue.qPochhammer a q (k + 1)) 1 = T 0 - T (B d) := by
    simp_rw [← hdiff]
    exact Finset.sum_range_sub' T (B d)
  rw [htel, map_sub]
  have hT0 : T 0 = 1 := by simp [T, hw0, invOfUnit_one_qs]
  have hTB : PowerSeries.coeff d (T (B d)) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (hB d (B d) le_rfl) _) d (Nat.lt_succ_self d)
  rw [hT0, hTB, sub_zero]

/-- Telescoping summation `\sum_{k=0}^{\infty} \frac{z^k q^{k(k+1)/2}}{(-zq; q)_{k+1}} = 1`
in `R⟦X⟧`. -/
theorem hasSum_qPochhammer_neg_mul_pow_tri (z : R⟦X⟧) :
    HasSum (fun k : ℕ ↦ z ^ k * (X : R⟦X⟧) ^ (k * (k + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-z * X) X (k + 1)) 1) 1 := by
  refine hasSum_telescoping_qPochhammer (by simp)
    (fun k ↦ z ^ k * (X : R⟦X⟧) ^ (k * (k + 1) / 2)) (by simp) (fun k ↦ ?_)
    (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by have := le_tri_qs k; omega)) _⟩)
  have hexp : k + 1 + k * (k + 1) / 2 = (k + 1) * (k + 2) / 2 := by
    have h1 := two_mul_tri_qs k
    have h2 := two_mul_tri_qs (k + 1)
    have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    have h4 : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := by ring
    omega
  calc z ^ (k + 1) * (X : R⟦X⟧) ^ ((k + 1) * (k + 2) / 2)
      = z * (X : R⟦X⟧) ^ (k + 1) * (z ^ k * (X : R⟦X⟧) ^ (k * (k + 1) / 2)) := by
          rw [← hexp, pow_add, pow_succ]; ring
    _ = -(-z * X * (X : R⟦X⟧) ^ k) * (z ^ k * (X : R⟦X⟧) ^ (k * (k + 1) / 2)) := by
          rw [pow_succ]; ring

variable [T2Space R]

/-- Eq. (3.6) in `R⟦X⟧`:
`\sum_{n=0}^{\infty} \frac{z^n q^{n(n-1)/2}}{(-zq; q)_n} = 1 + z` for any `z : R⟦X⟧`. -/
theorem hasSum_qPochhammer_neg_mul_left_mul_pow_tri (z : R⟦X⟧) :
    HasSum (fun n : ℕ ↦ z ^ n * (X : R⟦X⟧) ^ (n * (n - 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-z * X) X n) 1) (1 + z) := by
  have hbase := hasSum_mul_left_of_X_pow_dvd z (hasSum_qPochhammer_neg_mul_pow_tri z)
    fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_qs k; omega)) _) _⟩
  rw [mul_one] at hbase
  refine hasSum_of_X_pow_dvd_qs (· + 2) (fun d n hn ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
      have h1 := two_mul_tri_pred_qs n
      have hnm1 : d + 1 ≤ n - 1 := by omega
      have h2 : (d + 1) * (d + 2) ≤ n * (n - 1) := by nlinarith
      nlinarith)) _) _) fun d ↦ ?_
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.zero_sub, Nat.zero_mul, Nat.zero_div, QAnalogue.qPochhammer_zero,
    invOfUnit_one_qs, mul_one]
  refine coeff_eq_of_X_pow_dvd_sub_qs ?_
  rw [add_comm _ (1 : R⟦X⟧), add_sub_add_left_eq_sub]
  have htr := X_pow_dvd_sum_sub_qs (d := d) (B := d + 1) hbase fun k hk ↦ dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
      have := le_tri_qs k; omega)) _) _) _
  convert htr using 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, pow_succ']; ring

end TelescopingAndGupta

section TelescopingAndGuptaExplicitR

/-- Odd-base telescoping summation `\sum_{k=0}^{\infty} \frac{q^{k^2}}{(-q; q^2)_{k+1}} = 1`
in `R⟦X⟧`. -/
theorem hasSum_qPochhammer_neg_odd_sq (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) 1 := by
  refine hasSum_telescoping_qPochhammer (by simp) (fun k ↦ (X : R⟦X⟧) ^ (k ^ 2))
    (by simp) (fun k ↦ ?_) (fun d ↦ ⟨d + 1, fun k hk ↦ pow_dvd_pow _ (by nlinarith)⟩)
  rw [← pow_mul]
  simp only [neg_mul, neg_neg]
  rw [← pow_succ', ← pow_add, show 2 * k + 1 + k ^ 2 = (k + 1) ^ 2 by ring]

/-- Odd-base fiber summation
`\sum_{k=0}^{\infty} \frac{q^{k^2}(1 - q^{2k+1})}{(-q; q^2)_{k+1}} = 1 - F(-q)` in `R⟦X⟧`. -/
theorem hasSum_qPochhammer_neg_odd_sub_one_sub (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k ^ 2) * (1 - (X : R⟦X⟧) ^ (2 * k + 1)) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)
      (1 - companionFNeg R) := by
  have h1 := hasSum_qPochhammer_neg_odd_sq R
  have hdf2 : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣
      (X : R⟦X⟧) ^ ((k + 1) ^ 2) * invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1 :=
    fun d ↦ ⟨d, fun k hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩
  have h2 : HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ ((k + 1) ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) (companionFNeg R) := by
    rw [companionFNeg_def]
    exact (summable_of_X_pow_dvd_qs hdf2).hasSum
  refine (hasSum_sub_of_X_pow_dvd h1 h2
    (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩)
    hdf2).congr_fun fun k ↦ ?_
  rw [mul_sub, mul_one, sub_mul, ← pow_add, show k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 by ring]

end TelescopingAndGuptaExplicitR

section TelescopingAndGupta2

variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Formal $q$-binomial theorem in `R⟦X⟧`: for any `a q z : R⟦X⟧` with
`PowerSeries.constantCoeff q = 0` and `PowerSeries.constantCoeff z = 0`,
`\sum_{k=0}^{\infty} \frac{(a; q)_k}{(q; q)_k} z^k = \frac{(az; q)_\infty}{(z; q)_\infty}`. -/
theorem hasSum_qBinom_series (a : R⟦X⟧) {q z : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (hz : PowerSeries.constantCoeff z = 0) :
    HasSum (fun k : ℕ ↦ QAnalogue.qPochhammer a q k *
        invOfUnit (QAnalogue.qPochhammer q q k) 1 * z ^ k)
      ((∏' k : ℕ, (1 - (a * z) * q ^ k)) *
        invOfUnit (∏' k : ℕ, (1 - z * q ^ k)) 1) := by
  let term : R⟦X⟧ → R⟦X⟧ → ℕ → R⟦X⟧ := fun u w k ↦
    QAnalogue.qPochhammer u q k * invOfUnit (QAnalogue.qPochhammer q q k) 1 * w ^ k
  let F : R⟦X⟧ → R⟦X⟧ → R⟦X⟧ := fun u w ↦ ∑' k : ℕ, term u w k
  have hF_sum : ∀ (u w : R⟦X⟧), PowerSeries.constantCoeff w = 0 →
      HasSum (term u w) (F u w) := by
    intro u w hw
    exact (summable_of_X_pow_dvd_qs fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ hk).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hw) k)) _⟩).hasSum
  have hstep1 : ∀ (u w : R⟦X⟧), PowerSeries.constantCoeff w = 0 →
      F u w - F u (q * w) = (1 - u) * w * F (u * q) w := by
    intro u w hw
    have hwq : PowerSeries.constantCoeff (q * w) = 0 := by simp [hq]
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_qs ?_
    have hd1 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 2) (hF_sum u w hw) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hw) k)) _
    have hd2 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 2) (hF_sum u (q * w) hwq) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hwq) k)) _
    have hd3 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 1) (hF_sum (u * q) w hw) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ hk).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hw) k)) _
    have hfin : (∑ k ∈ Finset.range (d + 2), term u w k) -
          (∑ k ∈ Finset.range (d + 2), term u (q * w) k) =
        (1 - u) * w * ∑ k ∈ Finset.range (d + 1), term (u * q) w k := by
      rw [Finset.sum_range_succ' (fun k ↦ term u w k),
        Finset.sum_range_succ' (fun k ↦ term u (q * w) k), Finset.mul_sum]
      simp only [term, QAnalogue.qPochhammer_zero, pow_zero, invOfUnit_one_qs, mul_one]
      rw [add_sub_add_comm, sub_self, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcc_k : PowerSeries.constantCoeff (QAnalogue.qPochhammer q q k) = 1 :=
        cc_qPochhammer_of_cc_zero hq k
      have hcc_1 : PowerSeries.constantCoeff (1 - q ^ (k + 1)) = 1 := by simp [hq]
      have hpoch_q : QAnalogue.qPochhammer q q (k + 1) =
          QAnalogue.qPochhammer q q k * (1 - q ^ (k + 1)) := by
        rw [QAnalogue.qPochhammer_succ_right, pow_succ']
      rw [QAnalogue.qPochhammer_succ_left, hpoch_q, ← invOfUnit_mul_invOfUnit_qs hcc_k hcc_1]
      have hexp : w ^ (k + 1) - (q * w) ^ (k + 1) = w * (1 - q ^ (k + 1)) * w ^ k := by
        rw [mul_pow, pow_succ']; ring
      calc (1 - u) * QAnalogue.qPochhammer (u * q) q k *
            (invOfUnit (QAnalogue.qPochhammer q q k) 1 *
              invOfUnit (1 - q ^ (k + 1)) 1) * w ^ (k + 1) -
          (1 - u) * QAnalogue.qPochhammer (u * q) q k *
            (invOfUnit (QAnalogue.qPochhammer q q k) 1 *
              invOfUnit (1 - q ^ (k + 1)) 1) * (q * w) ^ (k + 1)
          = (1 - u) * QAnalogue.qPochhammer (u * q) q k *
              invOfUnit (QAnalogue.qPochhammer q q k) 1 *
              invOfUnit (1 - q ^ (k + 1)) 1 * (w ^ (k + 1) - (q * w) ^ (k + 1)) := by ring
        _ = (1 - u) * w *
              (QAnalogue.qPochhammer (u * q) q k *
                invOfUnit (QAnalogue.qPochhammer q q k) 1 * w ^ k) *
              ((1 - q ^ (k + 1)) * invOfUnit (1 - q ^ (k + 1)) 1) := by
              rw [hexp]; ring
        _ = _ := by rw [PowerSeries.mul_invOfUnit (1 - q ^ (k + 1)) 1 hcc_1, mul_one]
    have hcomb : F u w - F u (q * w) - (1 - u) * w * F (u * q) w =
        -((∑ k ∈ Finset.range (d + 2), term u w k) - F u w) +
          ((∑ k ∈ Finset.range (d + 2), term u (q * w) k) - F u (q * w)) +
          (1 - u) * w * ((∑ k ∈ Finset.range (d + 1), term (u * q) w k) - F (u * q) w) := by
      rw [mul_sub, ← hfin]; ring
    rw [hcomb]
    exact dvd_add (dvd_add (dvd_neg.mpr hd1) hd2) (dvd_mul_of_dvd_right hd3 _)
  have hstep2 : ∀ (u w : R⟦X⟧), PowerSeries.constantCoeff w = 0 →
      F u w - F (u * q) w = -u * w * F (u * q) w := by
    intro u w hw
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_qs ?_
    have hd1 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 2) (hF_sum u w hw) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hw) k)) _
    have hd2 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 2) (hF_sum (u * q) w hw) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hw) k)) _
    have hd3 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 1) (hF_sum (u * q) w hw) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow _ hk).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hw) k)) _
    have hfin : (∑ k ∈ Finset.range (d + 2), term u w k) -
          (∑ k ∈ Finset.range (d + 2), term (u * q) w k) =
        -u * w * ∑ k ∈ Finset.range (d + 1), term (u * q) w k := by
      rw [Finset.sum_range_succ' (fun k ↦ term u w k),
        Finset.sum_range_succ' (fun k ↦ term (u * q) w k), Finset.mul_sum]
      simp only [term, QAnalogue.qPochhammer_zero, pow_zero, invOfUnit_one_qs, mul_one]
      rw [add_sub_add_comm, sub_self, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcc_k : PowerSeries.constantCoeff (QAnalogue.qPochhammer q q k) = 1 :=
        cc_qPochhammer_of_cc_zero hq k
      have hcc_1 : PowerSeries.constantCoeff (1 - q ^ (k + 1)) = 1 := by simp [hq]
      have hpoch_q : QAnalogue.qPochhammer q q (k + 1) =
          QAnalogue.qPochhammer q q k * (1 - q ^ (k + 1)) := by
        rw [QAnalogue.qPochhammer_succ_right, pow_succ']
      have hdiff : QAnalogue.qPochhammer u q (k + 1) - QAnalogue.qPochhammer (u * q) q (k + 1) =
          -u * (1 - q ^ (k + 1)) * QAnalogue.qPochhammer (u * q) q k := by
        rw [QAnalogue.qPochhammer_succ_left, QAnalogue.qPochhammer_succ_right, pow_succ']; ring
      rw [← sub_mul, ← sub_mul, hdiff, hpoch_q, ← invOfUnit_mul_invOfUnit_qs hcc_k hcc_1]
      calc -u * (1 - q ^ (k + 1)) * QAnalogue.qPochhammer (u * q) q k *
            (invOfUnit (QAnalogue.qPochhammer q q k) 1 *
              invOfUnit (1 - q ^ (k + 1)) 1) * w ^ (k + 1)
          = -u * w *
              (QAnalogue.qPochhammer (u * q) q k *
                invOfUnit (QAnalogue.qPochhammer q q k) 1 * w ^ k) *
              ((1 - q ^ (k + 1)) * invOfUnit (1 - q ^ (k + 1)) 1) := by
              rw [pow_succ']; ring
        _ = _ := by rw [PowerSeries.mul_invOfUnit (1 - q ^ (k + 1)) 1 hcc_1, mul_one]
    have hcomb : F u w - F (u * q) w - (-u * w * F (u * q) w) =
        -((∑ k ∈ Finset.range (d + 2), term u w k) - F u w) +
          ((∑ k ∈ Finset.range (d + 2), term (u * q) w k) - F (u * q) w) +
          (-u * w) * ((∑ k ∈ Finset.range (d + 1), term (u * q) w k) - F (u * q) w) := by
      rw [mul_sub, ← hfin]; ring
    rw [hcomb]
    exact dvd_add (dvd_add (dvd_neg.mpr hd1) hd2) (dvd_mul_of_dvd_right hd3 _)
  have hqdiff : ∀ (u w : R⟦X⟧), PowerSeries.constantCoeff w = 0 →
      (1 - w) * F u w = (1 - u * w) * F u (q * w) := by
    intro u w hw
    have h1 := hstep1 u w hw
    have h2 := hstep2 u w hw
    have h3 : F u w = (1 - u * w) * F (u * q) w := by
      rw [sub_eq_iff_eq_add] at h2; rw [h2]; ring
    have h4 : (1 - u * w) * (F u w - F u (q * w)) = (1 - u) * w * F u w := by
      calc (1 - u * w) * (F u w - F u (q * w))
          = (1 - u * w) * ((1 - u) * w * F (u * q) w) := by rw [h1]
        _ = (1 - u) * w * ((1 - u * w) * F (u * q) w) := by ring
        _ = (1 - u) * w * F u w := by rw [← h3]
    calc (1 - w) * F u w
        = (1 - u * w) * F u w - (1 - u) * w * F u w := by ring
      _ = (1 - u * w) * F u w - (1 - u * w) * (F u w - F u (q * w)) := by rw [h4]
      _ = (1 - u * w) * F u (q * w) := by ring
  have hiter : ∀ N : ℕ,
      QAnalogue.qPochhammer z q N * F a z =
        QAnalogue.qPochhammer (a * z) q N * F a (q ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hccN : PowerSeries.constantCoeff (q ^ N * z) = 0 := by simp [hz]
      have hpow : q * (q ^ N * z) = q ^ (N + 1) * z := by rw [pow_succ']; ring
      calc QAnalogue.qPochhammer z q (N + 1) * F a z
          = (1 - z * q ^ N) * (QAnalogue.qPochhammer z q N * F a z) := by
              rw [QAnalogue.qPochhammer_succ_right]; ring
        _ = QAnalogue.qPochhammer (a * z) q N * ((1 - q ^ N * z) * F a (q ^ N * z)) := by
              rw [ih]; ring
        _ = QAnalogue.qPochhammer (a * z) q N *
              ((1 - a * (q ^ N * z)) * F a (q * (q ^ N * z))) := by
              rw [hqdiff a (q ^ N * z) hccN]
        _ = QAnalogue.qPochhammer (a * z) q (N + 1) * F a (q ^ (N + 1) * z) := by
              rw [QAnalogue.qPochhammer_succ_right, hpow]; ring
  have hprod_eq : (∏' k : ℕ, (1 - z * q ^ k)) * F a z = ∏' k : ℕ, (1 - (a * z) * q ^ k) := by
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_qs ?_
    set N := d + 1
    have hd1 : (X : R⟦X⟧) ^ (d + 1) ∣
        ((∏' k : ℕ, (1 - z * q ^ k)) - QAnalogue.qPochhammer z q N) * F a z :=
      dvd_mul_of_dvd_left (dvd_neg.mp (by
        simpa using X_pow_dvd_qPochhammer_sub_tprod hz hq (d := d) (n := N) le_rfl)) _
    have hd2 : (X : R⟦X⟧) ^ (d + 1) ∣
        QAnalogue.qPochhammer (a * z) q N * (F a (q ^ N * z) - 1) := by
      refine dvd_mul_of_dvd_right ?_ _
      have hccN : PowerSeries.constantCoeff (q ^ N * z) = 0 := by simp [hz]
      have hsumN := hF_sum a (q ^ N * z) hccN
      have htrunc := X_pow_dvd_sum_sub_qs (d := d) (B := 1) hsumN fun k hk ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hqN : (X : R⟦X⟧) ^ (d + 1) ∣ q ^ N * z :=
          dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hq) N) _
        have hpow_z : (q ^ N * z) ^ (1 + j) = (q ^ N * z) * (q ^ N * z) ^ j := by
          rw [pow_add, pow_one]
        dsimp only [term]
        rw [hpow_z]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqN _) _
      rw [Finset.sum_range_one] at htrunc
      simp only [term, QAnalogue.qPochhammer_zero, pow_zero, invOfUnit_one_qs, mul_one] at htrunc
      exact dvd_neg.mp (by simpa using htrunc)
    have hd3 : (X : R⟦X⟧) ^ (d + 1) ∣
        QAnalogue.qPochhammer (a * z) q N - ∏' k : ℕ, (1 - (a * z) * q ^ k) :=
      X_pow_dvd_qPochhammer_sub_tprod (by simp [hz]) hq (d := d) (n := N) le_rfl
    have hcomb : (∏' k : ℕ, (1 - z * q ^ k)) * F a z - ∏' k : ℕ, (1 - (a * z) * q ^ k) =
        ((∏' k : ℕ, (1 - z * q ^ k)) - QAnalogue.qPochhammer z q N) * F a z +
          QAnalogue.qPochhammer (a * z) q N * (F a (q ^ N * z) - 1) +
          (QAnalogue.qPochhammer (a * z) q N - ∏' k : ℕ, (1 - (a * z) * q ^ k)) := by
      have hi := hiter N
      calc (∏' k : ℕ, (1 - z * q ^ k)) * F a z - ∏' k : ℕ, (1 - (a * z) * q ^ k)
          = ((∏' k : ℕ, (1 - z * q ^ k)) - QAnalogue.qPochhammer z q N) * F a z +
              QAnalogue.qPochhammer z q N * F a z - ∏' k : ℕ, (1 - (a * z) * q ^ k) := by ring
        _ = ((∏' k : ℕ, (1 - z * q ^ k)) - QAnalogue.qPochhammer z q N) * F a z +
              QAnalogue.qPochhammer (a * z) q N * F a (q ^ N * z) -
              ∏' k : ℕ, (1 - (a * z) * q ^ k) := by rw [hi]
        _ = _ := by ring
    rw [hcomb]
    exact dvd_add (dvd_add hd1 hd2) hd3
  have hcc_denom : PowerSeries.constantCoeff (∏' k : ℕ, (1 - z * q ^ k)) = 1 := by
    rw [PowerSeries.constantCoeff_tprod_one_sub_mul_pow z hq]; simp [hz]
  have heq : F a z = (∏' k : ℕ, (1 - (a * z) * q ^ k)) *
      invOfUnit (∏' k : ℕ, (1 - z * q ^ k)) 1 := by
    rw [← hprod_eq, mul_comm (∏' k : ℕ, (1 - z * q ^ k)) (F a z), mul_assoc,
      PowerSeries.mul_invOfUnit (∏' k : ℕ, (1 - z * q ^ k)) 1 hcc_denom, mul_one]
  rw [← heq]
  exact hF_sum a z hz

/-- Gupta's sum-of-tails identity (Eq. (3.7), Gupta 2021 Eq. 1.15) in `R⟦X⟧`:
for any `c : R` and `t : R⟦X⟧` with `PowerSeries.constantCoeff t = 0`,
`\sum_{n=0}^{\infty} c^n ((t; X)_n - (t; X)_\infty) =
(t; X)_\infty \sum_{n=1}^{\infty} \frac{t^n}{(X; X)_n (1 - c X^n)}`. -/
theorem hasSum_qPochhammer_sub_tprod (c : R) {t : R⟦X⟧}
    (ht : PowerSeries.constantCoeff t = 0) :
    HasSum (fun n : ℕ ↦ (c ^ n) •
        (QAnalogue.qPochhammer t X n - ∏' k : ℕ, (1 - t * (X : R⟦X⟧) ^ k)))
      ((∏' k : ℕ, (1 - t * (X : R⟦X⟧) ^ k)) *
        ∑' m : ℕ, t ^ (m + 1) *
          invOfUnit (QAnalogue.qPochhammer X X (m + 1) *
            (1 - C c * (X : R⟦X⟧) ^ (m + 1))) 1) := by
  set Pinf : R⟦X⟧ := ∏' k : ℕ, (1 - t * (X : R⟦X⟧) ^ k)
  set S : R⟦X⟧ := ∑' m : ℕ, t ^ (m + 1) *
    invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 - C c * (X : R⟦X⟧) ^ (m + 1))) 1
  have hS : HasSum (fun m : ℕ ↦ t ^ (m + 1) *
      invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 - C c * (X : R⟦X⟧) ^ (m + 1))) 1) S :=
    (summable_of_X_pow_dvd_qs fun d ↦ ⟨d, fun m hm ↦
      dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ht) _)) _⟩).hasSum
  refine hasSum_of_X_pow_dvd_qs (· + 1)
    (fun d n hn ↦ dvd_smul_of_dvd_qs (X_pow_dvd_qPochhammer_sub_tprod ht (by simp) hn))
    fun d ↦ coeff_eq_of_X_pow_dvd_sub_qs ?_
  have hS_trunc : (X : R⟦X⟧) ^ (d + 1) ∣
      (∑ m ∈ Finset.range d, t ^ (m + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 - C c * (X : R⟦X⟧) ^ (m + 1))) 1) - S :=
    X_pow_dvd_sum_sub_qs hS fun m hm ↦
      dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ht) _)) _
  have hgeom : ∀ m : ℕ, (X : R⟦X⟧) ^ (d + 1) ∣
      (∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n) -
        invOfUnit (1 - C c * (X : R⟦X⟧) ^ (m + 1)) 1 := by
    intro m
    have hcc : PowerSeries.constantCoeff (1 - C c * (X : R⟦X⟧) ^ (m + 1)) = 1 := by simp
    have hu : IsUnit (1 - C c * (X : R⟦X⟧) ^ (m + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
    have hmul : (1 - C c * (X : R⟦X⟧) ^ (m + 1)) *
        ((∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n) -
          invOfUnit (1 - C c * (X : R⟦X⟧) ^ (m + 1)) 1) =
        -(C c * (X : R⟦X⟧) ^ (m + 1)) ^ (d + 1) := by
      rw [mul_sub, PowerSeries.mul_invOfUnit (1 - C c * (X : R⟦X⟧) ^ (m + 1)) 1 hcc,
        show (1 - C c * (X : R⟦X⟧) ^ (m + 1)) *
            ∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n =
          -((∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n) *
            ((C c * (X : R⟦X⟧) ^ (m + 1)) - 1)) by ring,
        geom_sum_mul]; ring
    have hdvd : (X : R⟦X⟧) ^ (d + 1) ∣ -(C c * (X : R⟦X⟧) ^ (m + 1)) ^ (d + 1) := by
      rw [mul_pow, ← pow_mul]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _)
    rw [← hmul] at hdvd
    exact hu.dvd_mul_left.mp hdvd
  have heul : ∀ n : ℕ, (X : R⟦X⟧) ^ (d + 1) ∣
      (QAnalogue.qPochhammer t X n - Pinf) -
        Pinf * ∑ m ∈ Finset.range d,
          t ^ (m + 1) * (X : R⟦X⟧) ^ (n * (m + 1)) *
            invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 := by
    intro n
    have hsplit : Pinf = QAnalogue.qPochhammer t X n *
        ∏' k : ℕ, (1 - (t * (X : R⟦X⟧) ^ n) * (X : R⟦X⟧) ^ k) :=
      tprod_one_sub_mul_pow_eq_qPochhammer_mul (by simp) n
    have hcc_prod : PowerSeries.constantCoeff
        (∏' k : ℕ, (1 - (t * (X : R⟦X⟧) ^ n) * (X : R⟦X⟧) ^ k)) = 1 := by
      rw [PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ (by simp)]; simp [ht]
    have hinv : QAnalogue.qPochhammer t X n =
        Pinf * invOfUnit (∏' k : ℕ, (1 - (t * (X : R⟦X⟧) ^ n) * (X : R⟦X⟧) ^ k)) 1 := by
      rw [hsplit, mul_assoc, PowerSeries.mul_invOfUnit _ 1 hcc_prod, mul_one]
    have hqb := hasSum_qBinom_series (0 : R⟦X⟧) (q := (X : R⟦X⟧)) (z := t * (X : R⟦X⟧) ^ n)
      (by simp) (by simp [ht])
    simp only [zero_mul, sub_zero] at hqb
    have hprod1 : (∏' k : ℕ, (1 : R⟦X⟧)) = 1 := tprod_one
    rw [hprod1, one_mul] at hqb
    have hqb_trunc := X_pow_dvd_sum_sub_qs (d := d) (B := d + 1) hqb fun k hk ↦ by
      have ht_dvd : (X : R⟦X⟧) ^ (d + 1) ∣ (t * (X : R⟦X⟧) ^ n) ^ k :=
        (pow_dvd_pow _ hk).trans
          (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (PowerSeries.X_dvd_iff.mpr ht) _) k)
      exact dvd_mul_of_dvd_right ht_dvd _
    rw [Finset.sum_range_succ'] at hqb_trunc
    simp only [QAnalogue.qPochhammer_zero, invOfUnit_one_qs, mul_one, pow_zero] at hqb_trunc
    have hdvd_inner : (X : R⟦X⟧) ^ (d + 1) ∣
        (invOfUnit (∏' k : ℕ, (1 - (t * (X : R⟦X⟧) ^ n) * (X : R⟦X⟧) ^ k)) 1 - 1) -
          ∑ m ∈ Finset.range d,
            t ^ (m + 1) * (X : R⟦X⟧) ^ (n * (m + 1)) *
              invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 := by
      have heq_sum : (∑ m ∈ Finset.range d,
          QAnalogue.qPochhammer 0 X (m + 1) *
            invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 *
            (t * (X : R⟦X⟧) ^ n) ^ (m + 1)) =
          ∑ m ∈ Finset.range d,
            t ^ (m + 1) * (X : R⟦X⟧) ^ (n * (m + 1)) *
              invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hq0 : QAnalogue.qPochhammer (0 : R⟦X⟧) X (m + 1) = 1 := by
          rw [QAnalogue.qPochhammer_def]; exact Finset.prod_eq_one fun _ _ ↦ by simp
        rw [hq0, one_mul, mul_pow, ← pow_mul, mul_comm n (m + 1)]; ring
      rw [← heq_sum]
      exact dvd_neg.mp (by convert hqb_trunc using 1; ring)
    have hdiff_eq : (QAnalogue.qPochhammer t X n - Pinf) -
        Pinf * ∑ m ∈ Finset.range d,
          t ^ (m + 1) * (X : R⟦X⟧) ^ (n * (m + 1)) *
            invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 =
        Pinf * ((invOfUnit (∏' k : ℕ, (1 - (t * (X : R⟦X⟧) ^ n) * (X : R⟦X⟧) ^ k)) 1 - 1) -
          ∑ m ∈ Finset.range d,
            t ^ (m + 1) * (X : R⟦X⟧) ^ (n * (m + 1)) *
              invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1) := by
      rw [hinv]; ring
    rw [hdiff_eq]
    exact dvd_mul_of_dvd_right hdvd_inner _
  have hsum1 : (X : R⟦X⟧) ^ (d + 1) ∣
      (∑ n ∈ Finset.range (d + 1), (c ^ n) • (QAnalogue.qPochhammer t X n - Pinf)) -
        Pinf * ∑ m ∈ Finset.range d,
          t ^ (m + 1) * invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 *
            (∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n) := by
    have hswap : Pinf * ∑ m ∈ Finset.range d,
          t ^ (m + 1) * invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 *
            (∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n) =
        ∑ n ∈ Finset.range (d + 1), (c ^ n) •
          (Pinf * ∑ m ∈ Finset.range d,
            t ^ (m + 1) * (X : R⟦X⟧) ^ (n * (m + 1)) *
              invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul, map_pow, mul_pow, ← pow_mul, mul_comm (m + 1) n]
      ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun n _ ↦ ?_
    rw [← smul_sub]
    exact dvd_smul_of_dvd_qs (heul n)
  have hsum2 : (X : R⟦X⟧) ^ (d + 1) ∣
      (Pinf * ∑ m ∈ Finset.range d,
          t ^ (m + 1) * invOfUnit (QAnalogue.qPochhammer X X (m + 1)) 1 *
            (∑ n ∈ Finset.range (d + 1), (C c * (X : R⟦X⟧) ^ (m + 1)) ^ n)) -
        Pinf * ∑ m ∈ Finset.range d,
          t ^ (m + 1) * invOfUnit (QAnalogue.qPochhammer X X (m + 1) *
            (1 - C c * (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun m _ ↦ ?_) _
    have hcc1 : PowerSeries.constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X (m + 1)) = 1 :=
      cc_qPochhammer_of_cc_zero (by simp : PowerSeries.constantCoeff (X : R⟦X⟧) = 0) (m + 1)
    have hcc2 : PowerSeries.constantCoeff (1 - C c * (X : R⟦X⟧) ^ (m + 1)) = 1 := by simp
    rw [← invOfUnit_mul_invOfUnit_qs hcc1 hcc2, ← mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right (hgeom m) _
  have htot := dvd_add (dvd_add hsum1 hsum2) (dvd_mul_of_dvd_right hS_trunc Pinf)
  convert htot using 1; ring

end TelescopingAndGupta2

section RamanujanRThreeWay

/-- Equality of Ramanujan's second representation and Gupta's representation of `R(q)`:
`1 + \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q)_{n-1} =
(q)_\infty + 2(q)_\infty \sum_{n=1}^{\infty} \frac{q^n}{(q)_n (1 + q^n)}`. -/
theorem ramanujanR2_eq_ramanujanR3 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ramanujanR2 R = ramanujanR3 R := by
  rw [ramanujanR2_def, ramanujanR3_def]
  have hgupta := hasSum_qPochhammer_sub_tprod (-1 : R) (t := (X : R⟦X⟧)) (by simp)
  have hpent : (∏' k : ℕ, (1 - (X : R⟦X⟧) * (X : R⟦X⟧) ^ k)) = pentagonalSeries R := by
    rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
    congr 1; funext k; rw [← pow_succ']
  rw [hpent] at hgupta
  have hgupta' : HasSum (fun n : ℕ ↦ ((-1 : R) ^ n) •
      (QAnalogue.qPochhammer X X n - pentagonalSeries R))
      (pentagonalSeries R * ∑' m : ℕ, (X : R⟦X⟧) ^ (m + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1) := by
    convert hgupta using 1
    congr 2; funext m; simp [sub_eq_add_neg]
  have hdf_R2 : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n) :=
    fun d ↦ ⟨d, fun n hn ↦ dvd_smul_of_dvd_qs (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)⟩
  have hR2_sum : HasSum (fun n : ℕ ↦ ((-1 : R) ^ n) •
      ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n))
      (∑' n : ℕ, ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n)) :=
    (summable_of_X_pow_dvd_qs hdf_R2).hasSum
  let u : ℕ → R⟦X⟧ := fun n ↦ ((-1 : R) ^ n) • (QAnalogue.qPochhammer X X n - pentagonalSeries R)
  have hu_step : ∀ n : ℕ,
      u n + u (n + 1) = ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n) := by
    intro n
    dsimp only [u]
    rw [pow_succ, ← smul_smul, neg_one_smul, ← smul_add, ← sub_eq_add_neg,
      QAnalogue.qPochhammer_succ_right, pow_succ']
    congr 1; ring
  have hshift : HasSum (fun n : ℕ ↦ u (n + 1))
      ((pentagonalSeries R * ∑' m : ℕ, (X : R⟦X⟧) ^ (m + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1) - u 0) := by
    refine hasSum_of_X_pow_dvd_qs (· + 1) (fun d n hn ↦
      dvd_smul_of_dvd_qs (by
        rw [← hpent]
        exact X_pow_dvd_qPochhammer_sub_tprod (by simp) (by simp) (by omega))) fun d ↦ ?_
    refine coeff_eq_of_X_pow_dvd_sub_qs ?_
    have htr := X_pow_dvd_sum_sub_qs (d := d) (B := d + 2) hgupta' fun n hn ↦
      dvd_smul_of_dvd_qs (by
        rw [← hpent]
        exact X_pow_dvd_qPochhammer_sub_tprod (by simp) (by simp) (by omega))
    rw [Finset.sum_range_succ'] at htr
    have heq : (∑ x ∈ Finset.range (d + 1), u (x + 1)) -
          ((pentagonalSeries R * ∑' m : ℕ, (X : R⟦X⟧) ^ (m + 1) *
            invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1) - u 0) =
        (∑ x ∈ Finset.range (d + 1), u (x + 1)) + u 0 -
          pentagonalSeries R * ∑' m : ℕ, (X : R⟦X⟧) ^ (m + 1) *
            invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
      ring
    rw [heq]
    exact htr
  have h2u : HasSum (fun n : ℕ ↦ u n + u (n + 1))
      (2 * (pentagonalSeries R * ∑' m : ℕ, (X : R⟦X⟧) ^ (m + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1) -
        u 0) := by
    have := hasSum_add_of_X_pow_dvd hgupta' hshift
      (fun d ↦ ⟨d + 1, fun n hn ↦ dvd_smul_of_dvd_qs (by
        rw [← hpent]; exact X_pow_dvd_qPochhammer_sub_tprod (by simp) (by simp) hn)⟩)
      (fun d ↦ ⟨d + 1, fun n hn ↦ dvd_smul_of_dvd_qs (by
        rw [← hpent]; exact X_pow_dvd_qPochhammer_sub_tprod (by simp) (by simp) (by omega))⟩)
    convert this using 1
    ring
  simp_rw [hu_step] at h2u
  rw [hasSum_unique_of_X_pow_dvd hR2_sum h2u hdf_R2]
  have hu0 : u 0 = 1 - pentagonalSeries R := by simp [u]
  rw [hu0]
  ring

/-- Equality of Ramanujan's first and second representations of `R(q)`:
`\sum_{n=0}^{\infty} \frac{q^{n(n+1)/2}}{(-q)_n} =
1 + \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q)_{n-1}`. -/
theorem ramanujanR1_eq_ramanujanR2 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ramanujanR1 R = ramanujanR2 R := by
  let termF : R⟦X⟧ → ℕ → R⟦X⟧ := fun t k ↦
    t ^ k * (X : R⟦X⟧) ^ (k * (k + 1) / 2) *
      invOfUnit (QAnalogue.qPochhammer (-t * X) X k) 1
  let F : R⟦X⟧ → R⟦X⟧ := fun t ↦ ∑' k : ℕ, termF t k
  let s : ℕ → R⟦X⟧ := fun n ↦
    ((-1 : R) ^ n) • ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer X X n)
  let G : R⟦X⟧ → R⟦X⟧ := fun t ↦ 1 + ∑' n : ℕ, t ^ (n + 1) * s n
  have hdf_F : ∀ (t : R⟦X⟧) (d : ℕ), ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ termF t k :=
    fun _ d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_tri_qs k; omega)) _) _⟩
  have hdf_G : ∀ (t : R⟦X⟧) (d : ℕ), ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      t ^ (n + 1) * s n := fun _ d ↦
    ⟨d, fun n hn ↦ dvd_mul_of_dvd_right
      (dvd_smul_of_dvd_qs (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)) _⟩
  have hF_sum : ∀ t : R⟦X⟧, HasSum (termF t) (F t) := fun t ↦
    (summable_of_X_pow_dvd_qs (hdf_F t)).hasSum
  have hG_sum : ∀ t : R⟦X⟧, HasSum (fun n : ℕ ↦ t ^ (n + 1) * s n) (∑' n : ℕ, t ^ (n + 1) * s n) :=
    fun t ↦ (summable_of_X_pow_dvd_qs (hdf_G t)).hasSum
  have hF_eq : ∀ t : R⟦X⟧, (1 + t * X) * F t = 1 + t * X + (t * X) * F (t * X) := by
    intro t
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_qs ?_
    have hd1 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 2) (hF_sum t) fun k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
        have := le_tri_qs k; omega)) _) _
    have hd2 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 1) (hF_sum (t * X)) fun k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
        have := le_tri_qs k; omega)) _) _
    have hfin : (1 + t * X) * (∑ k ∈ Finset.range (d + 2), termF t k) =
        1 + t * X + (t * X) * ∑ k ∈ Finset.range (d + 1), termF (t * X) k := by
      rw [Finset.sum_range_succ' (fun k ↦ termF t k), mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [termF, pow_zero, Nat.zero_mul, Nat.zero_div, QAnalogue.qPochhammer_zero,
        invOfUnit_one_qs, mul_one]
      rw [add_comm _ (1 + t * X)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcc1 : PowerSeries.constantCoeff (1 + t * X) = 1 := by simp
      have hcc2 : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-t * X * X) X k) = 1 :=
        cc_qPochhammer_of_cc_zero (by simp) k
      have hpoch : QAnalogue.qPochhammer (-t * X) X (k + 1) =
          (1 + t * X) * QAnalogue.qPochhammer (-t * X * X) X k := by
        rw [QAnalogue.qPochhammer_succ_left]
        simp only [neg_mul, sub_neg_eq_add]
      have hexp : k + 1 + k * (k + 1) / 2 = (k + 1) * (k + 2) / 2 := by
        have h1 := two_mul_tri_qs k
        have h2 := two_mul_tri_qs (k + 1)
        have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        have h4 : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := by ring
        omega
      rw [hpoch, ← invOfUnit_mul_invOfUnit_qs hcc1 hcc2, ← hexp, pow_add, pow_add, mul_pow]
      calc (1 + t * X) * (t ^ k * t ^ 1 * (X ^ (k + 1) * X ^ (k * (k + 1) / 2)) *
            (invOfUnit (1 + t * X) 1 * invOfUnit (QAnalogue.qPochhammer (-t * X * X) X k) 1))
          = ((1 + t * X) * invOfUnit (1 + t * X) 1) *
              (t * X * (t ^ k * X ^ k * X ^ (k * (k + 1) / 2) *
                invOfUnit (QAnalogue.qPochhammer (-t * X * X) X k) 1)) := by ring
        _ = _ := by
            rw [PowerSeries.mul_invOfUnit (1 + t * X) 1 hcc1, one_mul]
            simp only [neg_mul]
    have hcomb : (1 + t * X) * F t - (1 + t * X + (t * X) * F (t * X)) =
        -((1 + t * X) * ((∑ k ∈ Finset.range (d + 2), termF t k) - F t)) +
          (t * X) * ((∑ k ∈ Finset.range (d + 1), termF (t * X) k) - F (t * X)) := by
      rw [mul_sub, mul_sub, hfin]; ring
    rw [hcomb]
    exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
  have hG_eq : ∀ t : R⟦X⟧, (1 + t * X) * G t = 1 + t * X + (t * X) * G (t * X) := by
    intro t
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_qs ?_
    have hd1 := X_pow_dvd_sum_sub_qs (d := d) (B := d + 1) (hG_sum t) fun n hn ↦
      dvd_mul_of_dvd_right (dvd_smul_of_dvd_qs (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)) _
    have hd2 := X_pow_dvd_sum_sub_qs (d := d) (B := d) (hG_sum (t * X)) fun n hn ↦
      dvd_mul_of_dvd_right (dvd_smul_of_dvd_qs (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)) _
    have hd3 : (X : R⟦X⟧) ^ (d + 1) ∣ t ^ (d + 2) * (X * s d) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_smul_of_dvd_qs (dvd_mul_of_dvd_left dvd_rfl _)) _) _
    have hfin : (1 + t * X) * (1 + ∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) =
        1 + t * X + (t * X) * (1 + ∑ n ∈ Finset.range d, (t * X) ^ (n + 1) * s n) +
          t ^ (d + 2) * (X * s d) := by
      have hsplit1 : (∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) =
          t * X + ∑ n ∈ Finset.range d, t ^ (n + 2) * s (n + 1) := by
        rw [Finset.sum_range_succ', zero_add, pow_one, show s 0 = X by simp [s], add_comm]
      have hsplit2 : (∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) =
          (∑ n ∈ Finset.range d, t ^ (n + 1) * s n) + t ^ (d + 1) * s d :=
        Finset.sum_range_succ _ d
      have htail : (∑ n ∈ Finset.range d, t ^ (n + 2) * (s (n + 1) + X * s n)) =
          ∑ n ∈ Finset.range d, (t * X) * ((t * X) ^ (n + 1) * s n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hrec : s (n + 1) + X * s n = (X : R⟦X⟧) ^ (n + 2) * s n := by
          dsimp only [s]
          rw [pow_succ, ← smul_smul, neg_one_smul, QAnalogue.qPochhammer_succ_right,
            mul_smul_comm, mul_smul_comm, ← smul_add]
          congr 1; ring
        rw [hrec, mul_pow, pow_succ', pow_succ']; ring
      calc (1 + t * X) * (1 + ∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n)
          = (1 + t * X) + (∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) +
              (t * X) * (∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) := by ring
        _ = (1 + t * X) + (t * X + ∑ n ∈ Finset.range d, t ^ (n + 2) * s (n + 1)) +
              (t * X) * ((∑ n ∈ Finset.range d, t ^ (n + 1) * s n) + t ^ (d + 1) * s d) := by
              rw [← hsplit1, ← hsplit2]
        _ = 1 + 2 * (t * X) +
              (∑ n ∈ Finset.range d, t ^ (n + 2) * (s (n + 1) + X * s n)) +
              t ^ (d + 2) * (X * s d) := by
              have hdist : (t * X) * ((∑ n ∈ Finset.range d, t ^ (n + 1) * s n) +
                  t ^ (d + 1) * s d) =
                  (∑ n ∈ Finset.range d, (t * X) * (t ^ (n + 1) * s n)) +
                    (t * X) * (t ^ (d + 1) * s d) := by
                rw [mul_add, Finset.mul_sum]
              have hreassoc : 1 + t * X + (t * X + ∑ n ∈ Finset.range d, t ^ (n + 2) * s (n + 1)) +
                  ((∑ n ∈ Finset.range d, (t * X) * (t ^ (n + 1) * s n)) +
                    (t * X) * (t ^ (d + 1) * s d)) =
                  1 + 2 * (t * X) +
                    ((∑ n ∈ Finset.range d, t ^ (n + 2) * s (n + 1)) +
                      ∑ n ∈ Finset.range d, (t * X) * (t ^ (n + 1) * s n)) +
                    (t * X) * (t ^ (d + 1) * s d) := by ring
              rw [hdist, hreassoc, ← Finset.sum_add_distrib]
              have hterm : ∀ n ∈ Finset.range d,
                  t ^ (n + 2) * s (n + 1) + t * X * (t ^ (n + 1) * s n) =
                    t ^ (n + 2) * (s (n + 1) + X * s n) := fun n _ ↦ by rw [pow_succ']; ring
              rw [Finset.sum_congr rfl hterm, pow_succ']; ring
        _ = 1 + t * X + (t * X) * (1 + ∑ n ∈ Finset.range d, (t * X) ^ (n + 1) * s n) +
              t ^ (d + 2) * (X * s d) := by
              rw [htail, ← Finset.mul_sum]; ring
    have hcomb : (1 + t * X) * G t - (1 + t * X + (t * X) * G (t * X)) =
        -((1 + t * X) * ((∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) -
            (∑' n : ℕ, t ^ (n + 1) * s n))) +
          (t * X) * ((∑ n ∈ Finset.range d, (t * X) ^ (n + 1) * s n) -
            (∑' n : ℕ, (t * X) ^ (n + 1) * s n)) +
          t ^ (d + 2) * (X * s d) := by
      dsimp only [G]
      have h1 : (1 + t * X) * (1 + ∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) -
          (1 + t * X) * (1 + ∑' n : ℕ, t ^ (n + 1) * s n) =
          (1 + t * X) * ((∑ n ∈ Finset.range (d + 1), t ^ (n + 1) * s n) -
            (∑' n : ℕ, t ^ (n + 1) * s n)) := by ring
      have h2 : (t * X) * (1 + ∑ n ∈ Finset.range d, (t * X) ^ (n + 1) * s n) -
          (t * X) * (1 + ∑' n : ℕ, (t * X) ^ (n + 1) * s n) =
          (t * X) * ((∑ n ∈ Finset.range d, (t * X) ^ (n + 1) * s n) -
            (∑' n : ℕ, (t * X) ^ (n + 1) * s n)) := by ring
      rw [← h1, ← h2, hfin]; ring
    rw [hcomb]
    exact dvd_add
      (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)) hd3
  have hdvd : ∀ (d : ℕ) (t : R⟦X⟧), (X : R⟦X⟧) ^ d ∣ F t - G t := by
    intro d
    induction d with
    | zero => intro t; simp
    | succ d ih =>
      intro t
      have hdiff : (1 + t * X) * (F t - G t) = t * X * (F (t * X) - G (t * X)) := by
        rw [mul_sub, hF_eq t, hG_eq t]; ring
      have hu : IsUnit (1 + t * X) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]; simp
      have hrhs : (X : R⟦X⟧) ^ (d + 1) ∣ t * X * (F (t * X) - G (t * X)) := by
        rw [pow_succ']
        exact mul_dvd_mul (dvd_mul_left X t) (ih (t * X))
      rw [← hdiff] at hrhs
      exact hu.dvd_mul_left.mp hrhs
  have hFG : F 1 = G 1 := by
    ext d
    exact coeff_eq_of_X_pow_dvd_sub_qs (hdvd (d + 1) 1)
  have hr1 : ramanujanR1 R = F 1 := by simp [ramanujanR1_def, F, termF]
  have hr2 : ramanujanR2 R = G 1 := by simp [ramanujanR2_def, G, s]
  rw [hr1, hr2, hFG]

/-- Equality of Ramanujan's first and third representations of `R(q)`. -/
theorem ramanujanR1_eq_ramanujanR3 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ramanujanR1 R = ramanujanR3 R :=
  (ramanujanR1_eq_ramanujanR2 R).trans (ramanujanR2_eq_ramanujanR3 R)

end RamanujanRThreeWay

end CanonicalQSeries

end Papers.arxiv_2409_06121
