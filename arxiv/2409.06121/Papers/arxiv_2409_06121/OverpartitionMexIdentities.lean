module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121v2, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_06121.OddDualSeriesIdentities

import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Main Generating Function Identities for Minimal Excludants of Overpartitions

Main generating function identities of Section 2 of Aritram Dhar, Avi Mukhopadhyay, and Rishabh
Sarma (*"On new minimal excludants of overpartitions related to some $q$-series of Ramanujan"*,
`arXiv:2409.06121v2`), together with formal witnesses for the compiled source discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

- `restrictedOmexSeries_eq`: `\overline{M}(q) = \overline{P}(q)(2 - R(q))`.
- `restrictedOmoexSeries_eq`:
  `\overline{M}_o(q) = \overline{P}_o(q)(1 - F(-q))`.
- `restrictedTildeOmexSeries_eq`:
  `\widetilde{M}(q) = \overline{P}(q)(f_0(q) - 1)`.
- `restrictedTildeOmoexSeries_eq`:
  `\widetilde{M}_o(q) = q \overline{P}_o(q) F_1(-q)`.
- `sigmaRestrictedOmexSeries_eq` and `sigmaRestrictedOmexSeries_eq_split`:
  `\sigma\overline{M}(q) = \overline{P}(q)(R(q) - 2(q)_\infty \sum_{n=0}^{\infty}
  \frac{q^n}{(q)_n(1+q^n)} G_n(q))` (both verbatim under `[Invertible (2 : R)]` and
  characteristic-free with `n = 0` separated).
- `sigmaRestrictedHalfOmoexSeries_eq`:
  `\sigma\overline{M}_o(q) = \overline{P}_o(q)(1 + q \sum_{n=1}^{\infty} (-1)^n (q^2; q^2)_n q^n
  H_n(q^2))`.
- `sigmaOmexSeries_ne_sigmaRestrictedOmexSeries`, `sigmaOmexSeries_ne_thm2_5_rhs`,
  `sigmaOmoexSeries_ne_sigmaRestrictedHalfOmoexSeries`, `sigmaOmoexSeries_ne_thm2_6_rhs`, and
  `sigmaRestrictedOmoexSeries_ne_thm2_6_rhs`: counterexample witnesses at `n = 1` (`4 ≠ 2`,
  `6 ≠ 2`, and `3 ≠ 2`) showing that Theorems 2.5 and 2.6 require the no-early-overlined-part
  restriction (and half-shifted odd weight `(omoex(\pi) + 1)/2`) rather than the unrestricted
  definitions of Section 1.2.

## Source correspondence

- Section 2, Theorem 2.1: `restrictedOmexSeries_eq`,
  `restrictedOmexSeries_eq_ramanujanR2`, `restrictedOmexSeries_eq_ramanujanR3`.
- Section 2, Theorem 2.2: `restrictedOmoexSeries_eq`,
  `restrictedOmoexSeries_eq_rescale`.
- Section 2, Theorem 2.3: `restrictedTildeOmexSeries_eq`.
- Section 2, Theorem 2.4: `restrictedTildeOmoexSeries_eq`,
  `restrictedTildeOmoexSeries_eq_rescale`.
- Section 2, Theorem 2.5: `sigmaRestrictedOmexSeries_eq`,
  `sigmaRestrictedOmexSeries_eq_split`.
- Section 2, Theorem 2.6: `sigmaRestrictedHalfOmoexSeries_eq`.

## Formalization Notes

See `README.md#formalization-notes` for details on the Section 1.1 Example 1.4 (`\pi_3`)
duplicate overline, the Section 1.2 vs. Sections 3.4--3.5 domain/weight definitions in
Theorems 2.5 and 2.6, and the formal power series setting (`[Invertible (2 : R)]` in
Theorem 2.5).
-/

public section

namespace Papers.arxiv_2409_06121

open Nat.Partition
open PowerSeries (C X pentagonalSeries invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

section AuxHelpers

variable {R : Type*} [CommRing R]

private lemma invOfUnit_one_om : invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  have hu : IsUnit (1 : R⟦X⟧) := isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit 1 1 rfl, mul_one]

private lemma invOfUnit_mul_invOfUnit_om {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 1) (hb : PowerSeries.constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hu : IsUnit (a * b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, ha, hb, mul_one]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 (by rw [map_mul, ha, hb, mul_one]; rfl),
    show a * b * (invOfUnit a 1 * invOfUnit b 1) =
      (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    PowerSeries.mul_invOfUnit _ 1 ha, PowerSeries.mul_invOfUnit _ 1 hb, mul_one]

private lemma dvd_smul_of_dvd_om (c : R) {f g : R⟦X⟧} (h : f ∣ g) : f ∣ c • g := by
  obtain ⟨q, rfl⟩ := h; exact ⟨c • q, by rw [mul_smul_comm]⟩

private lemma hasSum_sub_of_X_pow_dvd_om [TopologicalSpace R] [T2Space R]
    {f₁ f₂ : ℕ → R⟦X⟧} {g₁ g₂ : R⟦X⟧}
    (hf₁ : HasSum f₁ g₁) (hf₂ : HasSum f₂ g₂)
    (hdf₁ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ f₁ k)
    (hdf₂ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ f₂ k) :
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

private lemma hasSum_add_of_X_pow_dvd_om [TopologicalSpace R] [T2Space R]
    {f₁ f₂ : ℕ → R⟦X⟧} {g₁ g₂ : R⟦X⟧}
    (hf₁ : HasSum f₁ g₁) (hf₂ : HasSum f₂ g₂)
    (hdf₁ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ f₁ k)
    (hdf₂ : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ f₂ k) :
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

private lemma two_mul_tri_pred_om (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
    exact two_mul_tri_ds n

private lemma le_tri_pred_om (k : ℕ) : k ≤ (k + 1) * k / 2 := by
  have heq : (k + 1) * k / 2 = k * (k + 1) / 2 := by rw [Nat.mul_comm]
  rw [heq]; exact le_tri_ds k

private lemma tri_pred_add_self_om (k : ℕ) : (k + 1) * k / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have h1 := two_mul_tri_ds k
  have h2 := two_mul_tri_ds (k + 1)
  have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
  have hassoc : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := by ring
  have hlin : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private lemma le_mul_pred_div_two_om {d m : ℕ} (hm : d + 2 ≤ m) :
    d + 1 ≤ m * (m - 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + (d + 2) - 1 = k + d + 1 by omega]
  have h1 := le_tri_pred_om (k + d + 1)
  have heq : (k + (d + 2)) * (k + d + 1) = (k + d + 1 + 1) * (k + d + 1) := by ring
  rw [heq]; omega

private lemma le_succ_mul_add_two_div_two_om {d m : ℕ} (hm : d + 1 ≤ m) :
    d + 1 ≤ (m + 1) * (m + 2) / 2 := by
  have h1 := le_tri_ds (m + 1)
  have heq : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := by ring
  rw [heq] at h1
  omega

/-- Section 3.4 identity `A(q) = \sum_{n=1}^{\infty} \frac{n q^{n(n-1)/2}}{(-q)_n} = R(q)`. -/
theorem sum_nat_mul_qPochhammer_neg_mul_pow_tri_pred
    [TopologicalSpace R] [T2Space R] :
    (∑' m : ℕ, ((m + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ ((m + 1) * m / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)) =
      ramanujanR1 R := by
  let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
  let _ : T2Space (DualNumber R) := inferInstanceAs (T2Space (R × R))
  let w : ℕ → R⟦X⟧ := fun m ↦
    (X : R⟦X⟧) ^ ((m + 1) * m / 2) * invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1
  have hw_dvd : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ w m :=
    fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by have := le_tri_pred_om m; omega)) _⟩
  have hsum_w : HasSum w 1 := by
    have hg := hasSum_shift_one_ds
      (hasSum_qPochhammer_neg_mul_left_mul_pow_tri (1 : R⟦X⟧))
      (fun d ↦ ⟨d + 2, fun m hm ↦ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (le_mul_pred_div_two_om hm)) _) _⟩)
    simp only [pow_zero, one_pow, one_mul, Nat.zero_sub, Nat.zero_mul, Nat.zero_div,
      QAnalogue.qPochhammer_zero, invOfUnit_one_om, mul_one, add_sub_cancel_left] at hg
    convert hg using 2
    funext m
    simp [w]
  have hsplit : (∑' m : ℕ, ((m + 1 : ℕ) : R) • w m) =
      (∑' m : ℕ, ((m : ℕ) : R) • w m) + ∑' m : ℕ, w m := by
    have hs1 := (summable_of_X_pow_dvd_ds (f := fun m : ℕ ↦ ((m : ℕ) : R) • w m)
      fun d ↦ ⟨d + 1, fun m hm ↦ dvd_smul_of_dvd_om ((m : ℕ) : R) (dvd_mul_of_dvd_left
        (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_pred_om m; omega)) _)⟩).hasSum
    have hs2 := (summable_of_X_pow_dvd_ds hw_dvd).hasSum
    simp_rw [Nat.cast_add_one, add_smul, one_smul]
    exact (hasSum_add_of_X_pow_dvd_om hs1 hs2
      (fun d ↦ ⟨d + 1, fun m hm ↦ dvd_smul_of_dvd_om ((m : ℕ) : R) (dvd_mul_of_dvd_left
        (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_pred_om m; omega)) _)⟩) hw_dvd).tsum_eq
  -- Differentiate `\sum_{k=0}^{\infty} z^k q^{k(k+1)/2} / (-zq; q)_{k+1} = 1` at `z = 1`.
  let S : ℕ → R⟦X⟧ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (X : R⟦X⟧) ^ (i + 1) * invOfUnit (1 + (X : R⟦X⟧) ^ (i + 1)) 1
  have hdual := congrArg sndSeries
    (hasSum_qPochhammer_neg_mul_pow_tri (1 + C (DualNumber.eps : DualNumber R))).tsum_eq
  have hL_sum : HasSum (fun k : ℕ ↦ (1 + C (DualNumber.eps : DualNumber R)) ^ k *
      (X : (DualNumber R)⟦X⟧) ^ (k * (k + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-(1 + C DualNumber.eps) * X) X (k + 1)) 1)
      (∑' k : ℕ, (1 + C (DualNumber.eps : DualNumber R)) ^ k *
        (X : (DualNumber R)⟦X⟧) ^ (k * (k + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-(1 + C DualNumber.eps) * X) X (k + 1)) 1) :=
    (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : (DualNumber R)⟦X⟧)
        (by have := le_tri_ds k; omega)) _) _⟩).hasSum
  have hterm_snd : ∀ k : ℕ, sndSeries ((1 + C (DualNumber.eps : DualNumber R)) ^ k *
      (X : (DualNumber R)⟦X⟧) ^ (k * (k + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-(1 + C DualNumber.eps) * X) X (k + 1)) 1) =
      ((k : ℕ) : R) • w k - w k * S k := by
    intro k
    have heps : C (DualNumber.eps : DualNumber R) * C (DualNumber.eps : DualNumber R) = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hqp := one_add_C_eps_qPochhammer (u := (-X : R⟦X⟧)) (q := X) (by simp) (k + 1)
    rw [map_neg, inlSeries_X] at hqp
    have hS_neg : (∑ i ∈ Finset.range (k + 1),
          (-X : R⟦X⟧) * (X : R⟦X⟧) ^ i * invOfUnit (1 - (-X) * (X : R⟦X⟧) ^ i) 1) =
        -S k := by
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_mul, sub_neg_eq_add, ← pow_succ', neg_mul]
    rw [hS_neg, mul_neg, mul_neg (QAnalogue.qPochhammer _ _ _), map_neg inlSeries] at hqp
    have hpoch_eq : QAnalogue.qPochhammer (-(1 + C (DualNumber.eps : DualNumber R)) * X) X (k + 1) =
        inlSeries (QAnalogue.qPochhammer (-X) X (k + 1)) +
          C DualNumber.eps * inlSeries (QAnalogue.qPochhammer (-X) X (k + 1) * S k) := by
      calc QAnalogue.qPochhammer (-(1 + C (DualNumber.eps : DualNumber R)) * X) X (k + 1)
          = QAnalogue.qPochhammer (-((1 + C (DualNumber.eps : DualNumber R)) * X)) X (k + 1) := by
              congr 1; ring
        _ = _ := by rw [hqp]; ring
    have hccP : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-X : R⟦X⟧) X (k + 1)) = 1 :=
      cc_qPochhammer_ds (by simp) (k + 1)
    have hinv_eq :
        invOfUnit
            (QAnalogue.qPochhammer (-(1 + C (DualNumber.eps : DualNumber R)) * X) X (k + 1)) 1 =
          inlSeries (invOfUnit (QAnalogue.qPochhammer (-X) X (k + 1)) 1) -
            C DualNumber.eps *
              inlSeries (invOfUnit (QAnalogue.qPochhammer (-X) X (k + 1)) 1 * S k) := by
      have hcc_dual : PowerSeries.constantCoeff
          (QAnalogue.qPochhammer (-(1 + C (DualNumber.eps : DualNumber R)) * X) X (k + 1)) = 1 :=
        cc_qPochhammer_ds (by simp) (k + 1)
      have hu : IsUnit
          (QAnalogue.qPochhammer (-(1 + C (DualNumber.eps : DualNumber R)) * X) X (k + 1)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hcc_dual]; exact isUnit_one
      refine hu.mul_left_cancel ?_
      rw [PowerSeries.mul_invOfUnit _ 1 hcc_dual, hpoch_eq]
      symm
      set P := QAnalogue.qPochhammer (-X : R⟦X⟧) X (k + 1)
      set invP := invOfUnit P 1
      calc (inlSeries P + C DualNumber.eps * inlSeries (P * S k)) *
            (inlSeries invP - C DualNumber.eps * inlSeries (invP * S k))
          = inlSeries (P * invP) +
              C DualNumber.eps * inlSeries (P * S k * invP - P * (invP * S k)) -
              (C DualNumber.eps * C DualNumber.eps) *
                inlSeries (P * S k * (invP * S k)) := by
              simp only [map_sub, map_mul]
              ring
        _ = 1 := by
              rw [heps, zero_mul, sub_zero, PowerSeries.mul_invOfUnit P 1 hccP, map_one,
                show P * S k * invP - P * (invP * S k) = 0 by ring, map_zero, mul_zero, add_zero]
    have hexp_w : (X : R⟦X⟧) ^ (k * (k + 1) / 2) = (X : R⟦X⟧) ^ ((k + 1) * k / 2) := by
      rw [Nat.mul_comm k (k + 1)]
    rw [hinv_eq, one_add_C_eps_pow]
    have hmap : (((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R)) =
        inlSeries (((k : ℕ) : R⟦X⟧)) := rfl
    rw [hmap]
    set qk : R⟦X⟧ := (X : R⟦X⟧) ^ (k * (k + 1) / 2)
    set invP : R⟦X⟧ := invOfUnit (QAnalogue.qPochhammer (-X) X (k + 1)) 1
    have hqk_inl : (X : (DualNumber R)⟦X⟧) ^ (k * (k + 1) / 2) = inlSeries qk := by
      dsimp only [qk]; rw [map_pow, inlSeries_X]
    rw [hqk_inl]
    have hprod_dual : (1 + inlSeries ((k : ℕ) : R⟦X⟧) * C DualNumber.eps) * inlSeries qk *
          (inlSeries invP - C DualNumber.eps * inlSeries (invP * S k)) =
        inlSeries (qk * invP) +
          C DualNumber.eps * inlSeries (((k : ℕ) : R⟦X⟧) * (qk * invP) - (qk * invP) * S k) := by
      calc (1 + inlSeries ((k : ℕ) : R⟦X⟧) * C DualNumber.eps) * inlSeries qk *
            (inlSeries invP - C DualNumber.eps * inlSeries (invP * S k))
          = (inlSeries qk * inlSeries invP) +
              C DualNumber.eps *
                (inlSeries ((k : ℕ) : R⟦X⟧) * inlSeries qk * inlSeries invP -
                  inlSeries qk * inlSeries (invP * S k)) -
              (C DualNumber.eps * C DualNumber.eps) *
                (inlSeries ((k : ℕ) : R⟦X⟧) * inlSeries qk * inlSeries (invP * S k)) := by ring
        _ = _ := by
              rw [heps, zero_mul, sub_zero, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
                ← map_sub]
              congr 3; ring
    rw [hprod_dual, sndSeries_add, sndSeries_inlSeries, zero_add, sndSeries_C_eps_mul_inlSeries]
    have hwk : qk * invP = w k := by
      calc qk * invP = (X : R⟦X⟧) ^ ((k + 1) * k / 2) * invP := by rw [hexp_w]
        _ = w k := rfl
    rw [hwk, PowerSeries.smul_eq_C_mul, map_natCast]
  have hsnd1 : sndSeries (1 : (DualNumber R)⟦X⟧) = 0 := by
    rw [← map_one inlSeries, sndSeries_inlSeries]
  rw [(hasSum_sndSeries hL_sum).tsum_eq.symm, hsnd1] at hdual
  have hL_split : (∑' k : ℕ, sndSeries ((1 + C (DualNumber.eps : DualNumber R)) ^ k *
      (X : (DualNumber R)⟦X⟧) ^ (k * (k + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-(1 + C DualNumber.eps) * X) X (k + 1)) 1)) =
      (∑' k : ℕ, ((k : ℕ) : R) • w k) - ∑' k : ℕ, w k * S k := by
    have hs1 := (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ ((k : ℕ) : R) • w k)
      fun d ↦ ⟨d + 1, fun k hk ↦ dvd_smul_of_dvd_om ((k : ℕ) : R) (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by have := le_tri_pred_om k; omega)) _)⟩).hasSum
    have hs2 := (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ w k * S k)
      fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by have := le_tri_pred_om k; omega)) _) _⟩).hasSum
    refine Eq.trans ?_ (hasSum_sub_of_X_pow_dvd_om hs1 hs2
      (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_smul_of_dvd_om ((k : ℕ) : R) (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by have := le_tri_pred_om k; omega)) _)⟩)
      (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by have := le_tri_pred_om k; omega)) _) _⟩)).tsum_eq
    congr 1; funext k; exact hterm_snd k
  rw [hL_split, sub_eq_zero] at hdual
  -- Evaluate `\sum_{k=0}^{\infty} w_k S_k = R(q) - 1` by swapping sums and telescoping.
  have hswap_eq : (∑' k : ℕ, w k * S k) = ramanujanR1 R - 1 := by
    rw [ramanujanR1_def]
    have hR1_sum : HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X n) 1)
        (∑' n : ℕ, (X : R⟦X⟧) ^ (n * (n + 1) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X n) 1) :=
      (summable_of_X_pow_dvd_ds fun d ↦ ⟨d + 1, fun n hn ↦
        dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := le_tri_ds n; omega)) _⟩).hasSum
    have hR1_tail := hasSum_shift_one_ds hR1_sum
      (fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by have := le_tri_ds n; omega)) _⟩)
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, QAnalogue.qPochhammer_zero,
      invOfUnit_one_om, mul_one] at hR1_tail
    rw [hR1_tail.tsum_eq.symm]
    ext d
    refine coeff_eq_of_X_pow_dvd_sub_ds ?_
    set B := d + 1
    have hd1 := X_pow_dvd_sum_sub_ds (d := d) (B := B)
      (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ w k * S k) fun e ↦ ⟨e + 1, fun k hk ↦
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_pred_om k; omega)) _) _⟩).hasSum
      fun k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by have := le_tri_pred_om k; omega)) _) _
    have hd2 := X_pow_dvd_sum_sub_ds (d := d) (B := B) hR1_tail
      fun i hi ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := le_tri_ds (i + 1); omega)) _
    have hwtel : ∀ k : ℕ, w k =
        (X : R⟦X⟧) ^ (k * (k + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-X) X k) 1 -
        (X : R⟦X⟧) ^ ((k + 1) * (k + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (k + 1)) 1 := by
      intro k
      have hcc_k : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-X : R⟦X⟧) X k) = 1 :=
        cc_qPochhammer_ds (by simp) k
      have hcc_1 : PowerSeries.constantCoeff (1 + (X : R⟦X⟧) ^ (k + 1)) = 1 := by simp
      have hpoch : QAnalogue.qPochhammer (-X : R⟦X⟧) X (k + 1) =
          QAnalogue.qPochhammer (-X) X k * (1 + (X : R⟦X⟧) ^ (k + 1)) := by
        rw [QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_succ']
      have h1sub : invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1 =
          1 - (X : R⟦X⟧) ^ (k + 1) * invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1 := by
        calc invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1
            = (1 + (X : R⟦X⟧) ^ (k + 1)) * invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1 -
                (X : R⟦X⟧) ^ (k + 1) * invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1 := by ring
          _ = _ := by rw [PowerSeries.mul_invOfUnit _ 1 hcc_1]
      calc w k = (X : R⟦X⟧) ^ (k * (k + 1) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-X) X k) 1 *
              invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1 := by
            dsimp only [w]
            rw [hpoch, ← invOfUnit_mul_invOfUnit_om hcc_k hcc_1, Nat.mul_comm (k + 1) k]
            ring
        _ = (X : R⟦X⟧) ^ (k * (k + 1) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-X) X k) 1 *
              (1 - (X : R⟦X⟧) ^ (k + 1) * invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) := by
            congr 1
        _ = (X : R⟦X⟧) ^ (k * (k + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-X) X k) 1 -
              (X : R⟦X⟧) ^ ((k + 1) * (k + 2) / 2) *
                invOfUnit (QAnalogue.qPochhammer (-X) X (k + 1)) 1 := by
            rw [hpoch, ← invOfUnit_mul_invOfUnit_om hcc_k hcc_1, ← tri_pred_add_self_om k,
              Nat.mul_comm (k + 1) k, pow_add (X : R⟦X⟧) (k * (k + 1) / 2) (k + 1)]
            ring
    let f : ℕ → R⟦X⟧ := fun i ↦
      (X : R⟦X⟧) ^ (i + 1) * invOfUnit (1 + (X : R⟦X⟧) ^ (i + 1)) 1
    have hico_tel : ∀ (g : ℕ → R⟦X⟧) {a b : ℕ}, a ≤ b →
        (∑ k ∈ Finset.Ico a b, (g k - g (k + 1))) = g a - g b := by
      intro g a b hab
      induction hab with
      | refl => simp
      | @step m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    have hfin_swap : (∑ k ∈ Finset.range B, w k * S k) =
        (∑ i ∈ Finset.range B, (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1) -
        (∑ i ∈ Finset.range B, f i) *
          ((X : R⟦X⟧) ^ (B * (B + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-X) X B) 1) := by
      have hswap : (∑ k ∈ Finset.range B, w k * S k) =
          ∑ i ∈ Finset.range B, f i * ∑ k ∈ Finset.Ico i B, w k := by
        dsimp only [S, f]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun p _ ↦ mul_comm _ _)
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          omega
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          omega
      rw [hswap]
      have htel_sum : ∀ i ∈ Finset.range B,
          f i * ∑ k ∈ Finset.Ico i B, w k =
            (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1 -
            f i * ((X : R⟦X⟧) ^ (B * (B + 1) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-X) X B) 1) := by
        intro i hi
        have hiB : i ≤ B := Nat.le_of_lt (Finset.mem_range.mp hi)
        rw [Finset.sum_congr rfl fun k _ ↦ hwtel k, hico_tel _ hiB, mul_sub]
        congr 1
        have hcc_i : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-X : R⟦X⟧) X i) = 1 :=
          cc_qPochhammer_ds (by simp) i
        have hcc_1 : PowerSeries.constantCoeff (1 + (X : R⟦X⟧) ^ (i + 1)) = 1 := by simp
        have hpoch : QAnalogue.qPochhammer (-X : R⟦X⟧) X (i + 1) =
            QAnalogue.qPochhammer (-X) X i * (1 + (X : R⟦X⟧) ^ (i + 1)) := by
          rw [QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_succ']
        have hexp : i + 1 + i * (i + 1) / 2 = (i + 1) * (i + 2) / 2 := by
          rw [add_comm (i + 1), Nat.mul_comm i (i + 1)]
          exact tri_pred_add_self_om i
        dsimp only [f]
        rw [hpoch, ← invOfUnit_mul_invOfUnit_om hcc_i hcc_1, ← hexp, pow_add]
        ring
      rw [Finset.sum_congr rfl htel_sum, Finset.sum_sub_distrib, Finset.sum_mul]
    have hd2' : (X : R⟦X⟧) ^ B ∣
        (∑ i ∈ Finset.range B, (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1) -
        ∑' i : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1 := by
      rw [hR1_tail.tsum_eq]; exact hd2
    have hd3 : (X : R⟦X⟧) ^ (d + 1) ∣ (∑ i ∈ Finset.range B, f i) *
        ((X : R⟦X⟧) ^ (B * (B + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-X) X B) 1) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (le_tri_ds B)) _) _
    have hcomb : (∑' k : ℕ, w k * S k) -
          (∑' i : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1) =
        -((∑ k ∈ Finset.range B, w k * S k) - ∑' k : ℕ, w k * S k) +
          ((∑ i ∈ Finset.range B, (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1) -
            ∑' i : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (i + 2) / 2) *
              invOfUnit (QAnalogue.qPochhammer (-X) X (i + 1)) 1) -
          (∑ i ∈ Finset.range B, f i) *
            ((X : R⟦X⟧) ^ (B * (B + 1) / 2) * invOfUnit (QAnalogue.qPochhammer (-X) X B) 1) := by
      rw [hfin_swap]; ring
    rw [hcomb]
    exact dvd_sub (dvd_add (dvd_neg.mpr hd1) hd2') hd3
  rw [hsplit, hdual, hswap_eq, hsum_w.tsum_eq, sub_add_cancel]

end AuxHelpers

/-! ### Main Theorems of Section 2 (`arXiv:2409.06121v2`) -/

section MainTheorems

variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- **Theorem 2.1**:
`\overline{M}(q) = \overline{P}(q)(2 - R(q))`. -/
theorem restrictedOmexSeries_eq :
    restrictedOmexSeries R = overpartitionSeries R * (2 - ramanujanR1 R) := by
  rw [restrictedOmexSeries_eq_tsum, ramanujanR1_def]
  congr 1
  have h1 : HasSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ ((m + 1) * m / 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) 1 := by
    have hg := hasSum_shift_one_ds
      (hasSum_qPochhammer_neg_mul_left_mul_pow_tri (1 : R⟦X⟧))
      (fun d ↦ ⟨d + 2, fun m hm ↦ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (le_mul_pred_div_two_om hm)) _) _⟩)
    simp only [pow_zero, one_pow, one_mul, Nat.zero_sub, Nat.zero_mul, Nat.zero_div,
      QAnalogue.qPochhammer_zero, invOfUnit_one_om, mul_one, add_sub_cancel_left] at hg
    convert hg using 2; funext m; simp
  have h2 : HasSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)
      ((∑' n : ℕ, (X : R⟦X⟧) ^ (n * (n + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X n) 1) - 1) := by
    have hR := (summable_of_X_pow_dvd_ds (f := fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X n) 1) fun d ↦ ⟨d + 1, fun n hn ↦
      dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_ds n; omega)) _⟩).hasSum
    have hg := hasSum_shift_one_ds hR
      (fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left
        (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_ds n; omega)) _⟩)
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, QAnalogue.qPochhammer_zero,
      invOfUnit_one_om, mul_one] at hg
    exact hg
  have hsub := hasSum_sub_of_X_pow_dvd_om h1 h2
    (fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_pred_om m; omega)) _⟩)
    (fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (le_succ_mul_add_two_div_two_om hm)) _⟩)
  have hcongr : (fun m : ℕ ↦ (X : R⟦X⟧) ^ ((m + 1) * m / 2) *
        (1 - (X : R⟦X⟧) ^ (m + 1)) *
        invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) =
      fun m : ℕ ↦ (X : R⟦X⟧) ^ ((m + 1) * m / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1 -
        (X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1 := by
    funext m
    rw [← tri_pred_add_self_om m, pow_add]
    ring
  rw [hcongr, hsub.tsum_eq]
  ring

/-- **Theorem 2.1** (second form of `R(q)`):
`\overline{M}(q) = \overline{P}(q)\left(2 -
\left(1 + \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q)_{n-1}\right)\right)`. -/
theorem restrictedOmexSeries_eq_ramanujanR2 :
    restrictedOmexSeries R = overpartitionSeries R * (2 - ramanujanR2 R) := by
  rw [restrictedOmexSeries_eq, ramanujanR1_eq_ramanujanR2]

/-- **Theorem 2.1** (Gupta's third form of `R(q)`):
`\overline{M}(q) = \overline{P}(q)\left(2 - \left((q)_\infty +
2(q)_\infty \sum_{n=1}^{\infty} \frac{q^n}{(q)_n(1+q^n)}\right)\right)`. -/
theorem restrictedOmexSeries_eq_ramanujanR3 :
    restrictedOmexSeries R = overpartitionSeries R * (2 - ramanujanR3 R) := by
  rw [restrictedOmexSeries_eq, ramanujanR1_eq_ramanujanR3]

/-- **Theorem 2.2**:
`\overline{M}_o(q) = \overline{P}_o(q)(1 - F(-q))`. -/
theorem restrictedOmoexSeries_eq :
    restrictedOmoexSeries R = oddOverpartitionSeries R * (1 - companionFNeg R) := by
  rw [restrictedOmoexSeries_eq_tsum, (hasSum_qPochhammer_neg_odd_sub_one_sub R).tsum_eq]

/-- **Theorem 2.2** (rescaled form `F(-q) = \mathrm{rescale}(-1)(F(q))`):
`\overline{M}_o(q) = \overline{P}_o(q)(1 - \mathrm{rescale}(-1)(F(q)))`. -/
theorem restrictedOmoexSeries_eq_rescale :
    restrictedOmoexSeries R =
      oddOverpartitionSeries R * (1 - PowerSeries.rescale (-1 : R) (companionF R)) := by
  rw [restrictedOmoexSeries_eq, rescale_neg_one_companionF]

/-- **Theorem 2.3**:
`\widetilde{M}(q) = \overline{P}(q)(f_0(q) - 1)`. -/
theorem restrictedTildeOmexSeries_eq :
    restrictedTildeOmexSeries R = overpartitionSeries R * (mockThetaF0 R - 1) := by
  rw [restrictedTildeOmexSeries_eq_tsum, mockThetaF0_def]
  congr 1
  have hF0 := (summable_of_X_pow_dvd_ds (f := fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) X n) 1) fun d ↦ ⟨d + 1, fun n hn ↦
    dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _⟩).hasSum
  have hg := hasSum_shift_one_ds hF0
    (fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _⟩)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
    QAnalogue.qPochhammer_zero, invOfUnit_one_om, mul_one] at hg
  exact hg.tsum_eq

/-- **Theorem 2.4**:
`\widetilde{M}_o(q) = q \overline{P}_o(q) F_1(-q)`. -/
theorem restrictedTildeOmoexSeries_eq :
    restrictedTildeOmoexSeries R = X * oddOverpartitionSeries R * mockThetaCapF1Neg R := by
  rw [restrictedTildeOmoexSeries_eq_tsum, mockThetaCapF1Neg_def]

/-- **Theorem 2.4** (rescaled form `F_1(-q) = \mathrm{rescale}(-1)(F_1(q))`):
`\widetilde{M}_o(q) = q \overline{P}_o(q) \mathrm{rescale}(-1)(F_1(q))`. -/
theorem restrictedTildeOmoexSeries_eq_rescale :
    restrictedTildeOmoexSeries R =
      X * oddOverpartitionSeries R * PowerSeries.rescale (-1 : R) (mockThetaCapF1 R) := by
  rw [restrictedTildeOmoexSeries_eq, rescale_neg_one_mockThetaCapF1]

/-- **Theorem 2.5** (characteristic-free form with `n = 0` separated):
`\sigma\overline{M}(q) = \overline{P}(q)\left(R(q) - (q)_\infty \left(G_0(q) + 2 \sum_{n=1}^{\infty}
\frac{q^n}{(q)_n(1+q^n)} G_n(q)\right)\right)`, valid over any commutative ring `R` without
requiring `2` to be invertible. -/
theorem sigmaRestrictedOmexSeries_eq_split :
    sigmaRestrictedOmexSeries R =
      overpartitionSeries R *
        (ramanujanR1 R -
          pentagonalSeries R *
            (qSeriesTailG R 0 +
              2 * ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) *
                invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
                qSeriesTailG R (n + 1))) := by
  rw [sigmaRestrictedOmexSeries_eq_tsum]
  congr 1
  have hs1 := (summable_of_X_pow_dvd_ds (f := fun m : ℕ ↦ ((m + 1 : ℕ) : R) •
      ((X : R⟦X⟧) ^ ((m + 1) * m / 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)) fun d ↦ ⟨d + 1, fun m hm ↦
    dvd_smul_of_dvd_om ((m + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_pred_om m; omega)) _)⟩).hasSum
  have hs2 := (summable_of_X_pow_dvd_ds (f := fun m : ℕ ↦ ((m + 1 : ℕ) : R) •
      ((X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)) fun d ↦ ⟨d + 1, fun m hm ↦
    dvd_smul_of_dvd_om ((m + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (le_succ_mul_add_two_div_two_om hm)) _)⟩).hasSum
  have hsub := hasSum_sub_of_X_pow_dvd_om hs1 hs2
    (fun d ↦ ⟨d + 1, fun m hm ↦ dvd_smul_of_dvd_om ((m + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri_pred_om m; omega)) _)⟩)
    (fun d ↦ ⟨d + 1, fun m hm ↦ dvd_smul_of_dvd_om ((m + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (le_succ_mul_add_two_div_two_om hm)) _)⟩)
  have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - (X : R⟦X⟧) ^ (m + 1)) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ ((m + 1) * m / 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) -
        ((m + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) := by
    funext m
    rw [← tri_pred_add_self_om m, pow_add, mul_sub, mul_one, sub_mul, smul_sub]
    congr 2; ring
  rw [hcongr, hsub.tsum_eq, sum_nat_mul_qPochhammer_neg_mul_pow_tri_pred,
    sum_nat_mul_qPochhammer_neg_mul_pow_tri R]

/-- **Theorem 2.5**:
`\sigma\overline{M}(q) = \overline{P}(q)\left(R(q) - 2(q)_\infty \sum_{n=0}^{\infty}
\frac{q^n}{(q)_n(1+q^n)} G_n(q)\right)`. -/
theorem sigmaRestrictedOmexSeries_eq [Invertible (2 : R)] :
    sigmaRestrictedOmexSeries R =
      overpartitionSeries R *
        (ramanujanR1 R -
          2 * pentagonalSeries R *
            ∑' n : ℕ, (X : R⟦X⟧) ^ n *
              invOfUnit (QAnalogue.qPochhammer X X n * (1 + (X : R⟦X⟧) ^ n))
                (if n = 0 then unitOfInvertible (2 : R) else 1) *
              qSeriesTailG R n) := by
  rw [sigmaRestrictedOmexSeries_eq_split]
  congr 1
  -- Recombine `n = 0` (`G_0(q)`) and `n + 1` (`2 \sum_{n=1}^{\infty} ...`) into
  -- `2 \sum_{n=0}^{\infty} ...`.
  let term : ℕ → R⟦X⟧ := fun n ↦
    (X : R⟦X⟧) ^ n *
      invOfUnit (QAnalogue.qPochhammer X X n * (1 + (X : R⟦X⟧) ^ n))
        (if n = 0 then unitOfInvertible (2 : R) else 1) *
      qSeriesTailG R n
  have hG_sum := (summable_of_X_pow_dvd_ds (f := term) fun d ↦ ⟨d + 1, fun n hn ↦ by
    dsimp only [term]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hn) _) _⟩).hasSum
  have hG_tail := hasSum_shift_one_ds hG_sum
    (fun d ↦ ⟨d + 1, fun n hn ↦ by
      dsimp only [term]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hn) _) _⟩)
  have hG_succ : (fun n : ℕ ↦ term (n + 1)) =
      fun n : ℕ ↦ (X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
        qSeriesTailG R (n + 1) := by
    funext n; simp [term]
  rw [hG_succ] at hG_tail
  have hcc2 : PowerSeries.constantCoeff (2 : R⟦X⟧) = (unitOfInvertible (2 : R) : R) := by
    rw [← map_ofNat C 2, PowerSeries.constantCoeff_C]; rfl
  have h2_G0 : (2 : R⟦X⟧) * term 0 = qSeriesTailG R 0 := by
    have ht0 : term 0 = invOfUnit (2 : R⟦X⟧) (unitOfInvertible (2 : R)) * qSeriesTailG R 0 := by
      simp [term, one_add_one_eq_two]
    rw [ht0, ← mul_assoc, PowerSeries.mul_invOfUnit (2 : R⟦X⟧) (unitOfInvertible (2 : R)) hcc2,
      one_mul]
  rw [hG_tail.tsum_eq]
  change ramanujanR1 R -
      pentagonalSeries R * (qSeriesTailG R 0 + 2 * ((∑' n : ℕ, term n) - term 0)) =
    ramanujanR1 R - 2 * pentagonalSeries R * ∑' n : ℕ, term n
  calc ramanujanR1 R -
        pentagonalSeries R * (qSeriesTailG R 0 + 2 * ((∑' n : ℕ, term n) - term 0))
      = ramanujanR1 R -
          pentagonalSeries R * (qSeriesTailG R 0 - 2 * term 0 + 2 * ∑' n : ℕ, term n) := by ring
    _ = _ := by rw [h2_G0, sub_self, zero_add]; ring

/-- **Theorem 2.6**:
`\sigma\overline{M}_o(q) = \overline{P}_o(q)\left(1 + q \sum_{n=1}^{\infty} (-1)^n (q^2; q^2)_n q^n
H_n(q^2)\right)`. -/
theorem sigmaRestrictedHalfOmoexSeries_eq :
    sigmaRestrictedHalfOmoexSeries R =
      oddOverpartitionSeries R *
        (1 + (X : R⟦X⟧) * ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
          ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1)) := by
  rw [sigmaRestrictedHalfOmoexSeries_eq_tsum]
  congr 1
  have hs1 := (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ ((k + 1 : ℕ) : R) •
      ((X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)) fun d ↦ ⟨d + 1, fun k hk ↦
    dvd_smul_of_dvd_om ((k + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)⟩).hasSum
  have hs2 := (summable_of_X_pow_dvd_ds (f := fun k : ℕ ↦ ((k + 1 : ℕ) : R) •
      ((X : R⟦X⟧) ^ ((k + 1) ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)) fun d ↦ ⟨d + 1, fun k hk ↦
    dvd_smul_of_dvd_om ((k + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (show d + 1 ≤ (k + 1) ^ 2 by nlinarith)) _)⟩).hasSum
  have hsub := hasSum_sub_of_X_pow_dvd_om hs1 hs2
    (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_smul_of_dvd_om ((k + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)⟩)
    (fun d ↦ ⟨d + 1, fun k hk ↦ dvd_smul_of_dvd_om ((k + 1 : ℕ) : R) (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : R⟦X⟧) (show d + 1 ≤ (k + 1) ^ 2 by nlinarith)) _)⟩)
  have hcongr : (fun k : ℕ ↦ ((k + 1 : ℕ) : R) •
        ((X : R⟦X⟧) ^ (k ^ 2) * (1 - (X : R⟦X⟧) ^ (2 * k + 1)) *
          invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ (k ^ 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) -
        ((k + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ ((k + 1) ^ 2) *
            invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by
    funext k
    have hexp : k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 := by ring
    rw [← hexp, pow_add, mul_sub, mul_one, sub_mul, smul_sub]
    congr 2; ring
  rw [hcongr, hsub.tsum_eq, sum_nat_mul_qPochhammer_neg_odd_sq R,
    sum_nat_mul_qPochhammer_neg_odd_sq_succ R]
  ring

end MainTheorems

/-! ### Formal Counterexample Witnesses for Compiled Source Discrepancies -/

section ErrataWitnesses

/-- Counterexample witness at `n = 1` for Section 1.2 vs. Theorem 2.5 (Section 3.4):
the unrestricted sum `\sigma\mathrm{omex}(1) = 4` differs from the restricted sum
`\sum_{\pi \in \mathcal{A}(1)} \mathrm{omex}(\pi) = 2` appearing on the left-hand side of
Theorem 2.5. -/
theorem sigmaOmex_one_ne_sigmaRestrictedOmex_one :
    sigmaOmex 1 ≠ sigmaRestrictedOmex 1 := by
  rw [sigmaOmex_one, sigmaRestrictedOmex_one]
  decide

/-- Generating series separation at `[q^1]` between the unrestricted `\sigma\mathrm{omex}(n)` of
Section 1.2 and the restricted `\sigma\overline{M}(q)` of Theorem 2.5. -/
theorem sigmaOmexSeries_ne_sigmaRestrictedOmexSeries :
    sigmaOmexSeries ℤ ≠ sigmaRestrictedOmexSeries ℤ := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_sigmaOmexSeries, coeff_sigmaRestrictedOmexSeries, sigmaOmex_one,
    sigmaRestrictedOmex_one] at hc
  norm_num at hc

/-- Direct refutation of the literal unrestricted Theorem 2.5 identity (comparing the Section 1.2
unrestricted series `sigmaOmexSeries R` against the right-hand side of Theorem 2.5 at `[q^1]`,
where `4 ≠ 2` whenever `(2 : R) ≠ 0`). -/
theorem sigmaOmexSeries_ne_thm2_5_rhs (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    [Invertible (2 : R)] (h20 : (2 : R) ≠ 0) :
    sigmaOmexSeries R ≠
      overpartitionSeries R *
        (ramanujanR1 R -
          2 * pentagonalSeries R *
            ∑' n : ℕ, (X : R⟦X⟧) ^ n *
              invOfUnit (QAnalogue.qPochhammer X X n * (1 + (X : R⟦X⟧) ^ n))
                (if n = 0 then unitOfInvertible (2 : R) else 1) *
              qSeriesTailG R n) := by
  intro h
  rw [← sigmaRestrictedOmexSeries_eq R] at h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_sigmaOmexSeries, coeff_sigmaRestrictedOmexSeries, sigmaOmex_one,
    sigmaRestrictedOmex_one] at hc
  apply h20
  calc (2 : R) = (4 : R) - 2 := by norm_num
    _ = 0 := sub_eq_zero.mpr (by norm_num at hc ⊢; exact hc)

/-- Direct refutation of the literal unrestricted Theorem 2.5 identity in its characteristic-free
split form (valid in particular over `ℤ`, where `4 ≠ 2`). -/
theorem sigmaOmexSeries_ne_thm2_5_split_rhs (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (h20 : (2 : R) ≠ 0) :
    sigmaOmexSeries R ≠
      overpartitionSeries R *
        (ramanujanR1 R -
          pentagonalSeries R *
            (qSeriesTailG R 0 +
              2 * ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) *
                invOfUnit (QAnalogue.qPochhammer X X (n + 1) * (1 + (X : R⟦X⟧) ^ (n + 1))) 1 *
                qSeriesTailG R (n + 1))) := by
  intro h
  rw [← sigmaRestrictedOmexSeries_eq_split R] at h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_sigmaOmexSeries, coeff_sigmaRestrictedOmexSeries, sigmaOmex_one,
    sigmaRestrictedOmex_one] at hc
  apply h20
  calc (2 : R) = (4 : R) - 2 := by norm_num
    _ = 0 := sub_eq_zero.mpr (by norm_num at hc ⊢; exact hc)

/-- Counterexample witness at `n = 1` for Section 1.2 vs. Theorem 2.6 (Section 3.5):
the unrestricted sum `\sigma\mathrm{omoex}(1) = 6` differs from the half-shifted restricted odd
sum `\sum_{\pi \in \mathcal{A}_o(1)} \frac{\mathrm{omoex}(\pi) + 1}{2} = 2` appearing on the
left-hand side of Theorem 2.6. -/
theorem sigmaOmoex_one_ne_sigmaRestrictedHalfOmoex_one :
    sigmaOmoex 1 ≠ sigmaRestrictedHalfOmoex 1 := by
  rw [sigmaOmoex_one, sigmaRestrictedHalfOmoex_one]
  decide

/-- Generating series separation at `[q^1]` between the unrestricted `\sigma\mathrm{omoex}(n)` of
Section 1.2 and the half-shifted restricted `\sigma\overline{M}_o(q)` of Theorem 2.6. -/
theorem sigmaOmoexSeries_ne_sigmaRestrictedHalfOmoexSeries :
    sigmaOmoexSeries ℤ ≠ sigmaRestrictedHalfOmoexSeries ℤ := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_sigmaOmoexSeries, coeff_sigmaRestrictedHalfOmoexSeries, sigmaOmoex_one,
    sigmaRestrictedHalfOmoex_one] at hc
  norm_num at hc

/-- Direct refutation of the literal unrestricted Theorem 2.6 identity (comparing the Section 1.2
unrestricted series `sigmaOmoexSeries R` against the right-hand side of Theorem 2.6 at `[q^1]`,
where `6 ≠ 2` whenever `(4 : R) ≠ 0`). -/
theorem sigmaOmoexSeries_ne_thm2_6_rhs (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (h40 : (4 : R) ≠ 0) :
    sigmaOmoexSeries R ≠
      oddOverpartitionSeries R *
        (1 + (X : R⟦X⟧) * ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
          ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1)) := by
  intro h
  rw [← sigmaRestrictedHalfOmoexSeries_eq R] at h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_sigmaOmoexSeries, coeff_sigmaRestrictedHalfOmoexSeries, sigmaOmoex_one,
    sigmaRestrictedHalfOmoex_one] at hc
  apply h40
  calc (4 : R) = (6 : R) - 2 := by norm_num
    _ = 0 := sub_eq_zero.mpr (by norm_num at hc ⊢; exact hc)

/-- Direct witness showing that even with the `IsRestrictedOmoex` domain restriction, the
unshifted odd mex sum `sigmaRestrictedOmoexSeries R` still differs from the right-hand side of
Theorem 2.6 at `[q^1]` (`3 ≠ 2` whenever `Nontrivial R`), so the half-shift `(omoex(\pi)+1)/2`
is genuinely required. -/
theorem sigmaRestrictedOmoexSeries_ne_thm2_6_rhs (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [Nontrivial R] :
    sigmaRestrictedOmoexSeries R ≠
      oddOverpartitionSeries R *
        (1 + (X : R⟦X⟧) * ∑' n : ℕ, ((-1 : R) ^ (n + 1)) •
          ((X : R⟦X⟧) ^ (n + 1) * QAnalogue.qPochhammer (X ^ 2) (X ^ 2) (n + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (X : R⟦X⟧) ^ (2 * (i + 1)) * invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) 1)) := by
  intro h
  rw [← sigmaRestrictedHalfOmoexSeries_eq R] at h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_sigmaRestrictedOmoexSeries, coeff_sigmaRestrictedHalfOmoexSeries,
    sigmaRestrictedOmoex_one, sigmaRestrictedHalfOmoex_one] at hc
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = (3 : R) - 2 := by norm_num
      _ = 0 := sub_eq_zero.mpr (by norm_num at hc ⊢; exact hc)
  exact one_ne_zero h10

/-- Witness for Section 1.1 Example 1.4 (`\pi_3`): in an overpartition of `18` with parts
`7 + 7 + 3 + 1`, the set of overlined part sizes `S ⊆ {7, 3, 1}` can overline at most one
occurrence of `7`, and for `S = {7}` (`\overline{7} + 7 + 3 + 1`) we have `\mathrm{omoex} = 5`. -/
theorem example_pi3_single_overline_seven :
    IsOddOverpartition (⟨↑[7, 7, 3, 1], by simp, rfl⟩ : Nat.Partition 18) {7} ∧
      omoex ((⟨↑[7, 7, 3, 1], by simp, rfl⟩ : Nat.Partition 18), ({7} : Finset ℕ)) = 5 :=
  omoex_pi3

end ErrataWitnesses

end Papers.arxiv_2409_06121
