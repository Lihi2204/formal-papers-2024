module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe E. Shiff, Noah A. Rosenberg,
   "Enumeration of rooted binary perfect phylogenies", arXiv:2410.14915 (v1),
   https://arxiv.org/abs/2410.14915v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14915.SampleSizeAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Enclosure Bounds for Sample-Size Asymptotics (§3.3)

This module formalizes the four-decimal rational enclosure bounds for the asymptotic constants of
`Theorem 5` (, eq. ) in Section 3.3 of
Chloe E. Shiff and Noah A. Rosenberg, *"Enumeration of rooted binary perfect phylogenies"*
(`arXiv:2410.14915v1`):

- `BAsympRadius_sharp_bounds`, `BAsympRadius_bounds`: $r \in (0.306760, 0.306761) \subset
  (0.30675, 0.30685)$ ($r \approx 0.3068$).
- `inv_BAsympRadius_bounds`: $1 / r \in (3.25985, 3.25995)$ ($1/r \approx 3.2599$).
- `deriv_BSeries_sq_bounds`: $B'(r^2) \in (1.48705, 1.48715)$ ($B'(r^2) \approx 1.4871$).
- `BAsympConst_bounds`: $\gamma \in (1.24755, 1.24765)$ ($\gamma \approx 1.2476$).
- `b_asymp_prefactor_bounds`: $\gamma / (2\sqrt{\pi}) \in (0.35185, 0.35195)$
  ($\gamma / (2\sqrt{\pi}) \approx 0.3519$).

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 3.3 (, eq. ):
    `BAsympRadius_bounds`, `inv_BAsympRadius_bounds`, `deriv_BSeries_sq_bounds`,
    `BAsympConst_bounds`, `b_asymp_prefactor_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PowerSeries

namespace Papers.arxiv_2410_14915

private def bStep22 (rev : List ℕ) (k : ℕ) : List ℕ :=
  let next :=
    (2 + (List.zipWith (· * ·) rev rev.reverse.tail).sum +
      if k % 2 = 0 then rev.getD (k - 1 - k / 2) 0 else 0) / 2
  next :: rev

private def bRev22 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 0]
  | n + 2 => bStep22 (bRev22 (n + 1)) (n + 2)

private lemma sum_zipWith_eq {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) :
    ∀ (l₁ l₂ : List ℕ), l₂.length ≤ l₁.length →
      (List.zipWith f l₁ l₂).sum = ∑ j ∈ Finset.range l₂.length, f (l₁.getD j 0) (l₂.getD j 0)
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ_le_succ_iff] at h
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_eq f xs ys h, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]

private theorem bRev22_spec (n : ℕ) :
    (bRev22 n).length = n + 1 ∧ ∀ k ≤ n, (bRev22 n).getD (n - k) 0 = b k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨rfl, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simp [bRev22]
    | 1 =>
      refine ⟨rfl, fun k hk ↦ ?_⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [bRev22]
    | m + 2 =>
      obtain ⟨hlen, hget⟩ := ih (m + 1) (by omega)
      dsimp only [bRev22, bStep22]
      set rev := bRev22 (m + 1)
      refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · rw [show m + 2 - k = (m + 1 - k) + 1 by omega, List.getD_cons_succ]
        exact hget k (by omega)
      · rw [Nat.sub_self, List.getD_cons_zero]
        have h2 := two_mul_b_eq_add_two (s := m + 2) (by omega)
        have htail_len : rev.reverse.tail.length = m + 1 := by simp [hlen]
        have hdot : (List.zipWith (· * ·) rev rev.reverse.tail).sum =
            ∑ i ∈ Finset.Ico 1 (m + 2), b (m + 2 - i) * b i := by
          rw [sum_zipWith_eq (· * ·) rev rev.reverse.tail (by omega), htail_len,
            Finset.sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hj1 : rev.getD j 0 = b (m + 2 - (1 + j)) := by
            have h1 := hget (m + 1 - j) (by omega)
            rw [show m + 1 - (m + 1 - j) = j by omega] at h1
            rwa [show m + 2 - (1 + j) = m + 1 - j by omega]
          have hj2 : rev.reverse.tail.getD j 0 = b (1 + j) := by
            have hlen' : rev.length = m + 2 := hlen
            rw [List.getD_eq_getElem?_getD, List.getElem?_tail,
              List.getElem?_reverse (by omega : j + 1 < rev.length), hlen']
            have h1 := hget (1 + j) (by omega)
            rw [List.getD_eq_getElem?_getD] at h1
            rwa [show m + 2 - 1 - (j + 1) = m + 1 - (1 + j) by omega]
          rw [hj1, hj2]
        have hdiv : (if (m + 2) % 2 = 0 then rev.getD (m + 2 - 1 - (m + 2) / 2) 0 else 0) =
            if Even (m + 2) then b ((m + 2) / 2) else 0 := by
          by_cases hev : Even (m + 2)
          · have hmod : (m + 2) % 2 = 0 := Nat.even_iff.mp hev
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
            have h1 := hget ((m + 2) / 2) (by omega)
            rwa [show m + 2 - 1 - (m + 2) / 2 = m + 1 - (m + 2) / 2 by omega]
          · have hmod : (m + 2) % 2 ≠ 0 := fun h ↦ hev (Nat.even_iff.mpr h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
        rw [← hdot, ← hdiv] at h2
        rw [← h2, Nat.mul_div_cancel_left _ (by omega)]

private def bFast22 (k : ℕ) : ℕ :=
  (bRev22 22).getD (22 - k) 0

private lemma b_eq_bFast22 {k : ℕ} (hk : k ≤ 22) : b k = bFast22 k :=
  ((bRev22_spec 22).2 k hk).symm

private def BPart22Num (p q : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc (1 : ℕ) 22, bFast22 s * p ^ (2 * s) * q ^ (2 * (22 - s))

private def BpPart22Num (p q : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc (1 : ℕ) 22, s * bFast22 s * p ^ (2 * (s - 1)) * q ^ (2 * (22 - s))

private lemma rLo_num_lt :
    10 ^ 7 * (BPart22Num 7669 25000 * 17331 + 15338 * 25000 ^ 44) <
      9999999 * (25000 ^ 44 * 17331) := by
  decide +kernel

private lemma rHi_num_lt :
    1000000 ^ 44 * 693239 <
      BPart22Num 306761 1000000 * 693239 + 613522 * 1000000 ^ 44 := by
  decide +kernel

private lemma bpLo_num_lt :
    1487051 * 25000 ^ 42 < BpPart22Num 7669 25000 * 1000000 := by
  decide +kernel

private lemma bpHi_num_lt :
    BpPart22Num 306761 1000000 * 1000000 < 1487056 * 1000000 ^ 42 := by
  decide +kernel

private lemma sum_BPart22_eq {p q : ℕ} (hq : q ≠ 0) :
    (∑ s ∈ Finset.Icc (1 : ℕ) 22, (b s : ℝ) * (((p : ℝ) / q) ^ 2) ^ s) =
      (BPart22Num p q : ℝ) / (q : ℝ) ^ 44 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [BPart22Num, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  rw [b_eq_bFast22 hs.2, ← pow_mul, div_pow]
  push_cast
  have hexp : 2 * (22 - s) + 2 * s = 44 := by omega
  field_simp
  rw [← hexp, add_comm, pow_add]
  ring

private lemma sum_BpPart22_eq {p q : ℕ} (hq : q ≠ 0) :
    (∑ s ∈ Finset.Icc (1 : ℕ) 22, (s : ℝ) * (b s : ℝ) * (((p : ℝ) / q) ^ 2) ^ (s - 1)) =
      (BpPart22Num p q : ℝ) / (q : ℝ) ^ 42 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [BpPart22Num, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  rw [b_eq_bFast22 hs.2, ← pow_mul, div_pow]
  push_cast
  have hexp : 2 * (22 - s) + 2 * (s - 1) = 42 := by omega
  field_simp
  rw [← hexp, add_comm, pow_add]
  ring

private lemma sum_BPart22_le_BSeries {x : ℝ} (hx0 : 0 ≤ x) (hx13 : x ≤ 1 / 3) :
    (∑ s ∈ Finset.Icc (1 : ℕ) 22, (b s : ℝ) * (x ^ 2) ^ s) ≤ BSeries.evalAt (x ^ 2) := by
  have hx_norm : ‖x ^ 2‖ < 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    nlinarith
  have hs : Summable fun s : ℕ ↦ (b s : ℝ) * (x ^ 2) ^ s := by
    simpa [coeff_BSeries, smul_eq_mul] using
      (BSeries_onOpenDisc_one_fourth.hasSum_evalAt hx_norm).summable
  rw [BSeries_evalAt_eq_tsum]
  have hsub : Finset.Icc (1 : ℕ) 22 ⊆ Finset.range 23 := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  have hsum_le : (∑ s ∈ Finset.Icc (1 : ℕ) 22, (b s : ℝ) * (x ^ 2) ^ s) ≤
      ∑ s ∈ Finset.range 23, (b s : ℝ) * (x ^ 2) ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg x) s)
  exact hsum_le.trans (hs.sum_le_tsum (Finset.range 23) fun s _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg x) s))

private lemma BSeries_sub_sum_BPart22_le {x : ℝ} (hx0 : 0 ≤ x) (hx31 : x ≤ 31 / 100) :
    BSeries.evalAt (x ^ 2) -
        (∑ s ∈ Finset.Icc (1 : ℕ) 22, (b s : ℝ) * (x ^ 2) ^ s) ≤
      1 / 10 ^ 7 := by
  have hx_norm : ‖x ^ 2‖ < 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    nlinarith
  have hs : Summable fun s : ℕ ↦ (b s : ℝ) * (x ^ 2) ^ s := by
    simpa [coeff_BSeries, smul_eq_mul] using
      (BSeries_onOpenDisc_one_fourth.hasSum_evalAt hx_norm).summable
  rw [BSeries_evalAt_eq_tsum, ← hs.sum_add_tsum_nat_add 23]
  have hpart : (∑ s ∈ Finset.range 23, (b s : ℝ) * (x ^ 2) ^ s) =
      ∑ s ∈ Finset.Icc (1 : ℕ) 22, (b s : ℝ) * (x ^ 2) ^ s := by
    rw [Finset.sum_range_succ']
    simp only [b_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    erw [Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  rw [hpart, add_sub_cancel_left]
  have h4x2 : 4 * x ^ 2 ≤ (2 / 5 : ℝ) := by nlinarith
  have h4x2_nn : 0 ≤ 4 * x ^ 2 := by positivity
  have hgeom : Summable fun k : ℕ ↦ (2 / 5 : ℝ) ^ 23 * (2 / 5 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : (∑' k : ℕ, (b (k + 23) : ℝ) * (x ^ 2) ^ (k + 23)) ≤
      ∑' k : ℕ, (2 / 5 : ℝ) ^ 23 * (2 / 5 : ℝ) ^ k := by
    refine (hs.comp_injective (add_left_injective 23)).tsum_le_tsum (fun k ↦ ?_) hgeom
    have hb4 : (b (k + 23) : ℝ) ≤ (4 : ℝ) ^ (k + 23) := by exact_mod_cast b_le_four_pow (k + 23)
    calc (b (k + 23) : ℝ) * (x ^ 2) ^ (k + 23)
        ≤ (4 : ℝ) ^ (k + 23) * (x ^ 2) ^ (k + 23) :=
          mul_le_mul_of_nonneg_right hb4 (pow_nonneg (sq_nonneg x) _)
      _ = (4 * x ^ 2) ^ (k + 23) := by rw [← mul_pow]
      _ ≤ (2 / 5 : ℝ) ^ (k + 23) := pow_le_pow_left₀ h4x2_nn h4x2 (k + 23)
      _ = (2 / 5 : ℝ) ^ 23 * (2 / 5 : ℝ) ^ k := by rw [pow_add, mul_comm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail_le
  linarith [show (2 / 5 : ℝ) ^ 23 * (1 - 2 / 5 : ℝ)⁻¹ ≤ 1 / 10 ^ 7 by norm_num]

private lemma nat_add_23_mul_two_fifths_pow_le (k : ℕ) :
    ((k + 23 : ℕ) : ℝ) * (2 / 5 : ℝ) ^ k ≤ 23 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 24 : ℕ) : ℝ) * (2 / 5 : ℝ) ≤ ((k + 23 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      push_cast
      linarith
    calc ((k + 1 + 23 : ℕ) : ℝ) * (2 / 5 : ℝ) ^ (k + 1)
        = (((k + 24 : ℕ) : ℝ) * (2 / 5 : ℝ)) * (2 / 5 : ℝ) ^ k := by
          rw [show k + 1 + 23 = k + 24 by omega, pow_succ']
          ring
      _ ≤ (((k + 23 : ℕ) : ℝ) * (1 / 2 : ℝ)) * (2 / 5 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg (by norm_num) k)
      _ = (1 / 2 : ℝ) * (((k + 23 : ℕ) : ℝ) * (2 / 5 : ℝ) ^ k) := by ring
      _ ≤ (1 / 2 : ℝ) * (23 * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 23 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

private lemma deriv_BSeries_eq_tsum (u : ℝ) :
    (d⁄dX BSeries).evalAt u =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (b (n + 1) : ℝ) * u ^ n := by
  rw [PowerSeries.evalAt_def]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_derivative, coeff_BSeries, smul_eq_mul]
  push_cast
  ring

private lemma sum_BpPart22_le_deriv_BSeries {x : ℝ} (hx0 : 0 ≤ x) (hx13 : x ≤ 1 / 3) :
    (∑ s ∈ Finset.Icc (1 : ℕ) 22, (s : ℝ) * (b s : ℝ) * (x ^ 2) ^ (s - 1)) ≤
      (d⁄dX BSeries).evalAt (x ^ 2) := by
  have hx_norm : ‖x ^ 2‖ < 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    nlinarith
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (b (n + 1) : ℝ) * (x ^ 2) ^ n := by
    have h := (BSeries_onOpenDisc_one_fourth.derivative.hasSum_evalAt hx_norm).summable
    refine h.congr fun n ↦ ?_
    rw [coeff_derivative, coeff_BSeries, smul_eq_mul]
    push_cast
    ring
  rw [deriv_BSeries_eq_tsum]
  have hpart : (∑ s ∈ Finset.Icc (1 : ℕ) 22, (s : ℝ) * (b s : ℝ) * (x ^ 2) ^ (s - 1)) =
      ∑ n ∈ Finset.range 22, ((n + 1 : ℕ) : ℝ) * (b (n + 1) : ℝ) * (x ^ 2) ^ n := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    erw [Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm 1 n, Nat.add_sub_cancel]
  rw [hpart]
  exact hs.sum_le_tsum (Finset.range 22) fun n _ ↦ by positivity

private lemma deriv_BSeries_sub_sum_BpPart22_le {x : ℝ} (hx0 : 0 ≤ x) (hx31 : x ≤ 31 / 100) :
    (d⁄dX BSeries).evalAt (x ^ 2) -
        (∑ s ∈ Finset.Icc (1 : ℕ) 22, (s : ℝ) * (b s : ℝ) * (x ^ 2) ^ (s - 1)) ≤
      1 / 10 ^ 6 := by
  have hx_norm : ‖x ^ 2‖ < 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    nlinarith
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (b (n + 1) : ℝ) * (x ^ 2) ^ n := by
    have h := (BSeries_onOpenDisc_one_fourth.derivative.hasSum_evalAt hx_norm).summable
    refine h.congr fun n ↦ ?_
    rw [coeff_derivative, coeff_BSeries, smul_eq_mul]
    push_cast
    ring
  rw [deriv_BSeries_eq_tsum, ← hs.sum_add_tsum_nat_add 22]
  have hpart : (∑ n ∈ Finset.range 22, ((n + 1 : ℕ) : ℝ) * (b (n + 1) : ℝ) * (x ^ 2) ^ n) =
      ∑ s ∈ Finset.Icc (1 : ℕ) 22, (s : ℝ) * (b s : ℝ) * (x ^ 2) ^ (s - 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    erw [Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm 1 n, Nat.add_sub_cancel]
  rw [hpart, add_sub_cancel_left]
  have h4x2 : 4 * x ^ 2 ≤ (2 / 5 : ℝ) := by nlinarith
  have h4x2_nn : 0 ≤ 4 * x ^ 2 := by positivity
  have hgeom : Summable fun k : ℕ ↦ (92 * (2 / 5 : ℝ) ^ 22) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : (∑' k : ℕ, ((k + 22 + 1 : ℕ) : ℝ) * (b (k + 22 + 1) : ℝ) *
      (x ^ 2) ^ (k + 22)) ≤
      ∑' k : ℕ, (92 * (2 / 5 : ℝ) ^ 22) * (1 / 2 : ℝ) ^ k := by
    refine (hs.comp_injective (add_left_injective 22)).tsum_le_tsum (fun k ↦ ?_) hgeom
    have hb4 : (b (k + 22 + 1) : ℝ) ≤ (4 : ℝ) ^ (k + 22 + 1) := by
      exact_mod_cast b_le_four_pow (k + 22 + 1)
    have hpow4 : (4 : ℝ) ^ (k + 22 + 1) * (x ^ 2) ^ (k + 22) = 4 * (4 * x ^ 2) ^ (k + 22) := by
      rw [pow_succ', mul_pow]
      ring
    have hpow_le : (4 * x ^ 2) ^ (k + 22) ≤ (2 / 5 : ℝ) ^ 22 * (2 / 5 : ℝ) ^ k := by
      calc (4 * x ^ 2) ^ (k + 22)
          ≤ (2 / 5 : ℝ) ^ (k + 22) := pow_le_pow_left₀ h4x2_nn h4x2 (k + 22)
        _ = (2 / 5 : ℝ) ^ 22 * (2 / 5 : ℝ) ^ k := by rw [pow_add, mul_comm]
    calc ((k + 22 + 1 : ℕ) : ℝ) * (b (k + 22 + 1) : ℝ) * (x ^ 2) ^ (k + 22)
        ≤ ((k + 23 : ℕ) : ℝ) * ((4 : ℝ) ^ (k + 22 + 1) * (x ^ 2) ^ (k + 22)) := by
          rw [show k + 22 + 1 = k + 23 by omega, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hb4 (pow_nonneg (sq_nonneg x) _))
            (Nat.cast_nonneg _)
      _ = 4 * ((k + 23 : ℕ) : ℝ) * (4 * x ^ 2) ^ (k + 22) := by
          rw [hpow4]
          ring
      _ ≤ 4 * (2 / 5 : ℝ) ^ 22 * (((k + 23 : ℕ) : ℝ) * (2 / 5 : ℝ) ^ k) := by
          calc 4 * ((k + 23 : ℕ) : ℝ) * (4 * x ^ 2) ^ (k + 22)
              ≤ 4 * ((k + 23 : ℕ) : ℝ) * ((2 / 5 : ℝ) ^ 22 * (2 / 5 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 4 * (2 / 5 : ℝ) ^ 22 * (((k + 23 : ℕ) : ℝ) * (2 / 5 : ℝ) ^ k) := by ring
      _ ≤ 4 * (2 / 5 : ℝ) ^ 22 * (23 * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (nat_add_23_mul_two_fifths_pow_le k) (by positivity)
      _ = (92 * (2 / 5 : ℝ) ^ 22) * (1 / 2 : ℝ) ^ k := by ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail_le
  linarith [show (92 * (2 / 5 : ℝ) ^ 22) * (1 - 1 / 2 : ℝ)⁻¹ ≤ 1 / 10 ^ 6 by norm_num]

/-- Sharp six-decimal bracket for the dominant singularity `r = BAsympRadius`:
`0.306760 < BAsympRadius < 0.306761`. -/
theorem BAsympRadius_sharp_bounds :
    (306760 / 1000000 : ℝ) < BAsympRadius ∧ BAsympRadius < (306761 / 1000000 : ℝ) := by
  let xLo : ℝ := 7669 / 25000
  let xHi : ℝ := 306761 / 1000000
  have hxLo_eq : (306760 / 1000000 : ℝ) = xLo := by norm_num [xLo]
  have hxLo_mem : xLo ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by norm_num [xLo], by norm_num [xLo]⟩
  have hxHi_mem : xHi ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by norm_num [xHi], by norm_num [xHi]⟩
  have hLo_cf : charFunReal xLo < 1 := by
    have htail := BSeries_sub_sum_BPart22_le (x := xLo) (by norm_num [xLo]) (by norm_num [xLo])
    have hpart := sum_BPart22_eq (p := 7669) (q := 25000) (by decide)
    have hxLo_cast : ((7669 : ℕ) : ℝ) / ((25000 : ℕ) : ℝ) = xLo := by norm_num [xLo]
    rw [hxLo_cast] at hpart
    have hdiv_lt :
        (BPart22Num 7669 25000 : ℝ) / ((25000 : ℕ) : ℝ) ^ 44 + (15338 : ℝ) / 17331 <
          (9999999 : ℝ) / 10 ^ 7 := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast rLo_num_lt
    rw [← hpart] at hdiv_lt
    have hrat_eq : 2 * xLo / (1 - xLo) = (15338 : ℝ) / 17331 := by norm_num [xLo]
    rw [charFunReal_def, hrat_eq]
    linarith
  have hHi_cf : 1 < charFunReal xHi := by
    have hxHi_cast : ((306761 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = xHi := by norm_num [xHi]
    have hle := sum_BPart22_le_BSeries (x := ((306761 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ))
      (by positivity) (by norm_num)
    rw [sum_BPart22_eq (p := 306761) (q := 1000000) (by decide), hxHi_cast] at hle
    have hdiv_lt : (1 : ℝ) <
        (BPart22Num 306761 1000000 : ℝ) / ((1000000 : ℕ) : ℝ) ^ 44 + (613522 : ℝ) / 693239 := by
      rw [div_add_div _ _ (by positivity) (by positivity), one_lt_div (by positivity)]
      exact_mod_cast rHi_num_lt
    have hrat_eq : 2 * xHi / (1 - xHi) = (613522 : ℝ) / 693239 := by norm_num [xHi]
    rw [charFunReal_def, hrat_eq]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hxLo_eq]
    by_contra hle
    push Not at hle
    have hmono := charFunReal_strictMonoOn.monotoneOn BAsympRadius_spec.1 hxLo_mem hle
    linarith [BAsympRadius_spec.2]
  · by_contra hle
    push Not at hle
    have hmono := charFunReal_strictMonoOn.monotoneOn hxHi_mem BAsympRadius_spec.1 hle
    linarith [BAsympRadius_spec.2]

/-- Four-decimal rounding bound for the dominant singularity `r ≈ 0.3068` in `Theorem 5`. -/
theorem BAsympRadius_bounds :
    (30675 / 100000 : ℝ) < BAsympRadius ∧ BAsympRadius < (30685 / 100000 : ℝ) := by
  have h := BAsympRadius_sharp_bounds
  constructor <;> linarith

/-- Four-decimal rounding bound for the exponential growth factor `1 / r ≈ 3.2599` in `Theorem 5`
(, eq. ). -/
theorem inv_BAsympRadius_bounds :
    (325985 / 100000 : ℝ) < 1 / BAsympRadius ∧ 1 / BAsympRadius < (325995 / 100000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := BAsympRadius_sharp_bounds
  have hr0 := BAsympRadius_pos
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) / (306761 / 1000000 : ℝ) < 1 / BAsympRadius :=
      one_div_lt_one_div_of_lt hr0 hhi
    linarith [show (325985 / 100000 : ℝ) < 1 / (306761 / 1000000 : ℝ) by norm_num]
  · have h2 : 1 / BAsympRadius < (1 : ℝ) / (306760 / 1000000 : ℝ) :=
      one_div_lt_one_div_of_lt (by norm_num) hlo
    linarith [show (1 : ℝ) / (306760 / 1000000 : ℝ) < 325995 / 100000 by norm_num]

private lemma deriv_BSeries_monoOn :
    MonotoneOn (d⁄dX BSeries).evalAt (Set.Ico (0 : ℝ) (1 / 4)) := by
  intro x hx y hy hxy
  exact PowerSeries.evalAt_mono BSeries_onOpenDisc_one_fourth.derivative hx.1 hxy hy.2

private lemma deriv_BSeries_sq_sharp_bounds :
    (1487051 / 1000000 : ℝ) < (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) ∧
      (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) < (1487057 / 1000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := BAsympRadius_sharp_bounds
  let xLo : ℝ := 7669 / 25000
  let xHi : ℝ := 306761 / 1000000
  have hxLo_eq : (306760 / 1000000 : ℝ) = xLo := by norm_num [xLo]
  have hxHi_eq : (306761 / 1000000 : ℝ) = xHi := by norm_num [xHi]
  have hlo' : xLo < BAsympRadius := hxLo_eq ▸ hlo
  have hhi' : BAsympRadius < xHi := hxHi_eq ▸ hhi
  have hxLo_sq_mem : xLo ^ 2 ∈ Set.Ico (0 : ℝ) (1 / 4) :=
    ⟨sq_nonneg xLo, by norm_num [xLo]⟩
  have hr_sq_mem : BAsympRadius ^ 2 ∈ Set.Ico (0 : ℝ) (1 / 4) :=
    ⟨sq_nonneg BAsympRadius, by
      have := BAsympRadius_lt_one_third
      have := BAsympRadius_pos
      nlinarith⟩
  have hxHi_sq_mem : xHi ^ 2 ∈ Set.Ico (0 : ℝ) (1 / 4) :=
    ⟨sq_nonneg xHi, by norm_num [xHi]⟩
  have hsq_le1 : xLo ^ 2 ≤ BAsympRadius ^ 2 := by nlinarith [show (0 : ℝ) ≤ xLo by norm_num [xLo]]
  have hsq_le2 : BAsympRadius ^ 2 ≤ xHi ^ 2 := by nlinarith [BAsympRadius_pos]
  have hmono1 := deriv_BSeries_monoOn hxLo_sq_mem hr_sq_mem hsq_le1
  have hmono2 := deriv_BSeries_monoOn hr_sq_mem hxHi_sq_mem hsq_le2
  have hxLo_cast : ((7669 : ℕ) : ℝ) / ((25000 : ℕ) : ℝ) = xLo := by norm_num [xLo]
  have hxHi_cast : ((306761 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = xHi := by norm_num [xHi]
  have hpart_lo := sum_BpPart22_le_deriv_BSeries (x := ((7669 : ℕ) : ℝ) / ((25000 : ℕ) : ℝ))
    (by positivity) (by norm_num)
  rw [sum_BpPart22_eq (p := 7669) (q := 25000) (by decide), hxLo_cast] at hpart_lo
  have hbp_lo : (1487051 / 1000000 : ℝ) <
      (BpPart22Num 7669 25000 : ℝ) / ((25000 : ℕ) : ℝ) ^ 42 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast bpLo_num_lt
  have htail_hi := deriv_BSeries_sub_sum_BpPart22_le
    (x := ((306761 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ)) (by positivity) (by norm_num)
  rw [sum_BpPart22_eq (p := 306761) (q := 1000000) (by decide), hxHi_cast] at htail_hi
  have hbp_hi : (BpPart22Num 306761 1000000 : ℝ) / ((1000000 : ℕ) : ℝ) ^ 42 <
      1487056 / 1000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast bpHi_num_lt
  refine ⟨(hbp_lo.trans_le hpart_lo).trans_le hmono1, hmono2.trans_lt ?_⟩
  calc (d⁄dX BSeries).evalAt (xHi ^ 2)
      ≤ (BpPart22Num 306761 1000000 : ℝ) / ((1000000 : ℕ) : ℝ) ^ 42 + 1 / 10 ^ 6 :=
        sub_le_iff_le_add'.mp htail_hi
    _ < 1487056 / 1000000 + 1 / 10 ^ 6 := add_lt_add_left hbp_hi _
    _ = 1487057 / 1000000 := by norm_num

/-- Four-decimal rounding bound for $B'(r^2) \approx 1.4871$ in the proof of `Theorem 5`. -/
theorem deriv_BSeries_sq_bounds :
    (148705 / 100000 : ℝ) < (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) ∧
      (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) < (148715 / 100000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := deriv_BSeries_sq_sharp_bounds
  exact ⟨by linarith, by linarith⟩

private lemma BAsympConst_sharp_bounds :
    (124758 / 100000 : ℝ) < BAsympConst ∧ BAsympConst < (124761 / 100000 : ℝ) := by
  obtain ⟨hr_lo, hr_hi⟩ := BAsympRadius_sharp_bounds
  obtain ⟨hbp_lo, hbp_hi⟩ := deriv_BSeries_sq_sharp_bounds
  have hr0 := BAsympRadius_pos
  have hr12 := BAsympRadius_mem_Ioo.2
  have h1r_lo : (1 - (306761 / 1000000 : ℝ)) ^ 2 < (1 - BAsympRadius) ^ 2 := by nlinarith
  have h1r_hi : (1 - BAsympRadius) ^ 2 < (1 - (306760 / 1000000 : ℝ)) ^ 2 := by nlinarith
  have hinv_lo : 1 / (1 - (306760 / 1000000 : ℝ)) ^ 2 < 1 / (1 - BAsympRadius) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) h1r_hi
  have hinv_hi : 1 / (1 - BAsympRadius) ^ 2 < 1 / (1 - (306761 / 1000000 : ℝ)) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) h1r_lo
  have hprod_lo : (306760 / 1000000 : ℝ) * (1487051 / 1000000) <
      BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) := by
    nlinarith
  have hprod_hi : BAsympRadius * (d⁄dX BSeries).evalAt (BAsympRadius ^ 2) <
      (306761 / 1000000 : ℝ) * (1487057 / 1000000) := by
    nlinarith
  have hsq_lo : (124758 / 100000 : ℝ) ^ 2 < BAsympConst ^ 2 := by
    rw [BAsympConst_sq]
    have hnum : (124758 / 100000 : ℝ) ^ 2 <
        2 * (306760 / 1000000) *
          ((306760 / 1000000) * (1487051 / 1000000) + 1 / (1 - 306760 / 1000000) ^ 2) := by
      norm_num
    nlinarith
  have hsq_hi : BAsympConst ^ 2 < (124761 / 100000 : ℝ) ^ 2 := by
    rw [BAsympConst_sq]
    have hnum : 2 * (306761 / 1000000 : ℝ) *
        ((306761 / 1000000) * (1487057 / 1000000) + 1 / (1 - 306761 / 1000000) ^ 2) <
        (124761 / 100000) ^ 2 := by
      norm_num
    nlinarith
  have hγ0 := BAsympConst_pos
  constructor <;> nlinarith

/-- Four-decimal rounding bound for $\gamma \approx 1.2476$ in `Theorem 5`. -/
theorem BAsympConst_bounds :
    (124755 / 100000 : ℝ) < BAsympConst ∧ BAsympConst < (124765 / 100000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := BAsympConst_sharp_bounds
  exact ⟨by linarith, by linarith⟩

/-- Four-decimal rounding bound for the leading prefactor $\gamma / (2\sqrt{\pi}) \approx 0.3519$
in `Theorem 5` (, eq. ). -/
theorem b_asymp_prefactor_bounds :
    (35185 / 100000 : ℝ) < BAsympConst / (2 * Real.sqrt Real.pi) ∧
      BAsympConst / (2 * Real.sqrt Real.pi) < (35195 / 100000 : ℝ) := by
  obtain ⟨hγ_lo, hγ_hi⟩ := BAsympConst_sharp_bounds
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq_pi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_lo : (1.77245 : ℝ) < Real.sqrt Real.pi := by nlinarith
  have hsqrt_hi : Real.sqrt Real.pi < (1.7725 : ℝ) := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (124758 / 100000 : ℝ) / (2 * 1.7725) < BAsympConst / (2 * Real.sqrt Real.pi) :=
      div_lt_div₀ hγ_lo (by linarith) (by positivity) (by positivity)
    exact lt_trans (by norm_num) h1
  · have h2 : BAsympConst / (2 * Real.sqrt Real.pi) < (124761 / 100000 : ℝ) / (2 * 1.77245) :=
      div_lt_div₀ hγ_hi (by linarith) (by positivity) (by positivity)
    exact lt_trans h2 (by norm_num)

end Papers.arxiv_2410_14915
