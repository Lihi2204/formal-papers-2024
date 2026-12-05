module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos,
"Shadowing and Stability of Non-Invertible p-adic Dynamics", arXiv:2408.04779 (2026-04-29),
https://arxiv.org/abs/2408.04779. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_04779.Examples

import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Independence Counterexample $R_3$ and Unstable Scaling Contraction

Concrete counterexamples from Section 3 illustrating:
1. $R_3$ on $\mathbb{Z}_p$ and $\mathbb{Q}_p$: a left-invertible bi-Lipschitz contraction with open
   image that is not $p$-scaling.
2. The left-invertible $p$-scaling contraction $R(x) = p \{x\}_p + p \sum_{i=0}^\infty a_i(x)
   p^{2i}$ on $\mathbb{Z}_p$ and $\mathbb{Q}_p$, which is neither open nor bi-Lipschitz and fails
   Lipschitz structural stability.

## Main declarations

- `Dynamics.PadicNonInvertible.exampleR3Int`, `Dynamics.PadicNonInvertible.exampleR3`,
  `Dynamics.PadicNonInvertible.exampleR3Int_properties`,
  `Dynamics.PadicNonInvertible.exampleR3_properties`
- `Dynamics.PadicNonInvertible.exampleScalingUnstableInt`,
  `Dynamics.PadicNonInvertible.exampleScalingUnstable`,
  `Dynamics.PadicNonInvertible.exampleScalingUnstableInt_properties`,
  `Dynamics.PadicNonInvertible.exampleScalingUnstable_properties`

## Source correspondence

- `arXiv:2408.04779` (compiled `.tex`): Section 3 (`\label{Sec_Main Results}`,
  counterexample $R_3$ and the `example` environment following Theorem
  `\label{Theor3_Contractions in p-adics}`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology

namespace Dynamics.PadicNonInvertible

section LocalHelpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_pos_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos

private lemma p_gt_one_real : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt

private lemma inv_p_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr p_pos_real

private lemma inv_p_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p_gt_one_real

private lemma norm_p_mul_padicFract_sub_ge_one {x y : ℚ_[p]} (h : padicFract x ≠ padicFract y) :
    1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ := by
  rw [norm_mul, Padic.norm_p]
  calc (1 : ℝ) = (p : ℝ)⁻¹ * p := (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm
    _ ≤ (p : ℝ)⁻¹ * ‖padicFract x - padicFract y‖ :=
        mul_le_mul_of_nonneg_left (norm_padicFract_sub_ge_p h) inv_p_pos.le

end LocalHelpers

/-! ### Counterexample $R_3$ (bi-Lipschitz with open image, not $p$-scaling) -/

section CounterexampleR3

private lemma digit_pow_p {p : ℕ} [hp : Fact p.Prime] (k j : ℕ) :
    ((p : ℤ_[p]) ^ k).digit j = if j = k then 1 else 0 := by
  have heq : (p : ℤ_[p]) ^ k =
      ∑' n : ℕ, ((if n = k then 1 else 0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
    rw [tsum_eq_single k (fun b hb ↦ by simp [hb])]; simp
  rw [heq]; exact PadicInt.digit_tsum_natCast_mul_pow (fun n ↦ by
    split_ifs
    · exact hp.out.one_lt
    · exact hp.out.pos) j

/-- Digit pair-swap involution $\sum_{i=0}^\infty (a_{2i+1}(u) p^{2i} + a_{2i}(u) p^{2i+1})$ on
$\mathbb{Z}_p$ used in $R_3$. -/
private noncomputable def swapParity (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  ∑' i : ℕ, ((if Even i then u.digit (i + 1) else u.digit (i - 1)) : ℤ_[p]) * (p : ℤ_[p]) ^ i

private lemma digit_swapParity {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (i : ℕ) :
    (swapParity p u).digit i = if Even i then u.digit (i + 1) else u.digit (i - 1) := by
  have heq : swapParity p u =
      ∑' k : ℕ, ((if Even k then u.digit (k + 1) else u.digit (k - 1) : ℕ) : ℤ_[p]) *
        (p : ℤ_[p]) ^ k := by
    refine tsum_congr fun k ↦ ?_
    split_ifs <;> rfl
  rw [heq]
  exact PadicInt.digit_tsum_natCast_mul_pow
    (a := fun k ↦ if Even k then u.digit (k + 1) else u.digit (k - 1))
    (fun k ↦ by
      split_ifs
      · exact u.digit_lt _
      · exact u.digit_lt _) i

private lemma swapParity_involutive {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) :
    swapParity p (swapParity p u) = u :=
  PadicInt.ext_digit fun i ↦ by
    rw [digit_swapParity]
    rcases Nat.even_or_odd i with he | ho
    · have hne : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp only [he, ↓reduceIte, digit_swapParity, hne, Nat.add_sub_cancel]
    · have he1 : Even (i - 1) := by
        obtain ⟨k, rfl⟩ := ho; simp
      simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, digit_swapParity, he1,
        Nat.sub_add_cancel ho.pos]

private lemma swapParity_biLipschitz {p : ℕ} [hp : Fact p.Prime] (u v : ℤ_[p]) :
    (p : ℝ)⁻¹ * ‖u - v‖ ≤ ‖swapParity p u - swapParity p v‖ ∧
      ‖swapParity p u - swapParity p v‖ ≤ (p : ℝ) * ‖u - v‖ := by
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨k, hlt, hne⟩ := exists_first_diff_digit huv
    have hnorm_uv : ‖u - v‖ = (p : ℝ) ^ (-(k : ℤ)) := padicInt_norm_sub_eq_pow_first_diff hlt hne
    rcases Nat.even_or_odd k with he | ho
    · have hlt_sw : ∀ j < k, (swapParity p u).digit j = (swapParity p v).digit j := fun j hj ↦ by
        rw [digit_swapParity, digit_swapParity]; split_ifs
        · exact hlt (j + 1) (by obtain ⟨m, rfl⟩ := he; obtain ⟨n, rfl⟩ := ‹Even j›; omega)
        · exact hlt (j - 1) (by omega)
      have hle1 : ‖swapParity p u - swapParity p v‖ ≤ ‖u - v‖ := by
        have heq_appr : (swapParity p u).appr k = (swapParity p v).appr k := by
          rw [PadicInt.appr_eq_sum_digit_mul_pow, PadicInt.appr_eq_sum_digit_mul_pow]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [hlt_sw j (Finset.mem_range.mp hj)]
        have hle_k : ‖swapParity p u - swapParity p v‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
          rw [show swapParity p u - swapParity p v =
              (swapParity p u - ((swapParity p u).appr k : ℤ_[p])) -
              (swapParity p v - ((swapParity p v).appr k : ℤ_[p])) by rw [heq_appr]; abel,
            sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le (PadicInt.norm_sub_appr_le _ k)
              (by rw [norm_neg]; exact PadicInt.norm_sub_appr_le _ k))
        linarith
      have hdiff_k1 : (swapParity p u).digit (k + 1) ≠ (swapParity p v).digit (k + 1) := by
        have hne_k1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        rw [digit_swapParity, digit_swapParity]
        simp only [hne_k1, ↓reduceIte, Nat.add_sub_cancel]
        exact hne
      have hge1 : (p : ℝ)⁻¹ * ‖u - v‖ ≤ ‖swapParity p u - swapParity p v‖ := by
        by_cases hk_eq : (swapParity p u).digit k = (swapParity p v).digit k
        · have heq := padicInt_norm_sub_eq_pow_first_diff (k := k + 1) (fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
            · exact hlt_sw j h
            · exact hk_eq) hdiff_k1
          rw [heq, hnorm_uv, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ p_pos_real.ne',
            zpow_neg_one, mul_comm]
        · have heq := padicInt_norm_sub_eq_pow_first_diff hlt_sw hk_eq
          rw [heq, hnorm_uv]
          exact mul_le_of_le_one_left (zpow_nonneg p_pos_real.le _) inv_p_lt_one.le
      exact ⟨hge1, hle1.trans (le_mul_of_one_le_left (norm_nonneg _) p_gt_one_real.le)⟩
    · have hlt_sw : ∀ j < k - 1,
          (swapParity p u).digit j = (swapParity p v).digit j := fun j hj ↦ by
        rw [digit_swapParity, digit_swapParity]; split_ifs
        · exact hlt (j + 1) (by omega)
        · exact hlt (j - 1) (by omega)
      have hne_sw : (swapParity p u).digit (k - 1) ≠ (swapParity p v).digit (k - 1) := by
        obtain ⟨m, rfl⟩ := ho
        have he_k1 : Even (2 * m + 1 - 1) := by simp
        rw [digit_swapParity, digit_swapParity]
        simp only [he_k1, ↓reduceIte]
        simpa using hne
      have heq := padicInt_norm_sub_eq_pow_first_diff hlt_sw hne_sw
      have hk1 : 1 ≤ k := ho.pos
      rw [heq, show -((k - 1 : ℕ) : ℤ) = -(k : ℤ) + 1 by omega, zpow_add₀ p_pos_real.ne',
        zpow_one, ← hnorm_uv]
      refine ⟨(mul_le_of_le_one_left (norm_nonneg _) inv_p_lt_one.le).trans ?_,
        by rw [mul_comm]⟩
      calc ‖u - v‖ = ‖u - v‖ * 1 := (mul_one _).symm
        _ ≤ ‖u - v‖ * p := mul_le_mul_of_nonneg_left p_gt_one_real.le (norm_nonneg _)

/-- Counterexample $R_3 : \mathbb{Z}_p \to \mathbb{Z}_p$: bi-Lipschitz contraction with open image,
not $p$-scaling. -/
noncomputable def exampleR3Int (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  (p : ℤ_[p]) ^ 2 * swapParity p u

/-- Counterexample $R_3 : \mathbb{Q}_p \to \mathbb{Q}_p$: bi-Lipschitz contraction with open image,
not $p$-scaling. -/
noncomputable def exampleR3 (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) ^ 2 * (swapParity p (padicIntPart x) : ℚ_[p])

/-- $R_3$ on $\mathbb{Z}_p$ is a left-invertible $(p^{-3}, p^{-1})$-bi-Lipschitz contraction with
open image that is not $p$-scaling. -/
theorem exampleR3Int_properties {p : ℕ} [hp : Fact p.Prime] :
    IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 3) (p : ℝ)⁻¹ (exampleR3Int p) ∧
      (∃ L : ℤ_[p] → ℤ_[p], L ∘ exampleR3Int p = id) ∧
      IsOpen (Set.range (exampleR3Int p)) ∧ ¬ IsScaling p (exampleR3Int p) := by
  have hbilip : IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 3) (p : ℝ)⁻¹ (exampleR3Int p) := by
    refine isBiLipschitzContraction_iff.mpr ⟨pow_pos inv_p_pos 3,
      by have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_p_pos.le
         have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_p_lt_one.le
         rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1),
      inv_p_lt_one, fun u v ↦ ?_⟩
    rw [show exampleR3Int p u - exampleR3Int p v =
        (p : ℤ_[p]) ^ 2 * (swapParity p u - swapParity p v)
        by dsimp [exampleR3Int]; ring, norm_mul, norm_pow, PadicInt.norm_p]
    obtain ⟨h1, h2⟩ := swapParity_biLipschitz u v
    refine ⟨?_, ?_⟩
    · calc (p : ℝ)⁻¹ ^ 3 * ‖u - v‖ = (p : ℝ)⁻¹ ^ 2 * ((p : ℝ)⁻¹ * ‖u - v‖) := by ring
        _ ≤ (p : ℝ)⁻¹ ^ 2 * ‖swapParity p u - swapParity p v‖ :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg inv_p_pos.le 2)
    · calc (p : ℝ)⁻¹ ^ 2 * ‖swapParity p u - swapParity p v‖
          ≤ (p : ℝ)⁻¹ ^ 2 * ((p : ℝ) * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg inv_p_pos.le 2)
        _ = (p : ℝ)⁻¹ * (((p : ℝ)⁻¹ * (p : ℝ)) * ‖u - v‖) := by ring
        _ = (p : ℝ)⁻¹ * ‖u - v‖ := by rw [inv_mul_cancel₀ p_pos_real.ne', one_mul]
  have hrange :
      Set.range (exampleR3Int p) = Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(2 : ℤ))) := by
    ext y; simp only [Set.mem_range, Metric.mem_closedBall, dist_eq_norm, sub_zero]; refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      dsimp [exampleR3Int]; rw [norm_mul, norm_pow, PadicInt.norm_p]
      simpa [zpow_neg, zpow_natCast] using
        mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) (PadicInt.norm_le_one _)
    · intro hy
      have hdvd : (p : ℤ_[p]) ^ 2 ∣ y :=
        (Ideal.mem_span_singleton).mp ((PadicInt.norm_le_pow_iff_mem_span_pow y 2).mp hy)
      obtain ⟨w, rfl⟩ := hdvd
      exact ⟨swapParity p w, by dsimp [exampleR3Int]; rw [swapParity_involutive]⟩
  have hopen : IsOpen (Set.range (exampleR3Int p)) := by
    rw [hrange]
    exact IsUltrametricDist.isOpen_closedBall 0 (zpow_ne_zero _ p_pos_real.ne')
  have hnscal : ¬ IsScaling p (exampleR3Int p) := fun hsc ↦ by
    have hnorm1 : ‖(0 : ℤ_[p]) - 1‖ = ‖(0 : ℤ_[p]) - (1 + (p : ℤ_[p]))‖ := by
      have hsub : ‖1 + (p : ℤ_[p])‖ = 1 := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_one, PadicInt.norm_p]; exact inv_p_lt_one.ne'),
          norm_one, PadicInt.norm_p, max_eq_left inv_p_lt_one.le]
      rw [zero_sub, zero_sub, norm_neg, norm_neg, norm_one, hsub]
    have h := isScaling_padicInt_iff.mp hsc 0 1 0 (1 + (p : ℤ_[p])) hnorm1
    have hsw0 : swapParity p (0 : ℤ_[p]) = 0 := PadicInt.ext_digit fun i ↦ by
      rw [digit_swapParity]; split_ifs <;> simp
    have hsw1 : swapParity p (1 : ℤ_[p]) = (p : ℤ_[p]) := PadicInt.ext_digit fun i ↦ by
      have h1d : ∀ j : ℕ, (1 : ℤ_[p]).digit j = if j = 0 then 1 else 0 := fun j ↦ by
        simpa using digit_pow_p (p := p) 0 j
      have hpd : ∀ j : ℕ, (p : ℤ_[p]).digit j = if j = 1 then 1 else 0 := fun j ↦ by
        simpa using digit_pow_p (p := p) 1 j
      rw [digit_swapParity, hpd]
      rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have he : Even (m + m) := ⟨m, rfl⟩
        rw [ite_eq_left he, h1d (m + m + 1), ite_eq_right (by omega), ite_eq_right (by omega)]
      · have ho : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
        rw [ite_eq_right ho, h1d (2 * m + 1 - 1)]
        rcases m with _ | m <;> simp
    have hsw1p : swapParity p (1 + (p : ℤ_[p])) = 1 + (p : ℤ_[p]) := PadicInt.ext_digit fun i ↦ by
      have h1pd : ∀ j : ℕ, (1 + (p : ℤ_[p])).digit j = if j = 0 ∨ j = 1 then 1 else 0 := fun j ↦ by
        have hsum : (1 : ℤ_[p]) + (p : ℤ_[p]) =
            ((1 : ℕ) : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * 0 := by
          push_cast; ring
        rw [hsum]
        rcases j with _ | _ | j
        · exact (decomp_two_digits_props hp.out.one_lt hp.out.one_lt 0).1
        · exact (decomp_two_digits_props hp.out.one_lt hp.out.one_lt 0).2.1
        · have hsh := (decomp_two_digits_props hp.out.one_lt hp.out.one_lt (0 : ℤ_[p])).2.2
          have := congrArg (fun z : ℤ_[p] ↦ z.digit j) hsh
          simpa [PadicInt.digit_iterate_digitShift] using this
      rw [digit_swapParity]
      rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have he : Even (m + m) := ⟨m, rfl⟩
        rw [ite_eq_left he, h1pd, h1pd]
        rcases m with _ | m
        · simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · have ho : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
        rw [ite_eq_right ho, h1pd, h1pd]
        rcases m with _ | m
        · simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp [exampleR3Int] at h
    rw [hsw0, hsw1, hsw1p, mul_zero, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul, norm_mul,
      norm_pow, PadicInt.norm_p, show ‖1 + (p : ℤ_[p])‖ = 1 by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_one, PadicInt.norm_p]; exact inv_p_lt_one.ne'),
          norm_one, PadicInt.norm_p, max_eq_left inv_p_lt_one.le],
      mul_one] at h
    have hlt : (p : ℝ)⁻¹ ^ 2 * (p : ℝ)⁻¹ < (p : ℝ)⁻¹ ^ 2 :=
      mul_lt_of_lt_one_right (pow_pos inv_p_pos 2) inv_p_lt_one
    exact hlt.ne h
  exact ⟨hbilip,
    ⟨fun y ↦ swapParity p (y.appr 0 + (PadicInt.digitShift (p := p))^[2] y - y.appr 0),
      funext fun u ↦ by
        dsimp [exampleR3Int]
        have hd := decomp_two_digits_props hp.out.pos hp.out.pos (swapParity p u)
        have happr0 : ((p : ℤ_[p]) ^ 2 * swapParity p u).appr 0 = 0 := by simp
        rw [happr0, Nat.cast_zero, zero_add, sub_zero]
        change swapParity p ((PadicInt.digitShift (p := p))^[2]
          ((p : ℤ_[p]) ^ 2 * swapParity p u)) = u
        have hsh : (PadicInt.digitShift (p := p))^[2] ((p : ℤ_[p]) ^ 2 * swapParity p u) =
            swapParity p u := by
          simpa using hd.2.2
        rw [hsh, swapParity_involutive]⟩,
    hopen, hnscal⟩

/-- $R_3$ on $\mathbb{Q}_p$ is a left-invertible $(p^{-3}, p^{-1})$-bi-Lipschitz contraction with
open image that is not $p$-scaling. -/
theorem exampleR3_properties {p : ℕ} [hp : Fact p.Prime] :
    IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 3) (p : ℝ)⁻¹ (exampleR3 p) ∧
      (∃ L : ℚ_[p] → ℚ_[p], L ∘ exampleR3 p = id) ∧
      IsOpen (Set.range (exampleR3 p)) ∧ ¬ IsScaling p (exampleR3 p) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hbilip : IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 3) (p : ℝ)⁻¹ (exampleR3 p) := by
    refine isBiLipschitzContraction_iff.mpr ⟨pow_pos inv_p_pos 3,
      by have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_p_pos.le
         have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_p_lt_one.le
         rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1),
      inv_p_lt_one, fun x y ↦ ?_⟩
    by_cases hfr : padicFract x = padicFract y
    · have hdiff : exampleR3 p x - exampleR3 p y =
          (p : ℚ_[p]) ^ 2 * ((swapParity p (padicIntPart x) -
            swapParity p (padicIntPart y) : ℤ_[p]) : ℚ_[p]) := by
        dsimp [exampleR3]; rw [hfr]; ring
      rw [hdiff, norm_mul, norm_pow, Padic.norm_p, PadicInt.norm_coe,
        norm_sub_eq_norm_padicIntPart_sub hfr]
      obtain ⟨h1, h2⟩ := swapParity_biLipschitz (padicIntPart x) (padicIntPart y)
      refine ⟨?_, ?_⟩
      · calc (p : ℝ)⁻¹ ^ 3 * ‖padicIntPart x - padicIntPart y‖
            = (p : ℝ)⁻¹ ^ 2 * ((p : ℝ)⁻¹ * ‖padicIntPart x - padicIntPart y‖) := by ring
        _ ≤ (p : ℝ)⁻¹ ^ 2 * ‖swapParity p (padicIntPart x) - swapParity p (padicIntPart y)‖ :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg inv_p_pos.le 2)
      · calc (p : ℝ)⁻¹ ^ 2 * ‖swapParity p (padicIntPart x) - swapParity p (padicIntPart y)‖
            ≤ (p : ℝ)⁻¹ ^ 2 * ((p : ℝ) * ‖padicIntPart x - padicIntPart y‖) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg inv_p_pos.le 2)
        _ = (p : ℝ)⁻¹ * (((p : ℝ)⁻¹ * (p : ℝ)) * ‖padicIntPart x - padicIntPart y‖) := by ring
        _ = (p : ℝ)⁻¹ * ‖padicIntPart x - padicIntPart y‖ := by
            rw [inv_mul_cancel₀ p_pos_real.ne', one_mul]
    · have h1 : 1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ :=
        norm_p_mul_padicFract_sub_ge_one hfr
      have h2 : ‖(p : ℚ_[p]) ^ 2 * ((swapParity p (padicIntPart x) -
          swapParity p (padicIntPart y) : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        rw [norm_mul, norm_pow, Padic.norm_p, PadicInt.norm_coe]
        exact mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) (PadicInt.norm_le_one _)
      have hlt := h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
      have hdiff : exampleR3 p x - exampleR3 p y = (p : ℚ_[p]) * (padicFract x - padicFract y) +
          (p : ℚ_[p]) ^ 2 * ((swapParity p (padicIntPart x) -
            swapParity p (padicIntPart y) : ℤ_[p]) : ℚ_[p]) := by
        dsimp [exampleR3]; ring
      rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
        norm_mul, Padic.norm_p, norm_sub_eq_norm_padicFract_sub hfr]
      refine ⟨mul_le_mul_of_nonneg_right ?_ (norm_nonneg _), le_rfl⟩
      have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_p_pos.le
      have h1' : (p : ℝ)⁻¹ ≤ 1 := inv_p_lt_one.le
      rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1')
  have hrange : Set.range (exampleR3 p) = { y : ℚ_[p] | (padicIntPart y).digit 1 = 0 } := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x
      rcases k with _ | k'
      · have hfx0 : padicFract x = 0 := by simp [hfx, Nat.lt_one_iff.mp (by simpa using hm)]
        let zR : ℤ_[p] := (0 : ℤ_[p]) + (0 : ℤ_[p]) * (p : ℤ_[p]) +
          (p : ℤ_[p]) ^ 2 * swapParity p (padicIntPart x)
        have hzip := (eq_padicFract_and_eq_padicIntPart (k := 0) (m := 0) (by simp)
          (show exampleR3 p x = (0 : ℚ_[p]) / (p : ℚ_[p]) ^ 0 + (zR : ℚ_[p]) by
            simp [exampleR3, zR, hfx0])).2
        rw [hzip]; exact (decomp_two_digits_props hp.out.pos hp.out.pos _).2.1
      · let q := m / p ^ k'; let r := m % p ^ k'
        have hmul_fr := mul_p_padicFract_div_mod hfx
        let zR : ℤ_[p] := (q : ℤ_[p]) + (0 : ℤ_[p]) * (p : ℤ_[p]) +
          (p : ℤ_[p]) ^ 2 * swapParity p (padicIntPart x)
        have hzip := (eq_padicFract_and_eq_padicIntPart (Nat.mod_lt m (pow_pos hp.out.pos k'))
          (show exampleR3 p x = (r : ℚ_[p]) / (p : ℚ_[p]) ^ k' + (zR : ℚ_[p]) by
            dsimp [exampleR3]; rw [hmul_fr]; push_cast [zR]; ring)).2
        rw [hzip]
        exact (decomp_two_digits_props (Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hm))
          hp.out.pos _).2.1
    · intro hy
      obtain ⟨k, m, hm, hfy⟩ := exists_nat_lt_pow_padicFract y
      let d₀ := (padicIntPart y).digit 0
      let w := swapParity p ((PadicInt.digitShift (p := p))^[2] (padicIntPart y))
      let x : ℚ_[p] := (p : ℚ_[p])⁻¹ * (padicFract y + (d₀ : ℚ_[p])) + (w : ℚ_[p])
      have hx_num : m + d₀ * p ^ k < p ^ (k + 1) := by
        calc m + d₀ * p ^ k < p ^ k + (p - 1) * p ^ k :=
              Nat.add_lt_add_of_lt_of_le hm
                (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt ((padicIntPart y).digit_lt 0)))
          _ = p ^ (k + 1) := by zify [hp.out.pos]; ring
      have hx_eq : x = ((m + d₀ * p ^ k : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (k + 1) + (w : ℚ_[p]) := by
        dsimp [x]; rw [hfy, pow_succ']; push_cast; field_simp [hpq]
      obtain ⟨hfrx, hzipx⟩ := eq_padicFract_and_eq_padicIntPart (z := w) hx_num hx_eq
      refine ⟨x, ?_⟩
      dsimp only [exampleR3]
      rw [hfrx, hzipx, swapParity_involutive,
        show (p : ℚ_[p]) * (((m + d₀ * p ^ k : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (k + 1)) =
          padicFract y + (d₀ : ℚ_[p]) by rw [hfy, pow_succ']; push_cast; field_simp [hpq]]
      have h1 : (padicIntPart y : ℚ_[p]) = (d₀ : ℚ_[p]) +
          (p : ℚ_[p]) ^ 2 *
            (((PadicInt.digitShift (p := p))^[2] (padicIntPart y) : ℤ_[p]) : ℚ_[p]) := by
        have h := PadicInt.eq_appr_add_pow_mul_iterate_digitShift (padicIntPart y) 2
        rw [PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_one,
          pow_zero, mul_one, pow_one, hy] at h
        have hq := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h
        push_cast at hq; linear_combination hq
      conv_rhs => rw [← padicFract_add_padicIntPart y, h1]
      ring
  have hopen : IsOpen (Set.range (exampleR3 p)) := by
    rw [hrange]; exact isOpen_padicIntPart_digit_eq
  have hnscal : ¬ IsScaling p (exampleR3 p) := fun hsc ↦ by
    have hcoe : ∀ u : ℤ_[p], exampleR3 p (u : ℚ_[p]) = (exampleR3Int p u : ℚ_[p]) := fun u ↦ by
      dsimp [exampleR3, exampleR3Int]
      rw [padicFract_coe, padicIntPart_coe, mul_zero, zero_add]
    exact (exampleR3Int_properties (p := p)).2.2.2
        (isScaling_padicInt_iff.mpr fun u₁ u₂ v₁ v₂ huv ↦ by
      have h1 : ‖(u₁ : ℚ_[p]) - (u₂ : ℚ_[p])‖ = ‖(v₁ : ℚ_[p]) - (v₂ : ℚ_[p])‖ := by
        rw [← PadicInt.coe_sub u₁ u₂, ← PadicInt.coe_sub v₁ v₂, PadicInt.norm_coe,
          PadicInt.norm_coe]
        exact huv
      have h2 := isScaling_padic_iff.mp hsc (u₁ : ℚ_[p]) (u₂ : ℚ_[p])
        (v₁ : ℚ_[p]) (v₂ : ℚ_[p]) h1
      rw [hcoe u₁, hcoe u₂, hcoe v₁, hcoe v₂, ← PadicInt.coe_sub (exampleR3Int p u₁),
        ← PadicInt.coe_sub (exampleR3Int p v₁), PadicInt.norm_coe, PadicInt.norm_coe] at h2
      exact h2)
  exact ⟨hbilip,
    ⟨Function.invFun (exampleR3 p), funext (Function.leftInverse_invFun hbilip.injective)⟩,
    hopen, hnscal⟩

end CounterexampleR3

/-! ### Left-invertible scaling contraction failing stability -/

section ScalingUnstableExample

private noncomputable def evenExpand (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  ∑' i : ℕ, ((if Even i then u.digit (i / 2) else 0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i

private noncomputable def oddCompress (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  ∑' i : ℕ, (u.digit (2 * i + 1) : ℤ_[p]) * (p : ℤ_[p]) ^ i

private lemma digit_evenExpand {p : ℕ} [hp : Fact p.Prime] (u : ℤ_[p]) (i : ℕ) :
    (evenExpand p u).digit i = if Even i then u.digit (i / 2) else 0 := by
  dsimp [evenExpand]
  exact PadicInt.digit_tsum_natCast_mul_pow (fun _ ↦ by
    split_ifs
    · exact u.digit_lt _
    · exact hp.out.pos) i

private lemma evenExpand_zero {p : ℕ} [Fact p.Prime] : evenExpand p (0 : ℤ_[p]) = 0 :=
  PadicInt.ext_digit fun i ↦ by rw [digit_evenExpand]; split_ifs <;> simp

private lemma evenExpand_pow_p {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    evenExpand p ((p : ℤ_[p]) ^ n) = (p : ℤ_[p]) ^ (2 * n) := PadicInt.ext_digit fun i ↦ by
  rw [digit_evenExpand, digit_pow_p]
  split_ifs with he h2n
  · have hi2n : i = 2 * n := by obtain ⟨m, rfl⟩ := he; omega
    rw [digit_pow_p, ite_eq_left hi2n]
  · rw [digit_pow_p, ite_eq_right (fun h ↦ h2n (by omega))]
  · have hi2n : i ≠ 2 * n := fun h ↦ he ⟨n, by omega⟩
    rw [digit_pow_p, ite_eq_right hi2n]

private lemma digit_oddCompress {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (i : ℕ) :
    (oddCompress p u).digit i = u.digit (2 * i + 1) := by
  dsimp [oddCompress]
  exact PadicInt.digit_tsum_natCast_mul_pow (fun _ ↦ u.digit_lt _) i

private lemma norm_evenExpand_sub {p : ℕ} [hp : Fact p.Prime] (u v : ℤ_[p]) :
    ‖evenExpand p u - evenExpand p v‖ = ‖u - v‖ ^ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨k, hlt, hne⟩ := exists_first_diff_digit huv
    have hnorm_uv : ‖u - v‖ = (p : ℝ) ^ (-(k : ℤ)) := padicInt_norm_sub_eq_pow_first_diff hlt hne
    have hlt_ev : ∀ j < 2 * k, (evenExpand p u).digit j = (evenExpand p v).digit j := fun j hj ↦ by
      rw [digit_evenExpand, digit_evenExpand]; split_ifs with he
      · exact hlt (j / 2) (by omega)
      · rfl
    have hne_ev : (evenExpand p u).digit (2 * k) ≠ (evenExpand p v).digit (2 * k) := by
      have hek : Even (2 * k) := ⟨k, by omega⟩
      rw [digit_evenExpand, digit_evenExpand]
      simp only [hek, ↓reduceIte, Nat.mul_div_right k two_pos]
      exact hne
    rw [padicInt_norm_sub_eq_pow_first_diff hlt_ev hne_ev, hnorm_uv,
      show -((2 * k : ℕ) : ℤ) = (-(k : ℤ)) * 2 by omega, zpow_mul, zpow_two, sq]

/-- Left-invertible scaling contraction $R(x) = p \sum_{i=0}^\infty a_i(x) p^{2i}$ on $\mathbb{Z}_p$
that is neither open nor bi-Lipschitz and fails Lipschitz structural stability. -/
noncomputable def exampleScalingUnstableInt (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  (p : ℤ_[p]) * evenExpand p u

/-- Left-invertible scaling contraction $R(x) = p \{x\}_p + p \sum_{i=0}^\infty a_i(x) p^{2i}$ on
$\mathbb{Q}_p$ that is neither open nor bi-Lipschitz and fails Lipschitz structural stability. -/
noncomputable def exampleScalingUnstable (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p])

private lemma oddCompress_mul_p_evenExpand {p : ℕ} [hp : Fact p.Prime] (u : ℤ_[p]) (d : ℕ)
    (hd : d < p) : oddCompress p ((d : ℤ_[p]) + (p : ℤ_[p]) * evenExpand p u) = u := by
  refine PadicInt.ext_digit fun i ↦ ?_
  let z : ℤ_[p] := (d : ℤ_[p]) + (p : ℤ_[p]) * evenExpand p u
  have hsh : z.digitShift = evenExpand p u := by
    have heq := PadicInt.eq_digit_zero_add_mul_digitShift z
    have hdz : z.digit 0 = d := by
      rw [PadicInt.digit_zero]
      refine (PadicInt.appr_eq_iff_norm_sub_le z (by simpa using hd)).mpr ?_
      rw [show z - (d : ℤ_[p]) = (p : ℤ_[p]) * evenExpand p u by dsimp [z]; ring,
        norm_mul, PadicInt.norm_p]
      simpa [zpow_neg_one] using mul_le_of_le_one_right inv_p_pos.le (PadicInt.norm_le_one _)
    rw [hdz] at heq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_left_cancel heq.symm)
  have he2i : Even (2 * i) := ⟨i, by omega⟩
  rw [digit_oddCompress, ← PadicInt.digit_digitShift, hsh, digit_evenExpand]
  simp only [he2i, ↓reduceIte, Nat.mul_div_right i two_pos]

private lemma not_mem_range_exampleScalingUnstableInt {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    (p : ℤ_[p]) ^ (2 * (k + 1)) ∉ Set.range (exampleScalingUnstableInt p) := by
  rintro ⟨u, hu⟩
  let n := k + 1
  let y : ℤ_[p] := (p : ℤ_[p]) ^ (2 * n)
  have hy_dig : y.digit (2 * n) = 1 := by simp [y, digit_pow_p]
  have hR_dig : (exampleScalingUnstableInt p u).digit (2 * n) = 0 := by
    have hsh : (exampleScalingUnstableInt p u).digitShift = evenExpand p u := by
      have heq := PadicInt.eq_digit_zero_add_mul_digitShift (exampleScalingUnstableInt p u)
      have hd0 : (exampleScalingUnstableInt p u).digit 0 = 0 := by
        rw [PadicInt.digit_zero]
        refine (PadicInt.appr_eq_iff_norm_sub_le _ (by simpa using hp.out.pos)).mpr ?_
        rw [Nat.cast_zero, sub_zero, show exampleScalingUnstableInt p u =
            (p : ℤ_[p]) * evenExpand p u from rfl, norm_mul, PadicInt.norm_p]
        simpa [zpow_neg_one] using mul_le_of_le_one_right inv_p_pos.le (PadicInt.norm_le_one _)
      rw [hd0, Nat.cast_zero, zero_add] at heq
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) heq.symm
    have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by omega⟩
    rw [show 2 * n = (2 * k + 1) + 1 by omega, ← PadicInt.digit_digitShift, hsh, digit_evenExpand]
    simp only [hodd, ↓reduceIte]
  rw [hu] at hR_dig; exact one_ne_zero (hy_dig.symm.trans hR_dig)

/-- On $\mathbb{Z}_p$, `exampleScalingUnstableInt` is a left-invertible scaling contraction that
fails openness, the bi-Lipschitz lower bound, and Lipschitz structural stability. -/
theorem exampleScalingUnstableInt_properties {p : ℕ} [hp : Fact p.Prime] :
    IsContraction (exampleScalingUnstableInt p) ∧ IsScaling p (exampleScalingUnstableInt p) ∧
      (∃ L : ℤ_[p] → ℤ_[p], L ∘ exampleScalingUnstableInt p = id) ∧
      ¬ IsOpen (Set.range (exampleScalingUnstableInt p)) ∧
      (¬ ∃ c₁ c₂, IsBiLipschitzContraction c₁ c₂ (exampleScalingUnstableInt p)) ∧
      ¬ IsLipschitzStructurallyStable (exampleScalingUnstableInt p) := by
  have hnorm : ∀ u v : ℤ_[p],
      ‖exampleScalingUnstableInt p u - exampleScalingUnstableInt p v‖ = (p : ℝ)⁻¹ * ‖u - v‖ ^ 2 :=
    fun u v ↦ by
      rw [show exampleScalingUnstableInt p u - exampleScalingUnstableInt p v =
          (p : ℤ_[p]) * (evenExpand p u - evenExpand p v) by
          dsimp [exampleScalingUnstableInt]; ring,
        norm_mul, PadicInt.norm_p, norm_evenExpand_sub]
  have hcontr : IsContraction (exampleScalingUnstableInt p) :=
    isContraction_iff.mpr ⟨(p : ℝ)⁻¹, inv_p_pos.le, inv_p_lt_one, fun u v ↦ by
      rw [hnorm, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right inv_p_pos.le (PadicInt.norm_le_one _)) (norm_nonneg _)⟩
  have hscal : IsScaling p (exampleScalingUnstableInt p) :=
    isScaling_padicInt_iff.mpr fun u₁ u₂ v₁ v₂ huv ↦ by rw [hnorm, hnorm, huv]
  have hleft : ∃ L : ℤ_[p] → ℤ_[p], L ∘ exampleScalingUnstableInt p = id :=
    ⟨oddCompress p, funext fun u ↦ by
      simpa [exampleScalingUnstableInt] using oddCompress_mul_p_evenExpand u 0 hp.out.pos⟩
  have hnopen : ¬ IsOpen (Set.range (exampleScalingUnstableInt p)) := fun hopen ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0
      ⟨0, by simp [exampleScalingUnstableInt, evenExpand_zero]⟩
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
    let y : ℤ_[p] := (p : ℤ_[p]) ^ (2 * (k + 1))
    have hy_ball : y ∈ Metric.ball (0 : ℤ_[p]) r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_pow, PadicInt.norm_p]
      exact (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le
        (by omega : k ≤ 2 * (k + 1))).trans_lt (by simpa [zpow_neg, zpow_natCast] using hk)
    exact not_mem_range_exampleScalingUnstableInt k (hball hy_ball)
  have hnbilip : ¬ ∃ c₁ c₂, IsBiLipschitzContraction c₁ c₂ (exampleScalingUnstableInt p) := by
    rintro ⟨c₁, c₂, hbilip⟩
    obtain ⟨hc₁, _, _, hlip⟩ := isBiLipschitzContraction_iff.mp hbilip
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc₁ (inv_p_lt_one (p := p))
    have hbd := (hlip ((p : ℤ_[p]) ^ k) 0).1
    rw [hnorm, sub_zero, norm_pow, PadicInt.norm_p, sq, ← mul_assoc] at hbd
    have hle : (p : ℝ)⁻¹ ^ k * c₁ ≤ (p : ℝ)⁻¹ ^ k * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k) := by
      linarith
    have hle' := le_of_mul_le_mul_left hle (pow_pos inv_p_pos k)
    have hlt' : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k < (p : ℝ)⁻¹ ^ k := by
      calc (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k < 1 * (p : ℝ)⁻¹ ^ k :=
            mul_lt_mul_of_pos_right inv_p_lt_one (pow_pos inv_p_pos k)
        _ = (p : ℝ)⁻¹ ^ k := one_mul _
    linarith
  have hnlss : ¬ IsLipschitzStructurallyStable (exampleScalingUnstableInt p) := fun hlss ↦ by
    obtain ⟨δ, hδ, hstab⟩ := isLipschitzStructurallyStable_iff.mp hlss
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hδ
    have hpow_le : (p : ℝ)⁻¹ ^ (n + 1) ≤ δ := by
      have : (p : ℝ)⁻¹ ^ (n + 1) ≤ (p : ℝ)⁻¹ ^ n :=
        pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le (Nat.le_succ n)
      exact this.trans (by simpa [zpow_neg, zpow_natCast] using hn.le)
    let φ : ℤ_[p] → ℤ_[p] := fun u ↦ -((u.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * n + 1))
    have hφ : IsDeltaLipschitz φ δ := by
      have hbd : ∀ u : ℤ_[p], ‖φ u‖ ≤ (p : ℝ)⁻¹ ^ (2 * n + 1) := fun u ↦ by
        dsimp [φ]; rw [norm_neg, norm_mul, norm_pow, PadicInt.norm_p]
        exact mul_le_of_le_one_left (pow_nonneg inv_p_pos.le _) (PadicInt.norm_le_one _)
      refine isDeltaLipschitz_iff.mpr ⟨fun u v ↦ ?_, fun u ↦ (hbd u).trans
        ((pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le (by omega : n + 1 ≤ 2 * n + 1)).trans
          hpow_le)⟩
      by_cases huv : ‖u - v‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
      · have hdig := digit_eq_of_norm_sub_le_pow huv n le_rfl
        simp [φ, hdig, norm_nonneg, hδ.le, mul_nonneg]
      · have hne : u - v ≠ 0 := by rintro h0; apply huv; rw [h0, norm_zero]; positivity
        have hval : (u - v).valuation ≤ n := by
          rw [PadicInt.norm_eq_zpow_neg_valuation hne] at huv
          by_contra! hgt
          apply huv; exact zpow_le_zpow_right₀ p_gt_one_real.le (by omega)
        have hge : (p : ℝ)⁻¹ ^ n ≤ ‖u - v‖ := by
          rw [PadicInt.norm_eq_zpow_neg_valuation hne]
          simpa [zpow_neg, zpow_natCast] using
            zpow_le_zpow_right₀ p_gt_one_real.le (by omega : -((n : ℕ) : ℤ) ≤ -(u - v).valuation)
        calc ‖φ u - φ v‖ ≤ max ‖φ u‖ ‖φ v‖ := by
              rw [sub_eq_add_neg]
              refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
              simp only [norm_neg, le_refl]
          _ ≤ (p : ℝ)⁻¹ ^ (2 * n + 1) := max_le (hbd u) (hbd v)
          _ = (p : ℝ)⁻¹ ^ (n + 1) * (p : ℝ)⁻¹ ^ n := by rw [← pow_add]; congr 1; omega
          _ ≤ δ * ‖u - v‖ := mul_le_mul hpow_le hge (pow_nonneg inv_p_pos.le n) hδ.le
    have hconj := hstab φ hφ
    have hinjR : Function.Injective (exampleScalingUnstableInt p) :=
      (Function.LeftInverse.injective (congrFun hleft.choose_spec))
    have hninjT : ¬ Function.Injective (exampleScalingUnstableInt p + φ) := fun hinjT ↦ by
      have h0 : (exampleScalingUnstableInt p + φ) 0 = 0 := by
        simp [exampleScalingUnstableInt, φ, evenExpand_zero]
      have hpn_val : (exampleScalingUnstableInt p + φ) ((p : ℤ_[p]) ^ n) = 0 := by
        dsimp [Pi.add_apply, exampleScalingUnstableInt, φ]
        rw [evenExpand_pow_p, digit_pow_p n n]
        simp only [↓reduceIte, Nat.cast_one, one_mul, pow_succ', add_neg_cancel]
      exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero) (hinjT (hpn_val.trans h0.symm))
    exact hninjT (hconj.injective_iff.mp hinjR)
  exact ⟨hcontr, hscal, hleft, hnopen, hnbilip, hnlss⟩

/-- On $\mathbb{Q}_p$, `exampleScalingUnstable` is a left-invertible scaling contraction that
fails openness, the bi-Lipschitz lower bound, and Lipschitz structural stability. -/
theorem exampleScalingUnstable_properties {p : ℕ} [hp : Fact p.Prime] :
    IsContraction (exampleScalingUnstable p) ∧ IsScaling p (exampleScalingUnstable p) ∧
      (∃ L : ℚ_[p] → ℚ_[p], L ∘ exampleScalingUnstable p = id) ∧
      ¬ IsOpen (Set.range (exampleScalingUnstable p)) ∧
      (¬ ∃ c₁ c₂, IsBiLipschitzContraction c₁ c₂ (exampleScalingUnstable p)) ∧
      ¬ IsLipschitzStructurallyStable (exampleScalingUnstable p) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hnorm : ∀ x y : ℚ_[p], ‖exampleScalingUnstable p x - exampleScalingUnstable p y‖ =
      if ‖x - y‖ ≤ 1 then (p : ℝ)⁻¹ * ‖x - y‖ ^ 2 else (p : ℝ)⁻¹ * ‖x - y‖ := fun x y ↦ by
    by_cases hxy : ‖x - y‖ ≤ 1
    · have hfr : padicFract x = padicFract y := padicFract_eq_of_norm_sub_le_one hxy
      have hdiff : exampleScalingUnstable p x - exampleScalingUnstable p y =
          (p : ℚ_[p]) * ((evenExpand p (padicIntPart x) -
            evenExpand p (padicIntPart y) : ℤ_[p]) : ℚ_[p]) := by
        dsimp [exampleScalingUnstable]; rw [hfr]; ring
      rw [show (if ‖x - y‖ ≤ 1 then (p : ℝ)⁻¹ * ‖x - y‖ ^ 2 else (p : ℝ)⁻¹ * ‖x - y‖) =
          (p : ℝ)⁻¹ * ‖x - y‖ ^ 2 by simp only [hxy, ↓reduceIte],
        hdiff, norm_mul, Padic.norm_p, PadicInt.norm_coe, norm_evenExpand_sub,
        norm_sub_eq_norm_padicIntPart_sub hfr]
    · have hfr : padicFract x ≠ padicFract y := fun h ↦ hxy (by
        rw [norm_sub_eq_norm_padicIntPart_sub h]; exact PadicInt.norm_le_one _)
      rw [show (if ‖x - y‖ ≤ 1 then (p : ℝ)⁻¹ * ‖x - y‖ ^ 2 else (p : ℝ)⁻¹ * ‖x - y‖) =
          (p : ℝ)⁻¹ * ‖x - y‖ by simp only [hxy, ↓reduceIte]]
      dsimp [exampleScalingUnstable]
      exact mul_p_add_of_biLipschitz_fract (fun _ _ ↦ PadicInt.norm_le_one _) hfr
  have hcontr : IsContraction (exampleScalingUnstable p) :=
    isContraction_iff.mpr ⟨(p : ℝ)⁻¹, inv_p_pos.le, inv_p_lt_one, fun x y ↦ by
      rw [hnorm]; split_ifs with h
      · rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right inv_p_pos.le h) (norm_nonneg _)
      · exact le_rfl⟩
  have hscal : IsScaling p (exampleScalingUnstable p) :=
    isScaling_padic_iff.mpr fun x₁ x₂ y₁ y₂ hxy ↦ by rw [hnorm, hnorm, hxy]
  let L : ℚ_[p] → ℚ_[p] := fun y ↦
    padicFract ((p : ℚ_[p])⁻¹ * y) + (oddCompress p (padicIntPart y) : ℚ_[p])
  have hleft : L ∘ exampleScalingUnstable p = id := funext fun x ↦ by
    obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x
    dsimp [L, exampleScalingUnstable]
    rcases k with _ | k'
    · have hfx0 : padicFract x = 0 := by simp [hfx, Nat.lt_one_iff.mp (by simpa using hm)]
      have h1 : (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * 0 +
          (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p])) =
          (evenExpand p (padicIntPart x) : ℚ_[p]) := by
        rw [mul_zero, zero_add, inv_mul_cancel_left₀ hpq]
      have hzip : padicIntPart ((p : ℚ_[p]) * 0 +
          (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p])) =
          ((0 : ℕ) : ℤ_[p]) + (p : ℤ_[p]) * evenExpand p (padicIntPart x) := by
        rw [mul_zero, zero_add, Nat.cast_zero, zero_add]
        have heq : (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p]) =
            (((p : ℤ_[p]) * evenExpand p (padicIntPart x) : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
        rw [heq, padicIntPart_coe]
      rw [hfx0, h1, padicFract_coe, zero_add, hzip, oddCompress_mul_p_evenExpand _ 0 hp.out.pos]
      have hsum := padicFract_add_padicIntPart x
      rw [hfx0, zero_add] at hsum; exact hsum
    · let q := m / p ^ k'; let r := m % p ^ k'
      have hmul_fr := mul_p_padicFract_div_mod hfx
      have h1 : (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * padicFract x +
          (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p])) =
          (m : ℚ_[p]) / (p : ℚ_[p]) ^ (k' + 1) + (evenExpand p (padicIntPart x) : ℚ_[p]) := by
        rw [hfx]; field_simp [hpq]
      have hfr1 := (eq_padicFract_and_eq_padicIntPart hm h1).1
      have hzip2 := (eq_padicFract_and_eq_padicIntPart (Nat.mod_lt m (pow_pos hp.out.pos k'))
        (show (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p]) =
          (r : ℚ_[p]) / (p : ℚ_[p]) ^ k' +
          (((q : ℤ_[p]) + (p : ℤ_[p]) * evenExpand p (padicIntPart x) : ℤ_[p]) : ℚ_[p]) by
          rw [hmul_fr]; push_cast; ring)).2
      rw [hfr1, hzip2,
        oddCompress_mul_p_evenExpand _ q (Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hm)),
        ← hfx, padicFract_add_padicIntPart]
  have hnopen : ¬ IsOpen (Set.range (exampleScalingUnstable p)) := fun hopen ↦ by
    have hzero_mem : (0 : ℚ_[p]) ∈ Set.range (exampleScalingUnstable p) := ⟨0, by
      dsimp [exampleScalingUnstable]
      rw [show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) from rfl, padicFract_coe, padicIntPart_coe,
        evenExpand_zero, PadicInt.coe_zero, mul_zero, add_zero]⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero_mem
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
    let n := k + 1
    let y : ℚ_[p] := (p : ℚ_[p]) ^ (2 * n)
    have hy_ball : y ∈ Metric.ball (0 : ℚ_[p]) r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_pow, Padic.norm_p]
      exact (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le (by omega : k ≤ 2 * n)).trans_lt
        (by simpa [zpow_neg, zpow_natCast] using hk)
    obtain ⟨x, hx⟩ := hball hy_ball
    have hx_fr : padicFract x = 0 := by
      by_contra hne
      have hfr0 : padicFract x ≠ padicFract 0 := by rwa [padicFract_zero_eq]
      have heq_norm : ‖exampleScalingUnstable p x‖ = (p : ℝ)⁻¹ * ‖x‖ := by
        have h := mul_p_add_of_biLipschitz_fract (u := x) (v := 0) (g := evenExpand p)
          (fun _ _ ↦ PadicInt.norm_le_one _) hfr0
        have h0eq : (p : ℚ_[p]) * padicFract (0 : ℚ_[p]) +
            (p : ℚ_[p]) * (evenExpand p (padicIntPart (0 : ℚ_[p])) : ℚ_[p]) = 0 := by
          rw [show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) from rfl, padicFract_coe,
            padicIntPart_coe, evenExpand_zero, PadicInt.coe_zero, mul_zero, add_zero]
        rw [h0eq, sub_zero, sub_zero] at h
        exact h
      have hge_x : (p : ℝ) ≤ ‖x‖ := by
        have h := norm_padicFract_sub_ge_p hfr0
        rwa [← norm_sub_eq_norm_padicFract_sub hfr0, sub_zero] at h
      have hge_R : 1 ≤ ‖exampleScalingUnstable p x‖ := by
        rw [heq_norm]
        calc (1 : ℝ) = (p : ℝ)⁻¹ * p := (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm
          _ ≤ (p : ℝ)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hge_x inv_p_pos.le
      have hy_lt : ‖y‖ < 1 := by
        rw [norm_pow, Padic.norm_p]; exact pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by omega)
      rw [hx] at hge_R; linarith
    have hmem : ((p : ℤ_[p]) ^ (2 * n)) ∈ Set.range (exampleScalingUnstableInt p) := by
      refine ⟨padicIntPart x, PadicInt.ext ?_⟩
      dsimp [exampleScalingUnstableInt]
      have hx' : (p : ℚ_[p]) * (evenExpand p (padicIntPart x) : ℚ_[p]) = y := by
        have hx0 := hx; dsimp [exampleScalingUnstable] at hx0
        rwa [hx_fr, mul_zero, zero_add] at hx0
      exact hx'
    exact not_mem_range_exampleScalingUnstableInt k hmem
  have hnbilip : ¬ ∃ c₁ c₂, IsBiLipschitzContraction c₁ c₂ (exampleScalingUnstable p) := by
    rintro ⟨c₁, c₂, hbilip⟩
    obtain ⟨hc₁, _, _, hlip⟩ := isBiLipschitzContraction_iff.mp hbilip
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc₁ (inv_p_lt_one (p := p))
    have hbd := (hlip (((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) 0).1
    have hnorm0 : ‖(((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) - 0‖ ≤ 1 := by
      rw [sub_zero, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
    rw [hnorm, show (if ‖(((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) - 0‖ ≤ 1 then
        (p : ℝ)⁻¹ * ‖(((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) - 0‖ ^ 2
        else (p : ℝ)⁻¹ * ‖(((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) - 0‖) =
        (p : ℝ)⁻¹ * ‖(((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) - 0‖ ^ 2 by simp only [hnorm0, ↓reduceIte],
      sub_zero, PadicInt.norm_coe, norm_pow, PadicInt.norm_p, sq, ← mul_assoc] at hbd
    have hle : (p : ℝ)⁻¹ ^ k * c₁ ≤ (p : ℝ)⁻¹ ^ k * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k) := by linarith
    have hle' := le_of_mul_le_mul_left hle (pow_pos inv_p_pos k)
    have hlt' : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k < (p : ℝ)⁻¹ ^ k := by
      calc (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k < 1 * (p : ℝ)⁻¹ ^ k :=
            mul_lt_mul_of_pos_right inv_p_lt_one (pow_pos inv_p_pos k)
        _ = (p : ℝ)⁻¹ ^ k := one_mul _
    linarith
  have hnlss : ¬ IsLipschitzStructurallyStable (exampleScalingUnstable p) := fun hlss ↦ by
    obtain ⟨δ, hδ, hstab⟩ := isLipschitzStructurallyStable_iff.mp hlss
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hδ
    have hpow_le : (p : ℝ)⁻¹ ^ (n + 1) ≤ δ :=
      (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le (Nat.le_succ n)).trans
        (by simpa [zpow_neg, zpow_natCast] using hn.le)
    let φ : ℚ_[p] → ℚ_[p] := fun x ↦
      -(((padicIntPart x).digit n : ℚ_[p]) * (p : ℚ_[p]) ^ (2 * n + 1))
    have hφ : IsDeltaLipschitz φ δ := by
      have hbd : ∀ x : ℚ_[p], ‖φ x‖ ≤ (p : ℝ)⁻¹ ^ (2 * n + 1) := fun x ↦ by
        dsimp [φ]; rw [norm_neg, norm_mul, norm_pow, Padic.norm_p]
        have hd1 : ‖(((padicIntPart x).digit n : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
          rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
        exact mul_le_of_le_one_left (pow_nonneg inv_p_pos.le _) (by simpa using hd1)
      refine isDeltaLipschitz_iff.mpr ⟨fun x y ↦ ?_, fun x ↦ (hbd x).trans
        ((pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le (by omega : n + 1 ≤ 2 * n + 1)).trans
          hpow_le)⟩
      by_cases hxy : ‖x - y‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
      · have hfr : padicFract x = padicFract y :=
          padicFract_eq_of_norm_sub_le_one
            (hxy.trans (zpow_le_one_of_nonpos₀ p_gt_one_real.le (by omega)))
        have hzip : ‖padicIntPart x - padicIntPart y‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          simpa [← norm_sub_eq_norm_padicIntPart_sub hfr] using hxy
        have hdig := digit_eq_of_norm_sub_le_pow hzip n le_rfl
        simp [φ, hdig, norm_nonneg, hδ.le, mul_nonneg]
      · have hge : (p : ℝ)⁻¹ ^ n ≤ ‖x - y‖ := by
          by_cases hfr : padicFract x = padicFract y
          · have hzip_gt : (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < ‖padicIntPart x - padicIntPart y‖ := by
              rw [← norm_sub_eq_norm_padicIntPart_sub hfr]
              exact lt_of_not_ge hxy
            have hne : padicIntPart x - padicIntPart y ≠ 0 := by
              rintro h0; rw [h0, norm_zero] at hzip_gt
              linarith [zpow_pos (p_pos_real (p := p)) (-((n + 1 : ℕ) : ℤ))]
            have hval : (padicIntPart x - padicIntPart y).valuation ≤ n := by
              rw [PadicInt.norm_eq_zpow_neg_valuation hne] at hzip_gt
              by_contra! hgt
              have hle_z :
                  -((padicIntPart x - padicIntPart y).valuation : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by
                omega
              exact (zpow_le_zpow_right₀ p_gt_one_real.le hle_z).not_gt hzip_gt
            rw [norm_sub_eq_norm_padicIntPart_sub hfr, PadicInt.norm_eq_zpow_neg_valuation hne]
            simpa [zpow_neg, zpow_natCast] using zpow_le_zpow_right₀ p_gt_one_real.le
              (by omega : -((n : ℕ) : ℤ) ≤ -((padicIntPart x - padicIntPart y).valuation : ℤ))
          · exact (pow_le_one₀ inv_p_pos.le inv_p_lt_one.le).trans
              (norm_sub_eq_norm_padicFract_sub hfr ▸ (norm_padicFract_sub_gt_one hfr).le)
        calc ‖φ x - φ y‖ ≤ max ‖φ x‖ ‖φ y‖ := by
              rw [sub_eq_add_neg]
              refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
              simp only [norm_neg, le_refl]
          _ ≤ (p : ℝ)⁻¹ ^ (2 * n + 1) := max_le (hbd x) (hbd y)
          _ = (p : ℝ)⁻¹ ^ (n + 1) * (p : ℝ)⁻¹ ^ n := by rw [← pow_add]; congr 1; omega
          _ ≤ δ * ‖x - y‖ := mul_le_mul hpow_le hge (pow_nonneg inv_p_pos.le n) hδ.le
    have hconj := hstab φ hφ
    have hinjR : Function.Injective (exampleScalingUnstable p) :=
      Function.LeftInverse.injective (congrFun hleft)
    have hninjT : ¬ Function.Injective (exampleScalingUnstable p + φ) := fun hinjT ↦ by
      have h0 : (exampleScalingUnstable p + φ) 0 = 0 := by
        dsimp [Pi.add_apply, exampleScalingUnstable, φ]
        rw [padicFract_zero_eq, show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) from rfl,
          padicIntPart_coe, evenExpand_zero, PadicInt.zero_digit]
        simp
      have hpn_val : (exampleScalingUnstable p + φ) ((p : ℚ_[p]) ^ n) = 0 := by
        dsimp [Pi.add_apply, exampleScalingUnstable, φ]
        have hcoe : ((p : ℚ_[p]) ^ n) = (((p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
        rw [hcoe, padicFract_coe, padicIntPart_coe, mul_zero, zero_add, evenExpand_pow_p,
          digit_pow_p n n]
        simp only [↓reduceIte, Nat.cast_one, one_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
          pow_succ', add_neg_cancel]
      exact pow_ne_zero n hpq (hinjT (hpn_val.trans h0.symm))
    exact hninjT (hconj.injective_iff.mp hinjR)
  exact ⟨hcontr, hscal, ⟨L, hleft⟩, hnopen, hnbilip, hnlss⟩

end ScalingUnstableExample

end Dynamics.PadicNonInvertible
