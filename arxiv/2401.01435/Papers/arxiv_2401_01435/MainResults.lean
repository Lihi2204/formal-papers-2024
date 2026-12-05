module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Sengupta, "Nilpotent polynomials over
   $\mathbb{Z}$", arXiv:2401.01435, https://arxiv.org/abs/2401.01435. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2401_01435.SmallClassification

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Main Bounds and Index-`|r|` Classifications

Formalization under standard Lean axioms of Section 4.1 (`Theorem 4.1`, `Corollary 4.2`,
`Theorem 4.3`, `Corollary 4.4`), the Introduction main theorems (`Theorem 1.5`, `Theorem 1.6`, the
$m_{\mathrm{max}}(r)$ formula, and the `r = 2, -2, 3, 4` sequence classifications of `Definition
1.1`), and the closing sharpness and non-divisibility examples (`Section 4.2`, `main.tex:823-833`)
of Sayak Sengupta's *Nilpotent polynomials over $\mathbb{Z}$* (`arXiv:2401.01435v4`).

## Main declarations

* `nilpotencyIndex_le_of_gt_three`, `nilpotentSet_eq_biUnion_of_gt_three`,
  `nilpotentIntSeq_eq_biUnion_of_gt_three` (**Theorem 4.1**): for every integer `r > 3` and
  `u ∈ nilpotentIndexSet r m`, `(m : ℤ) ≤ r`, so
  $N_r = \bigsqcup_{i = 1}^r N_{r, i}$ for both polynomials and nilpotent integer sequences.
* `nilpotencyIndex_le_natAbs_of_three_le`, `nilpotencyIndex_le_natAbs_add_two_of_le_two`
  (**Corollary 4.2**), `nilpotencyIndex_le_natAbs_add_two` (**Theorem 1.5**): sharp upper bounds on
  `nilpotencyIndex u r` across all `r : ℤ`.
* `maxNilpotencyIndex`, `isGreatest_maxNilpotencyIndex`, `isGreatest_maxNilpotencyIndex_intSeq`
  (**Section 1.1 $m_{\mathrm{max}}(r)$ formula**): exact maximum nilpotency index / sequence length
  attained in $N_r$ for every `r : ℤ`.
* `nilpotentIntSeq_two_eq`, `nilpotentIntSeq_neg_two_eq`, `nilpotentIntSeq_three_eq`,
  `nilpotentIntSeq_four_eq` (**Section 1.1 / Definition 1.1 sequence classifications**): explicit
  finite lists of nilpotent integer sequences for `r = 2, -2, 3, 4`.
* `mem_nilpotentIndexSet_self_of_gt_three_iff`, `eq_form_of_mem_nilpotentIndexSet_self`
  (**Theorem 4.3**): classification of $N_{r, r}$ for all `r > 3`.
* `mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff`, `counterexample_cor44_endpoint_sign`,
  `counterexample_cor44_forward_endpoint_sign` (**Corollary 4.4**): classification of $N_{r, |r|}$
  for all `r < -3`, together with forward and backward counterexamples to the literal `x + r`
  endpoint.
* `mem_nilpotentIndexSet_natAbs_of_five_le_iff`, `counterexample_thm16_neg_five`,
  `counterexample_thm16_forward_neg_five` (**Theorem 1.6**): unified classification of
  $N_{r, |r|}$ for all `|r| ≥ 5`, together with forward and backward counterexamples at `r = -5`.
* `stepBound_attained_of_ge_three`, `example_N_5_4_not_dvd` (**Section 4.2 closing remarks**):
  attainment of `nilpotentStepBound r = k` at `r = k! - k - 1` (`k ≥ 3`) by a polynomial in
  $N_{r, k + 1}^k$, and `-X^3 + 12*X^2 - 43*X + 46 ∈ N_{5, 4}` with `4 ∤ 5`.

## Source correspondence

* Section 1.1, sequence classifications for `r = 2, 3, 4` (`main.tex:117`):
  `nilpotentIntSeq_two_eq`, `nilpotentIntSeq_neg_two_eq`, `nilpotentIntSeq_three_eq`,
  `nilpotentIntSeq_four_eq`.
* Section 1.1, $m_{\mathrm{max}}(r)$ display (`main.tex:119-122`): `maxNilpotencyIndex`,
  `isGreatest_maxNilpotencyIndex`, `isGreatest_maxNilpotencyIndex_intSeq`.
* Section 1.3, `Theorem 1.5` (`main.tex:169-171`): `nilpotencyIndex_le_natAbs_add_two`.
* Section 1.3, `Theorem 1.6` (`main.tex:173-175`): `mem_nilpotentIndexSet_natAbs_of_five_le_iff`,
  `counterexample_thm16_neg_five`, `counterexample_thm16_forward_neg_five`.
* Section 4.1, `Theorem 4.1` (`main.tex:531-533`): `nilpotencyIndex_le_of_gt_three`,
  `nilpotentSet_eq_biUnion_of_gt_three`, `nilpotentIntSeq_eq_biUnion_of_gt_three`.
* Section 4.1, `Corollary 4.2` (`main.tex:569-571`): `nilpotencyIndex_le_natAbs_of_three_le`,
  `nilpotencyIndex_le_natAbs_add_two_of_le_two`.
* Section 4.1, `Theorem 4.3` (`main.tex:575-582`): `mem_nilpotentIndexSet_self_of_gt_three_iff`,
  `eq_form_of_mem_nilpotentIndexSet_self`.
* Section 4.1, `Corollary 4.4` (`main.tex:610-617`):
  `mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff`, `counterexample_cor44_endpoint_sign`,
  `counterexample_cor44_forward_endpoint_sign`.
* Section 4.2, closing discussion (`main.tex:823-833`): `stepBound_attained_of_ge_three`,
  `example_N_5_4_not_dvd`.

## Formalization Notes

* In Theorem 1.6 (`main.tex:173-175`), for negative `r` (`|r| ≥ 5`, `ε = sgn(r) = -1`), the
  nilpotency index is `|r|` rather than `r`, and the final factor of
  $\prod_{j=1}^{|r|} (x - j\varepsilon)$ is `x - |r|ε = x - r` rather than `x - εr`
  (`counterexample_thm16_neg_five`, `counterexample_thm16_forward_neg_five`).
* In Corollary 4.4 (`main.tex:610-617`), for `r < -3`, the ellipsis `(x + 1) ⋯ (x + r)` denotes
  $\prod_{j=1}^{|r|} (x + j) = (x + 1) \cdots (x - r)$ rather than ending at `x + r`
  (`counterexample_cor44_endpoint_sign`, `counterexample_cor44_forward_endpoint_sign`). See
  `Papers/arxiv_2401_01435/README.md` (Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section StepReductionHelpers

private lemma abs_dvd_of_dvd {d n : ℤ} (h : d ∣ n) : |(d : ℤ)| ∣ n := by
  rcases abs_choice d with hd | hd <;> rw [hd]
  · exact h
  · exact neg_dvd.mpr h

private lemma two_le_abs_of_ne {d : ℤ} (h0 : d ≠ 0) (h1 : d ≠ 1) (hm1 : d ≠ -1) : 2 ≤ |d| := by
  rcases le_or_gt 0 d with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg h]; omega

private lemma two_le_abs_of_abs_ne_one {d : ℤ} (h0 : d ≠ 0) (ha1 : |d| ≠ 1) : 2 ≤ |d| := by
  rcases le_or_gt 0 d with h | h
  · rw [abs_of_nonneg h] at ha1 ⊢; omega
  · rw [abs_of_neg h] at ha1 ⊢; omega

/-- When `u ∈ nilpotentIndexSet r m` satisfies `ConsecutiveStepAt u r k` with `r > 0` and `k ≥ 1`,
`a = |iterDiff u r k|` satisfies `a ≥ k + 1` (and `a` is odd when `k ≥ 2`), and scaling `u` by `a`
produces `v ∈ nilpotentIndexSet b (m - k)` with `b > 0` and `a * b = r + k`. -/
private lemma scale_of_pos_consecutiveStepAt {r : ℤ} (hr : 0 < r) {m k : ℕ} (hk1 : 1 ≤ k)
    {u : ℤ[X]} (hu : u ∈ nilpotentIndexSet r m) (hk : ConsecutiveStepAt u r k) :
    ∃ (a b : ℤ) (v : ℤ[X]),
      a = |iterDiff u r k| ∧
      (k : ℤ) + 1 ≤ a ∧
      (2 ≤ k → ¬ ((2 : ℤ) ∣ a)) ∧
      0 < b ∧
      a * b = r + k ∧
      C a * v = u.comp (C a * X) ∧
      v ∈ nilpotentIndexSet b (m - k) := by
  have hkm : k < m := by
    rw [← hu.2]
    exact lt_nilpotencyIndex_of_consecutiveStepAt hr hk hu.1
  obtain ⟨hd_ne, hd_rk, hd_u0⟩ := abs_iterDiff_dvd_eval_zero hr hu hk
  set d := iterDiff u r k
  set a := |d|
  have ha_pos : 0 < a := abs_pos.mpr hd_ne
  have hd_ne_one : d ≠ 1 := by
    intro h1
    apply hk.2
    have hdef : d = u.eval (r + k) - (r + k) := by
      dsimp only [d]
      rw [iterDiff_def, Function.iterate_succ_apply', iterate_eval_eq_add_of_le hk le_rfl]
    omega
  have hd_ne_neg_one : d ≠ -1 := by
    intro hm1
    have hdef : d = u.eval (r + k) - (r + k) := by
      dsimp only [d]
      rw [iterDiff_def, Function.iterate_succ_apply', iterate_eval_eq_add_of_le hk le_rfl]
    have hurk : u.eval (r + k) = r + (k - 1 : ℕ) := by omega
    have hurk1 : u.eval (r + (k - 1 : ℕ)) = r + k := by
      have h := hk.1 (k - 1) (by omega)
      omega
    refine not_nilpotent_of_cycle2 (u := u) (r := r)
      (a := r + (k - 1 : ℕ)) (b := r + k) (j := k - 1) ?_ ?_ hurk1 hurk
      (by omega) (by omega) hu.1
    · intro i hi
      rw [iterate_eval_eq_add_of_le hk (by omega)]
      omega
    · exact iterate_eval_eq_add_of_le hk (by omega)
  have ha_ge2 : 2 ≤ d.natAbs := by
    rcases Int.natAbs_eq d with hd | hd <;> omega
  obtain ⟨g, _, _, hid_eq, _⟩ := eq_add_prod_mul_of_consecutiveStepAt hk
  have ha_dvd_d : a ∣ d := abs_dvd_of_dvd dvd_rfl
  have ha_gt_k : (k : ℤ) + 1 ≤ a := by
    by_contra hlt
    have hnat_le : d.natAbs ≤ k := by
      have ha_eq : (d.natAbs : ℤ) = a := Int.natCast_natAbs d
      omega
    have hfac_dvd : (d.natAbs : ℤ) ∣ (k.factorial : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_factorial (by omega) hnat_le)
    have ha_dvd_fac : a ∣ (k.factorial : ℤ) * g.eval (r + k) := by
      dsimp only [a]
      rw [← Int.natCast_natAbs d]
      exact dvd_mul_of_dvd_left hfac_dvd _
    have ha_dvd_one : a ∣ 1 := by
      have h1 : 1 = d - (k.factorial : ℤ) * g.eval (r + k) := by
        change 1 = iterDiff u r k - _
        linarith
      rw [h1]
      exact dvd_sub ha_dvd_d ha_dvd_fac
    have ha_le1 : a ≤ 1 := Int.le_of_dvd zero_lt_one ha_dvd_one
    have ha_eq : (d.natAbs : ℤ) = a := Int.natCast_natAbs d
    omega
  have ha_odd : 2 ≤ k → ¬ ((2 : ℤ) ∣ a) := by
    intro hk2 h2a
    have h2d : (2 : ℤ) ∣ d := dvd_trans h2a ha_dvd_d
    have h2fac : (2 : ℤ) ∣ (k.factorial : ℤ) * g.eval (r + k) := by
      refine dvd_mul_of_dvd_left ?_ _
      exact Int.ofNat_dvd.mpr (Nat.dvd_factorial (by decide) hk2)
    have h21 : (2 : ℤ) ∣ 1 := by
      have h1 : 1 = d - (k.factorial : ℤ) * g.eval (r + k) := by
        change 1 = iterDiff u r k - _
        linarith
      rw [h1]
      exact dvd_sub h2d h2fac
    omega
  have ha_rk : a ∣ (r + k) := abs_dvd_of_dvd hd_rk
  have ha_u0 : a ∣ u.eval 0 := abs_dvd_of_dvd hd_u0
  obtain ⟨b, hab⟩ := ha_rk
  have hb_pos : 0 < b := by
    by_contra hle
    have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by omega)
    omega
  obtain ⟨v, hv⟩ := exists_scaleDiv_of_dvd_eval_zero u ha_u0
  have hitk : (fun x ↦ u.eval x)^[k] r = a * b := by
    rw [iterate_eval_eq_add_of_le hk le_rfl, hab]
  have hv_mem := scaleDiv_mem_nilpotentIndexSet ha_pos.ne' hv hkm hu hitk
  exact ⟨a, b, v, rfl, ha_gt_k, ha_odd, hb_pos, hab.symm, hv, hv_mem⟩

private lemma nilpotencyIndex_le_of_small_pos {b : ℤ} {n : ℕ} {v : ℤ[X]}
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) (hv : v ∈ nilpotentIndexSet b n) :
    (b = 1 ∧ n ≤ 3) ∨ (b = 2 ∧ n ≤ 4) ∨ (b = 3 ∧ n ≤ 3) := by
  rcases show b = 1 ∨ b = 2 ∨ b = 3 by omega with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, hv.2 ▸ nilpotencyIndex_le_three_of_mem_one hv.1⟩
  · exact Or.inr (Or.inl ⟨rfl, hv.2 ▸ nilpotencyIndex_le_four_of_mem_two hv.1⟩)
  · exact Or.inr (Or.inr ⟨rfl, hv.2 ▸ nilpotencyIndex_le_three_of_mem_three hv.1⟩)

end StepReductionHelpers

section Theorem41

/-- For every integer `r > 3` and polynomial `u ∈ nilpotentIndexSet r m`, `(m : ℤ) ≤ r`. -/
theorem nilpotencyIndex_le_of_gt_three {r : ℤ} (hr : 3 < r) {m : ℕ} {u : ℤ[X]}
    (hu : u ∈ nilpotentIndexSet r m) :
    (m : ℤ) ≤ r := by
  have h4 : 4 ≤ r := by omega
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r - 4)
  have hr_eq : r = 4 + (d : ℤ) := by omega
  rw [hr_eq] at hu ⊢
  clear hr h4 hd hr_eq r
  induction d using Nat.strong_induction_on generalizing m u with
  | ind d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa using Int.ofNat_le.mpr (hu.2 ▸ nilpotencyIndex_le_four_of_mem_four hu.1)
    · set R : ℤ := 4 + (d : ℤ)
      have hR5 : 5 ≤ R := by omega
      obtain ⟨k, hk⟩ := exists_consecutiveStepAt_of_nilpotent (by omega) hu.1
      have hk_le : k ≤ nilpotentStepBound R :=
        consecutiveStepCount_le_stepBound (by omega) (by omega) hu hk
      have hkm : k < m := by
        rw [← hu.2]
        exact lt_nilpotencyIndex_of_consecutiveStepAt (by omega) hk hu.1
      rcases eq_or_ne k 0 with rfl | hk0
      · obtain ⟨hd0_ne, hd0_R, hd0_u0⟩ := abs_iterDiff_dvd_eval_zero (by omega) hu hk
        have hd0_ne1 : iterDiff u R 0 ≠ 1 := by
          intro h1
          apply hk.2
          simp only [Nat.cast_zero, add_zero]
          rw [iterDiff_zero] at h1
          omega
        by_cases hd0_neg1 : iterDiff u R 0 = -1
        · have huR : u.eval R = R - 1 := by
            rw [iterDiff_zero] at hd0_neg1
            omega
          have hm1 : 1 < m := by
            rcases show m = 1 ∨ 1 < m by omega with rfl | hgt
            · have hz := hu.2 ▸ iterate_eval_nilpotencyIndex hu.1
              rw [Function.iterate_one, huR] at hz
              omega
            · exact hgt
          obtain ⟨h_eval_nil, h_idx⟩ := isNilpotentAt_eval_of_one_lt hu.1 (hu.2 ▸ hm1)
          rw [huR, hu.2] at h_idx
          rw [huR] at h_eval_nil
          have hmem_prev : u ∈ nilpotentIndexSet (4 + ((d - 1 : ℕ) : ℤ)) (m - 1) := by
            have hR_sub : R - 1 = 4 + ((d - 1 : ℕ) : ℤ) := by omega
            rw [← hR_sub]
            exact ⟨h_eval_nil, by omega⟩
          have hprev := ih (d - 1) (by omega) hmem_prev
          omega
        · set a := |iterDiff u R 0|
          have ha_ge2 : 2 ≤ a := two_le_abs_of_ne hd0_ne hd0_ne1 hd0_neg1
          have ha_R : a ∣ R := abs_dvd_of_dvd (by simpa using hd0_R)
          have ha_u0 : a ∣ u.eval 0 := abs_dvd_of_dvd hd0_u0
          obtain ⟨b, hab⟩ := ha_R
          have hb_pos : 0 < b := by
            by_contra hle
            have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            omega
          obtain ⟨v, hv⟩ := exists_scaleDiv_of_dvd_eval_zero u ha_u0
          have hv_mem : v ∈ nilpotentIndexSet b m := by
            simpa using scaleDiv_mem_nilpotentIndexSet (a := a) (b := b) (by omega) hv hkm hu
              (by simpa using hab)
          have hb_lt : b < R := by
            have h2b : 2 * b ≤ a * b := mul_le_mul_of_nonneg_right ha_ge2 hb_pos.le
            omega
          by_cases hb4 : 4 ≤ b
          · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b - 4)
            have hbj : b = 4 + (j : ℤ) := by omega
            rw [hbj] at hv_mem
            have hij := ih j (by omega) hv_mem
            omega
          · rcases nilpotencyIndex_le_of_small_pos hb_pos (by omega) hv_mem with
                ⟨_, hm3⟩ | ⟨_, hm4⟩ | ⟨_, hm3⟩ <;> omega
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        obtain ⟨a, b, v, _, ha_gt, ha_odd, hb_pos, hab, _, hv_mem⟩ :=
          scale_of_pos_consecutiveStepAt (by omega) hk1 hu hk
        rcases eq_or_ne d 1 with rfl | hd1
        · have hR_eq : R = 5 := rfl
          have hk3 : k ≤ 3 := by
            rwa [hR_eq, nilpotentStepBound_eq_three_of_le_eighteen (by norm_num) (by norm_num)]
              at hk_le
          have hk_ne3 : k ≠ 3 := by
            rintro rfl
            have hab8 : a * b = 8 := by simpa [hR_eq] using hab
            have hb_le2 : b ≤ 2 := by
              have : 4 * b ≤ a * b := mul_le_mul_of_nonneg_right (by omega : 4 ≤ a) hb_pos.le
              omega
            rcases show b = 1 ∨ b = 2 by omega with rfl | rfl
            · exact ha_odd (by decide) ⟨4, by omega⟩
            · exact ha_odd (by decide) ⟨2, by omega⟩
          rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
          · have hab6 : a * b = 6 := by simpa [hR_eq] using hab
            have hb3 : b ≤ 3 := by
              have : 2 * b ≤ a * b := mul_le_mul_of_nonneg_right (by omega : 2 ≤ a) hb_pos.le
              omega
            rcases nilpotencyIndex_le_of_small_pos hb_pos hb3 hv_mem with
                ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ <;> omega
          · have hab7 : a * b = 7 := by simpa [hR_eq] using hab
            have hb2 : b ≤ 2 := by
              have : 3 * b ≤ a * b := mul_le_mul_of_nonneg_right (by omega : 3 ≤ a) hb_pos.le
              omega
            rcases show b = 1 ∨ b = 2 by omega with rfl | rfl
            · have hm3 : m - 2 ≤ 3 := hv_mem.2 ▸ nilpotencyIndex_le_three_of_mem_one hv_mem.1
              omega
            · omega
        · have hR6 : 6 ≤ R := by omega
          have h2k : 2 * (k : ℤ) ≤ R :=
            le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 hk_le)
              (two_mul_nilpotentStepBound_le hR6)
          have hkb_bound : ((k : ℤ) + 1) * b ≤ R + k :=
            le_trans (mul_le_mul_of_nonneg_right ha_gt hb_pos.le) hab.le
          by_cases hb4 : 4 ≤ b
          · have h4k : 4 * (k : ℤ) ≤ b * (k : ℤ) :=
              mul_le_mul_of_nonneg_right hb4 (by omega)
            have hbk : b * (k : ℤ) + b = ((k : ℤ) + 1) * b := by ring
            have hb_lt : b < R := by omega
            obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b - 4)
            have hbj : b = 4 + (j : ℤ) := by omega
            rw [hbj] at hv_mem
            have hij : ((m - k : ℕ) : ℤ) ≤ 4 + (j : ℤ) := ih j (by omega) hv_mem
            omega
          · rcases nilpotencyIndex_le_of_small_pos hb_pos (by omega) hv_mem with
                ⟨_, hm3⟩ | ⟨rfl, hm4⟩ | ⟨_, hm3⟩
            · omega
            · by_cases hR7 : 7 ≤ R
              · by_cases hR8 : 8 ≤ R
                · omega
                · have hR_eq7 : R = 7 := by omega
                  have hk3 : k ≤ 3 := by
                    rwa [hR_eq7,
                      nilpotentStepBound_eq_three_of_le_eighteen (by norm_num) (by norm_num)]
                      at hk_le
                  omega
              · have hR_eq6 : R = 6 := by omega
                have hk3 : k ≤ 3 := by
                  rwa [hR_eq6,
                    nilpotentStepBound_eq_three_of_le_eighteen (by norm_num) (by norm_num)]
                    at hk_le
                have hk_even : k ≠ 1 ∧ k ≠ 3 := by
                  refine ⟨?_, ?_⟩ <;> rintro rfl <;> omega
                omega
            · omega

/-- Finite disjoint-union decomposition $N_r = \bigcup_{i = 1}^r N_{r, i}$ for every integer
`r > 3` (paired with `pairwise_disjoint_nilpotentIndexSet`). -/
theorem nilpotentSet_eq_biUnion_of_gt_three {r : ℤ} (hr : 3 < r) :
    nilpotentSet r = ⋃ i ∈ Finset.Icc 1 r.natAbs, nilpotentIndexSet r i := by
  ext u
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  constructor
  · intro hu
    refine ⟨nilpotencyIndex u r, ⟨nilpotencyIndex_pos hu, ?_⟩, hu, rfl⟩
    have hle := nilpotencyIndex_le_of_gt_three hr ⟨hu, rfl⟩
    omega
  · rintro ⟨i, _, hu⟩
    exact hu.1

/-- Finite disjoint-union decomposition $N_r = \bigcup_{i = 1}^r N_{r, i}$ of nilpotent integer
sequences for every integer `r > 3` (paired with `pairwise_disjoint_nilpotentIntSeqSet`). -/
theorem nilpotentIntSeq_eq_biUnion_of_gt_three {r : ℤ} (hr : 3 < r) :
    nilpotentIntSeq r = ⋃ i ∈ Finset.Icc 1 r.natAbs, nilpotentIntSeqSet r i := by
  ext s
  simp only [mem_nilpotentIntSeq_iff, Set.mem_iUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨m, hm, hs⟩
    obtain ⟨u, hu, _⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm).1 hs
    have hle : (m : ℤ) ≤ r := nilpotencyIndex_le_of_gt_three hr hu
    exact ⟨m, ⟨hm, by omega⟩, hs⟩
  · rintro ⟨i, ⟨hi1, _⟩, hs⟩
    exact ⟨i, hi1, hs⟩

end Theorem41

section Corollary42AndTheorem15

/-- For any integer `r` with `3 ≤ r.natAbs` and any `u ∈ nilpotentIndexSet r m`, `m ≤ r.natAbs`. -/
theorem nilpotencyIndex_le_natAbs_of_three_le {r : ℤ} (hr : 3 ≤ r.natAbs) {m : ℕ} {u : ℤ[X]}
    (hu : u ∈ nilpotentIndexSet r m) :
    m ≤ r.natAbs := by
  rcases lt_or_gt_of_ne (show r ≠ 0 by omega) with hneg | hpos
  · have hu' : negConj u ∈ nilpotentIndexSet (-r) m :=
      (negConj_mem_nilpotentIndexSet_iff u r m).mp hu
    rcases show -r = 3 ∨ 3 < -r by omega with hr3 | hr_gt
    · rw [hr3] at hu'
      have hle := hu'.2 ▸ nilpotencyIndex_le_three_of_mem_three hu'.1
      omega
    · have hle := nilpotencyIndex_le_of_gt_three hr_gt hu'
      omega
  · rcases show r = 3 ∨ 3 < r by omega with rfl | hr_gt
    · exact hu.2 ▸ nilpotencyIndex_le_three_of_mem_three hu.1
    · have hle := nilpotencyIndex_le_of_gt_three hr_gt hu
      omega

/-- For any integer `r` with `r.natAbs ≤ 2` and any `u ∈ nilpotentIndexSet r m`,
`m ≤ r.natAbs + 2`. -/
theorem nilpotencyIndex_le_natAbs_add_two_of_le_two {r : ℤ} (hr : r.natAbs ≤ 2) {m : ℕ}
    {u : ℤ[X]} (hu : u ∈ nilpotentIndexSet r m) :
    m ≤ r.natAbs + 2 := by
  rcases show r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 by omega with
      rfl | rfl | rfl | rfl | rfl
  · exact hu.2 ▸ nilpotencyIndex_le_four_of_mem_neg_two hu.1
  · exact hu.2 ▸ nilpotencyIndex_le_three_of_mem_neg_one hu.1
  · exact hu.2 ▸ nilpotencyIndex_le_two_of_mem_zero hu.1
  · exact hu.2 ▸ nilpotencyIndex_le_three_of_mem_one hu.1
  · exact hu.2 ▸ nilpotencyIndex_le_four_of_mem_two hu.1

/-- For every integer `r` and polynomial `u` nilpotent at `r`, `nilpotencyIndex u r ≤ r.natAbs + 2`,
and moreover `nilpotencyIndex u r ≤ r.natAbs` whenever `3 ≤ r.natAbs`. -/
theorem nilpotencyIndex_le_natAbs_add_two {r : ℤ} {u : ℤ[X]} (hu : IsNilpotentAt u r) :
    nilpotencyIndex u r ≤ r.natAbs + 2 ∧
    (3 ≤ r.natAbs → nilpotencyIndex u r ≤ r.natAbs) := by
  have hmem : u ∈ nilpotentIndexSet r (nilpotencyIndex u r) := ⟨hu, rfl⟩
  refine ⟨?_, fun hr3 ↦ nilpotencyIndex_le_natAbs_of_three_le hr3 hmem⟩
  by_cases hr2 : r.natAbs ≤ 2
  · exact nilpotencyIndex_le_natAbs_add_two_of_le_two hr2 hmem
  · have h := nilpotencyIndex_le_natAbs_of_three_le (by omega) hmem
    omega

/-- Explicit formula $m_{\mathrm{max}}(r)$ for the largest nilpotency index `m` such that
`nilpotentIndexSet r m` is non-empty (`2` at `r = 0`, `3` at `|r| = 1`, `4` at `|r| = 2`, and
`|r|` for `|r| ≥ 3`). -/
def maxNilpotencyIndex (r : ℤ) : ℕ :=
  if r = 0 then 2
  else if r.natAbs = 1 then 3
  else if r.natAbs = 2 then 4
  else r.natAbs

lemma maxNilpotencyIndex_def (r : ℤ) :
    maxNilpotencyIndex r =
      if r = 0 then 2
      else if r.natAbs = 1 then 3
      else if r.natAbs = 2 then 4
      else r.natAbs :=
  rfl

private lemma int_sign_of_pos {r : ℤ} (hr : 0 < r) : r.sign = 1 := by
  cases r with
  | ofNat n =>
    cases n with
    | zero => exact absurd hr (lt_irrefl 0)
    | succ k => rfl
  | negSucc k => exact absurd hr (not_lt_of_gt (Int.negSucc_lt_zero k))

private lemma int_sign_of_neg {r : ℤ} (hr : r < 0) : r.sign = -1 := by
  cases r with
  | ofNat n => exact absurd hr (not_lt_of_ge (Int.natCast_nonneg n))
  | negSucc k => rfl

/-- `maxNilpotencyIndex r` is the greatest `m : ℕ` for which `nilpotentIndexSet r m` is non-empty.
-/
theorem isGreatest_maxNilpotencyIndex (r : ℤ) :
    IsGreatest {m : ℕ | (nilpotentIndexSet r m).Nonempty} (maxNilpotencyIndex r) := by
  refine ⟨?_, ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0
      rw [maxNilpotencyIndex_def]
      simp only [↓reduceIte]
      refine ⟨(X - C 1) * (X * 0 - 1), ?_⟩
      rw [mem_nilpotentIndexSet_zero_iff]
      exact Or.inr ⟨rfl, 1, one_ne_zero, 0, rfl⟩
    · by_cases hr1 : r.natAbs = 1
      · have hval : maxNilpotencyIndex r = 3 := by
          simp [maxNilpotencyIndex_def, hr0, hr1]
        rw [hval]
        rcases show r = 1 ∨ r = -1 by omega with rfl | rfl
        · refine ⟨-C 2 * X ^ 2 + C 7 * X - C 3, ?_⟩
          rw [mem_nilpotentIndexSet_one_iff]
          exact Or.inr (Or.inr ⟨rfl, 0, by ring⟩)
        · refine ⟨C 2 * X ^ 2 + C 7 * X + C 3, ?_⟩
          rw [mem_nilpotentIndexSet_neg_one_iff]
          exact Or.inr (Or.inr ⟨rfl, 0, by ring⟩)
      · by_cases hr2 : r.natAbs = 2
        · have hval : maxNilpotencyIndex r = 4 := by
            simp [maxNilpotencyIndex_def, hr0, hr2]
          rw [hval]
          rcases show r = 2 ∨ r = -2 by omega with rfl | rfl
          · refine ⟨-(X - C 5) * (X ^ 2 - C 4 * X + C 5), ?_⟩
            rw [mem_nilpotentIndexSet_two_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, by ring⟩))))
          · refine ⟨-(X + C 5) * (X ^ 2 + C 4 * X + C 5), ?_⟩
            rw [mem_nilpotentIndexSet_neg_two_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, by ring⟩))))
        · have hr3 : 3 ≤ r.natAbs := by omega
          have hval : maxNilpotencyIndex r = r.natAbs := by
            simp [maxNilpotencyIndex_def, hr0, hr1, hr2]
          rw [hval]
          have hdvd : ((r.natAbs : ℤ) : ℤ) ∣ r := by
            rcases Int.natAbs_eq r with h | h
            · exact ⟨1, by omega⟩
            · exact ⟨-1, by omega⟩
          exact ⟨X - C (r / (r.natAbs : ℤ)),
            X_sub_C_div_mem_nilpotentIndexSet hr0 (by omega) hdvd⟩
  · rintro m ⟨u, hu⟩
    by_cases hr0 : r = 0
    · subst hr0
      simpa [maxNilpotencyIndex_def] using
        nilpotencyIndex_le_natAbs_add_two_of_le_two (by decide) hu
    · by_cases hr1 : r.natAbs = 1
      · have h := nilpotencyIndex_le_natAbs_add_two_of_le_two (by omega) hu
        simp [maxNilpotencyIndex_def, hr0, hr1]
        omega
      · by_cases hr2 : r.natAbs = 2
        · have h := nilpotencyIndex_le_natAbs_add_two_of_le_two (by omega) hu
          simp [maxNilpotencyIndex_def, hr0, hr2]
          omega
        · have h := nilpotencyIndex_le_natAbs_of_three_le (by omega) hu
          simpa [maxNilpotencyIndex_def, hr0, hr1, hr2] using h

/-- `maxNilpotencyIndex r` is the greatest length `m : ℕ` for which `nilpotentIntSeqSet r m`
is nonempty (`v4` $m_{\mathrm{max}}(r)$ formula). -/
theorem isGreatest_maxNilpotencyIndex_intSeq (r : ℤ) :
    IsGreatest {m : ℕ | (nilpotentIntSeqSet r m).Nonempty} (maxNilpotencyIndex r) := by
  have hset :
      {m : ℕ | (nilpotentIntSeqSet r m).Nonempty} = {m : ℕ | (nilpotentIndexSet r m).Nonempty} :=
    Set.ext fun _ ↦ nilpotentIntSeqSet_nonempty_iff
  rw [hset]
  exact isGreatest_maxNilpotencyIndex r

end Corollary42AndTheorem15

section SequenceClassifications

private lemma pair_zero_mem_nilpotentIntSeq (r : ℤ) :
    [r, 0] ∈ nilpotentIntSeq r := by
  rw [mem_nilpotentIntSeq_iff]
  exact ⟨1, Nat.one_pos, (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq Nat.one_pos).mpr
    ⟨(X - C r) * 1, X_sub_C_mul_mem_nilpotentIndexSet r 1, finiteOrbitSeq_one_of_eval (by simp)⟩⟩

private lemma triple_zero_mem_nilpotentIntSeq {u : ℤ[X]} {r a : ℤ}
    (ha : a ≠ 0) (h : u.eval r = a ∧ u.eval a = 0) :
    [r, a, 0] ∈ nilpotentIntSeq r := by
  have hu : u ∈ nilpotentIndexSet r 2 := by
    refine ⟨⟨2, by decide, ?_⟩, index_two_of_eval h.1 h.2 ha⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      h.1, h.2]
  rw [mem_nilpotentIntSeq_iff]
  exact ⟨2, by decide,
    (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide)).mpr
      ⟨u, hu, finiteOrbitSeq_two_of_eval h.1 h.2⟩⟩

private lemma quad_zero_mem_nilpotentIntSeq {u : ℤ[X]} {r a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : u.eval r = a ∧ u.eval a = b ∧ u.eval b = 0) :
    [r, a, b, 0] ∈ nilpotentIntSeq r := by
  have hu : u ∈ nilpotentIndexSet r 3 := by
    refine ⟨⟨3, by decide, ?_⟩, index_three_of_eval h.1 h.2.1 h.2.2 ha hb⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      h.1, h.2.1, h.2.2]
  rw [mem_nilpotentIntSeq_iff]
  exact ⟨3, by decide,
    (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide)).mpr
      ⟨u, hu, finiteOrbitSeq_three_of_eval h.1 h.2.1 h.2.2⟩⟩

private lemma quint_zero_mem_nilpotentIntSeq {u : ℤ[X]} {r a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : u.eval r = a ∧ u.eval a = b ∧ u.eval b = c ∧ u.eval c = 0) :
    [r, a, b, c, 0] ∈ nilpotentIntSeq r := by
  have hu : u ∈ nilpotentIndexSet r 4 := by
    refine ⟨⟨4, by decide, ?_⟩, index_four_of_eval h.1 h.2.1 h.2.2.1 h.2.2.2 ha hb hc⟩
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
      show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      h.1, h.2.1, h.2.2.1, h.2.2.2]
  rw [mem_nilpotentIntSeq_iff]
  exact ⟨4, by decide,
    (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide)).mpr
      ⟨u, hu, finiteOrbitSeq_four_of_eval h.1 h.2.1 h.2.2.1 h.2.2.2⟩⟩

/-- Complete classification of nilpotent integer sequences at `r = 2`. -/
theorem nilpotentIntSeq_two_eq :
    nilpotentIntSeq 2 =
      {[2, 0], [2, 1, 0], [2, 4, 0], [2, 3, 0], [2, 4, 6, 0], [2, 3, 4, 5, 0]} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    rw [mem_nilpotentIntSeq_iff] at hs
    rcases hs with ⟨m, hm, hs⟩
    obtain ⟨u, hu, rfl⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm).1 hs
    rw [← hu.2]
    exact finiteOrbitSeq_of_mem_two hu.1
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pair_zero_mem_nilpotentIntSeq 2
    · exact triple_zero_mem_nilpotentIntSeq (u := X - 1) (by decide)
        (by norm_num [eval_sub, eval_X, eval_one])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 2 * (X - C 4)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 3 * (X - C 3)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact quad_zero_mem_nilpotentIntSeq (u := -(X - 1) * (X - C 6)) (by decide) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X, eval_one])
    · exact quint_zero_mem_nilpotentIntSeq (u := -(X - C 5) * (X ^ 2 - C 4 * X + C 5))
        (by decide) (by decide) (by decide)
        (by norm_num [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X])

/-- Complete classification of nilpotent integer sequences at `r = -2`. -/
theorem nilpotentIntSeq_neg_two_eq :
    nilpotentIntSeq (-2) =
      {[-2, 0], [-2, -1, 0], [-2, -4, 0], [-2, -3, 0], [-2, -4, -6, 0], [-2, -3, -4, -5, 0]} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    rw [mem_nilpotentIntSeq_iff] at hs
    rcases hs with ⟨m, hm, hs⟩
    obtain ⟨u, hu, rfl⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm).1 hs
    rw [← hu.2]
    exact finiteOrbitSeq_of_mem_neg_two hu.1
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pair_zero_mem_nilpotentIntSeq (-2)
    · exact triple_zero_mem_nilpotentIntSeq (u := X + 1) (by decide)
        (by norm_num [eval_add, eval_X, eval_one])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 2 * (X + C 4)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_add, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 3 * (X + C 3)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_add, eval_C, eval_X])
    · exact quad_zero_mem_nilpotentIntSeq (u := (X + 1) * (X + C 6)) (by decide) (by decide)
        (by norm_num [eval_mul, eval_add, eval_C, eval_X, eval_one])
    · exact quint_zero_mem_nilpotentIntSeq (u := -(X + C 5) * (X ^ 2 + C 4 * X + C 5))
        (by decide) (by decide) (by decide)
        (by norm_num [eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X])

/-- Complete classification of nilpotent integer sequences at `r = 3`. -/
theorem nilpotentIntSeq_three_eq :
    nilpotentIntSeq 3 =
      {[3, 0], [3, 2, 0], [3, 6, 0], [3, 4, 0], [3, 2, 1, 0], [3, 4, 2, 0], [3, 4, 5, 0],
        [3, 2, 4, 0]} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    rw [mem_nilpotentIntSeq_iff] at hs
    rcases hs with ⟨m, hm, hs⟩
    obtain ⟨u, hu, rfl⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm).1 hs
    rw [← hu.2]
    exact finiteOrbitSeq_of_mem_three hu.1
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pair_zero_mem_nilpotentIntSeq 3
    · exact triple_zero_mem_nilpotentIntSeq (u := C 2 * (X - C 2)) (by decide)
        (by norm_num [eval_mul, eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 2 * (X - C 6)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 4 * (X - C 4)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact quad_zero_mem_nilpotentIntSeq (u := X - 1) (by decide) (by decide)
        (by norm_num [eval_sub, eval_X, eval_one])
    · exact quad_zero_mem_nilpotentIntSeq (u := -(C 3 * X - C 13) * (X - C 2))
        (by decide) (by decide) (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact quad_zero_mem_nilpotentIntSeq (u := -(X - C 5) * (C 3 * X - C 7))
        (by decide) (by decide) (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact quad_zero_mem_nilpotentIntSeq (u := -C 2 * (X - C 4)) (by decide) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])

/-- Complete classification of nilpotent integer sequences at `r = 4`. -/
theorem nilpotentIntSeq_four_eq :
    nilpotentIntSeq 4 =
      {[4, 0], [4, 3, 0], [4, 6, 0], [4, 2, 0], [4, 8, 0], [4, 5, 0], [4, 3, 2, 1, 0],
        [4, 5, 6, 3, 0]} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    rw [mem_nilpotentIntSeq_iff] at hs
    rcases hs with ⟨m, hm, hs⟩
    obtain ⟨u, hu, rfl⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm).1 hs
    rw [← hu.2]
    exact finiteOrbitSeq_of_mem_four hu.1
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pair_zero_mem_nilpotentIntSeq 4
    · exact triple_zero_mem_nilpotentIntSeq (u := C 3 * (X - C 3)) (by decide)
        (by norm_num [eval_mul, eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 3 * (X - C 6)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := X - C 2) (by decide)
        (by norm_num [eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 2 * (X - C 8)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact triple_zero_mem_nilpotentIntSeq (u := -C 5 * (X - C 5)) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])
    · exact quint_zero_mem_nilpotentIntSeq (u := X - 1) (by decide) (by decide) (by decide)
        (by norm_num [eval_sub, eval_X, eval_one])
    · exact quint_zero_mem_nilpotentIntSeq (u := -(C 2 * X - C 13) * (X - C 3))
        (by decide) (by decide) (by decide)
        (by norm_num [eval_mul, eval_neg, eval_sub, eval_C, eval_X])

end SequenceClassifications

section Theorem43AndCorollary44

private lemma Icc_one_eq_image_range (n : ℕ) :
    Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨i, _, hij⟩ ↦ by omega⟩

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ j ∈ Finset.Icc 1 n, f j) = ∏ i ∈ Finset.range n, f (i + 1) := by
  rw [Icc_one_eq_image_range, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]

private lemma prod_Icc_one_succ {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ j ∈ Finset.Icc 1 (n + 1), f j) = (∏ j ∈ Finset.Icc 1 n, f j) * f (n + 1) := by
  rw [prod_Icc_one_eq_prod_range, Finset.prod_range_succ, ← prod_Icc_one_eq_prod_range]

private lemma prod_Icc_four_sub :
    (∏ j ∈ Finset.Icc (1 : ℕ) 4, (X - C (j : ℤ) : ℤ[X])) =
      (X - 1) * (X - C 2) * (X - C 3) * (X - C 4) := by
  rw [prod_Icc_one_eq_prod_range]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.zero_add, Nat.reduceAdd,
    Nat.cast_one, Nat.cast_ofNat, C_1, one_mul]

private lemma prod_Icc_four_add :
    (∏ j ∈ Finset.Icc (1 : ℕ) 4, (X + C (j : ℤ) : ℤ[X])) =
      (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) := by
  rw [prod_Icc_one_eq_prod_range]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.zero_add, Nat.reduceAdd,
    Nat.cast_one, Nat.cast_ofNat, C_1, one_mul]

private lemma step_down_mem_nilpotentIndexSet {n : ℕ} (hn : 0 < n) (p : ℤ[X]) :
    (X - 1) + (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) * p ∈ nilpotentIndexSet (n : ℤ) n := by
  set u : ℤ[X] := (X - 1) + (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ))) * p
  have heval_le : ∀ j : ℕ, 1 ≤ j → j ≤ n → u.eval (j : ℤ) = (j : ℤ) - 1 := by
    intro j hj1 hjn
    have hprod0 : (∏ i ∈ Finset.Icc 1 n, (X - C (i : ℤ))).eval (j : ℤ) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hj1, hjn⟩) (by simp)
    simp only [u, eval_add, eval_sub, eval_mul, eval_X, eval_one, hprod0, zero_mul, add_zero]
  have hiter : ∀ t : ℕ, t ≤ n → (fun x ↦ u.eval x)^[t] (n : ℤ) = (n : ℤ) - t := by
    intro t htn
    induction t with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le htn)]
      have hsub : (n : ℤ) - (s : ℤ) = ((n - s : ℕ) : ℤ) := by omega
      rw [hsub, heval_le (n - s) (by omega) (by omega)]
      omega
  rw [mem_nilpotentIndexSet_iff_pos hn]
  refine ⟨?_, fun k hk0 hkn ↦ ?_⟩
  · rw [hiter n le_rfl, sub_self]
  · rw [hiter k hkn.le]
    omega

private lemma eval_prod_Icc_at_succ_ne_zero (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ) : ℤ[X])).eval ((n + 1 : ℕ) : ℤ) ≠ 0 := by
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  simp only [eval_sub, eval_X, eval_C]
  omega

/-- Classification of `nilpotentIndexSet r r.natAbs` (`N_{r, r}`) for every integer `r > 3`:
1. At `r = 4`, `u` is either `(X - 1) + (∏ j ∈ Icc 1 4, (X - C j)) * p` or
   `-2 * X^2 + 19 * X - 39 + p * (X - 3) * (X - 4) * (X - 5) * (X - 6)`.
2. For `r ≥ 5`, `u` must have the form `(X - 1) + (∏ j ∈ Icc 1 r.natAbs, (X - C j)) * p`. -/
theorem mem_nilpotentIndexSet_self_of_gt_three_iff {r : ℤ} (hr : 3 < r) {u : ℤ[X]} :
    u ∈ nilpotentIndexSet r r.natAbs ↔
      (r = 4 ∧
        ((∃ p : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc (1 : ℕ) 4, (X - C (j : ℤ))) * p) ∨
         (∃ p : ℤ[X], u = -C 2 * X ^ 2 + C 19 * X - C 39 +
           p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)))) ∨
      (5 ≤ r ∧ ∃ p : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc 1 r.natAbs, (X - C (j : ℤ))) * p) := by
  constructor
  · intro hu
    obtain ⟨d, hd_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r - 4)
    have hr_eq : r = ((d + 4 : ℕ) : ℤ) := by omega
    have hnat : r.natAbs = d + 4 := by omega
    rw [hnat] at hu
    rw [hr_eq] at hu
    suffices h_ind :
        (d = 0 ∧
          ((∃ p : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc (1 : ℕ) 4, (X - C (j : ℤ))) * p) ∨
           (∃ p : ℤ[X], u = -C 2 * X ^ 2 + C 19 * X - C 39 +
             p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)))) ∨
        (1 ≤ d ∧ ∃ p : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc 1 (d + 4), (X - C (j : ℤ))) * p) by
      rcases h_ind with ⟨rfl, h4⟩ | ⟨hd1, hp⟩
      · exact Or.inl ⟨by omega, h4⟩
      · exact Or.inr ⟨by omega, by rwa [hnat]⟩
    clear hr hd_eq hr_eq hnat r
    induction d generalizing u with
    | zero =>
      left
      refine ⟨rfl, ?_⟩
      change u ∈ nilpotentIndexSet 4 4 at hu
      rw [mem_nilpotentIndexSet_four_iff] at hu
      rcases hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, p, hp⟩ | ⟨_, p, hp⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · left
        refine ⟨p, ?_⟩
        rw [prod_Icc_four_sub, hp]
        ring
      · right
        refine ⟨p, ?_⟩
        rw [hp]
        simp only [map_ofNat]
        ring
    | succ n ih =>
      right
      refine ⟨by omega, ?_⟩
      set M : ℕ := n + 5
      have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
      obtain ⟨k, hk⟩ := exists_consecutiveStepAt_of_nilpotent hM_pos hu.1
      have hk_le : k ≤ nilpotentStepBound (M : ℤ) :=
        consecutiveStepCount_le_stepBound hM_pos (by omega) hu hk
      have hk_zero : k = 0 := by
        by_contra hk_ne
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
        obtain ⟨a, b, v, ha_abs, ha_gt, ha_odd, hb_pos, hab, hv_scale, hv_mem⟩ :=
          scale_of_pos_consecutiveStepAt hM_pos hk1 hu hk
        rcases eq_or_ne n 0 with rfl | hn0
        · have hM5 : M = 5 := rfl
          rw [hM5] at hk_le hab hv_mem hu hk ha_abs
          have hk3 : k ≤ 3 := by
            rwa [nilpotentStepBound_eq_three_of_le_eighteen (by norm_num) (by norm_num)] at hk_le
          have hk_ne3 : k ≠ 3 := by
            rintro rfl
            have hab8 : a * b = 8 := by simpa using hab
            have hb_le2 : b ≤ 2 := by
              have : 4 * b ≤ a * b := mul_le_mul_of_nonneg_right (by omega : 4 ≤ a) hb_pos.le
              omega
            rcases show b = 1 ∨ b = 2 by omega with rfl | rfl
            · exact ha_odd (by decide) ⟨4, by omega⟩
            · exact ha_odd (by decide) ⟨2, by omega⟩
          rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
          · have hab6 : a * b = 6 := by simpa using hab
            have hb3 : b ≤ 3 := by
              have : 2 * b ≤ a * b := mul_le_mul_of_nonneg_right (by omega : 2 ≤ a) hb_pos.le
              omega
            rcases show b = 1 ∨ b = 2 ∨ b = 3 by omega with rfl | rfl | rfl
            · have := hv_mem.2 ▸ nilpotencyIndex_le_three_of_mem_one hv_mem.1
              omega
            · have ha3 : a = 3 := by omega
              have hv24 : v ∈ nilpotentIndexSet 2 4 := hv_mem
              rw [mem_nilpotentIndexSet_two_iff] at hv24
              rcases hv24 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, hq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · have hv2 : v.eval 2 = 3 := by
                  rw [hq]
                  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
                  ring
                have hv3 : v.eval 3 = 4 := by
                  rw [hq]
                  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
                  ring
                have hu6 : u.eval 6 = 9 := by
                  have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv_scale
                  simp only [ha3, eval_mul, eval_C, eval_comp, eval_X, hv2] at h
                  simpa [show (3 : ℤ) * 2 = 6 by norm_num] using h.symm
                have hu9 : u.eval 9 = 12 := by
                  have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv_scale
                  simp only [ha3, eval_mul, eval_C, eval_comp, eval_X, hv3] at h
                  simpa [show (3 : ℤ) * 3 = 9 by norm_num] using h.symm
                have hu5 : u.eval 5 = 6 := by simpa using hk.1 0 (by omega)
                have hdvd4 : (4 : ℤ) ∣ u.eval 9 - u.eval 5 := by
                  simpa using u.sub_dvd_eval_sub 9 5
                omega
            · have := hv_mem.2 ▸ nilpotencyIndex_le_three_of_mem_three hv_mem.1
              omega
          · have hab7 : a * b = 7 := by simpa using hab
            have hb_le2 : b ≤ 2 := by
              have : 3 * b ≤ a * b := mul_le_mul_of_nonneg_right (by omega : 3 ≤ a) hb_pos.le
              omega
            have hb1 : b = 1 := by
              rcases show b = 1 ∨ b = 2 by omega with h1 | rfl
              · exact h1
              · exfalso; omega
            subst hb1
            have ha7 : a = 7 := by omega
            have hv13 : v ∈ nilpotentIndexSet 1 3 := hv_mem
            rw [mem_nilpotentIndexSet_one_iff] at hv13
            rcases hv13 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, hq⟩
            · omega
            · omega
            · have hv2 : v.eval 2 = 3 := by
                rw [hq]
                simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
                ring
              have hu14 : u.eval 14 = 21 := by
                have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv_scale
                simp only [ha7, eval_mul, eval_C, eval_comp, eval_X, hv2] at h
                simpa [show (7 : ℤ) * 2 = 14 by norm_num] using h.symm
              have hu6 : u.eval 6 = 7 := by simpa using hk.1 1 (by omega)
              have hdvd8 : (8 : ℤ) ∣ u.eval 14 - u.eval 6 := by
                simpa using u.sub_dvd_eval_sub 14 6
              omega
        · have hM6 : 6 ≤ M := by omega
          have h2k : 2 * (k : ℤ) ≤ (M : ℤ) :=
            le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 hk_le)
              (two_mul_nilpotentStepBound_le (by exact_mod_cast hM6))
          by_cases hb3 : 3 ≤ b
          · have hbnat : 3 ≤ b.natAbs := by omega
            have hle_b : M - k ≤ b.natAbs := nilpotencyIndex_le_natAbs_of_three_le hbnat hv_mem
            have hmk_le : (M : ℤ) - k ≤ b := by omega
            have hkb_prod : ((k : ℤ) + 1) * ((M : ℤ) - k) ≤ (M : ℤ) + k := by
              have h1 : ((k : ℤ) + 1) * ((M : ℤ) - k) ≤ ((k : ℤ) + 1) * b :=
                mul_le_mul_of_nonneg_left hmk_le (by omega)
              have h2 : ((k : ℤ) + 1) * b ≤ a * b :=
                mul_le_mul_of_nonneg_right ha_gt hb_pos.le
              linarith
            rcases show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega with rfl | rfl | hk3
            · omega
            · omega
            · have h4m : 4 * ((M : ℤ) - k) ≤ ((k : ℤ) + 1) * ((M : ℤ) - k) :=
                mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
          · rcases show b = 1 ∨ b = 2 by omega with rfl | rfl
            · have hle3 : M - k ≤ 3 :=
                hv_mem.2 ▸ nilpotencyIndex_le_three_of_mem_one hv_mem.1
              have hM_eq6 : M = 6 ∧ k = 3 := by omega
              rcases hM_eq6 with ⟨hM6', rfl⟩
              rw [hM6'] at hab hv_mem hk
              have ha9 : a = 9 := by omega
              have hv13 : v ∈ nilpotentIndexSet 1 3 := by simpa [hM6'] using hv_mem
              rw [mem_nilpotentIndexSet_one_iff] at hv13
              rcases hv13 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, hq⟩
              · omega
              · omega
              · have hv2 : v.eval 2 = 3 := by
                  rw [hq]
                  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
                  ring
                have hu18 : u.eval 18 = 27 := by
                  have h := congrArg (fun f : ℤ[X] ↦ f.eval 2) hv_scale
                  simp only [ha9, eval_mul, eval_C, eval_comp, eval_X, hv2] at h
                  simpa [show (9 : ℤ) * 2 = 18 by norm_num] using h.symm
                have hu6 : u.eval 6 = 7 := by simpa using hk.1 0 (by omega)
                have hdvd12 : (12 : ℤ) ∣ u.eval 18 - u.eval 6 := by
                  simpa using u.sub_dvd_eval_sub 18 6
                omega
            · have hle4 : M - k ≤ 4 :=
                hv_mem.2 ▸ nilpotencyIndex_le_four_of_mem_two hv_mem.1
              have hM7 : M ≤ 7 := by
                by_cases hM18 : M ≤ 18
                · have hk3 : k ≤ 3 := by
                    rwa [nilpotentStepBound_eq_three_of_le_eighteen
                      (by omega) (by exact_mod_cast hM18)] at hk_le
                  omega
                · omega
              have hk3 : k ≤ 3 := by
                rwa [nilpotentStepBound_eq_three_of_le_eighteen
                  (by omega) (by exact_mod_cast le_trans hM7 (by decide))] at hk_le
              rcases show (M = 6 ∧ k = 2) ∨ (M = 6 ∧ k = 3) ∨ (M = 7 ∧ k = 3) by omega with
                  ⟨hM6', rfl⟩ | ⟨hM6', rfl⟩ | ⟨hM7', rfl⟩
              · rw [hM6'] at hab
                exact ha_odd (by decide) ⟨2, by omega⟩
              · rw [hM6'] at hab
                omega
              · rw [hM7'] at hab hv_mem hk
                have ha5 : a = 5 := by omega
                have hv24 : v ∈ nilpotentIndexSet 2 4 := by simpa [hM7'] using hv_mem
                rw [mem_nilpotentIndexSet_two_iff] at hv24
                rcases hv24 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, hq⟩
                · omega
                · omega
                · omega
                · omega
                · omega
                · have hv3 : v.eval 3 = 4 := by
                    rw [hq]
                    simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
                    ring
                  have hu15 : u.eval 15 = 20 := by
                    have h := congrArg (fun f : ℤ[X] ↦ f.eval 3) hv_scale
                    simp only [ha5, eval_mul, eval_C, eval_comp, eval_X, hv3] at h
                    simpa [show (5 : ℤ) * 3 = 15 by norm_num] using h.symm
                  have hu7 : u.eval 7 = 8 := by simpa using hk.1 0 (by omega)
                  have hdvd8 : (8 : ℤ) ∣ u.eval 15 - u.eval 7 := by
                    simpa using u.sub_dvd_eval_sub 15 7
                  omega
      rw [hk_zero] at hk
      obtain ⟨hd0_ne, hd0_M, hd0_u0⟩ := abs_iterDiff_dvd_eval_zero hM_pos hu hk
      have hd0_ne1 : iterDiff u (M : ℤ) 0 ≠ 1 := by
        intro h1
        apply hk.2
        simp only [Nat.cast_zero, add_zero]
        rw [iterDiff_zero] at h1
        omega
      have ha_eq1 : |iterDiff u (M : ℤ) 0| = 1 := by
        by_contra ha_ne1
        set a := |iterDiff u (M : ℤ) 0|
        have ha_ge2 : 2 ≤ a := two_le_abs_of_abs_ne_one hd0_ne ha_ne1
        have ha_M : a ∣ (M : ℤ) := abs_dvd_of_dvd (by simpa using hd0_M)
        have ha_u0 : a ∣ u.eval 0 := abs_dvd_of_dvd hd0_u0
        obtain ⟨b, hab⟩ := ha_M
        have hb_pos : 0 < b := by
          by_contra hle
          have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
        obtain ⟨v, hv⟩ := exists_scaleDiv_of_dvd_eval_zero u ha_u0
        have hv_mem : v ∈ nilpotentIndexSet b M := by
          simpa using scaleDiv_mem_nilpotentIndexSet (a := a) (b := b) (by omega) hv
            (by omega : 0 < M) hu (by simpa using hab)
        have hle_b2 : M ≤ b.natAbs + 2 :=
          hv_mem.2 ▸ (nilpotencyIndex_le_natAbs_add_two hv_mem.1).1
        have hb_ge : (M : ℤ) - 2 ≤ b := by omega
        have h2b : 2 * b ≤ a * b := mul_le_mul_of_nonneg_right ha_ge2 hb_pos.le
        omega
      have hd0_neg1 : iterDiff u (M : ℤ) 0 = -1 := by
        rcases le_or_gt 0 (iterDiff u (M : ℤ) 0) with h | h
        · rw [abs_of_nonneg h] at ha_eq1; omega
        · rw [abs_of_neg h] at ha_eq1; omega
      have huM : u.eval (M : ℤ) = ((n + 4 : ℕ) : ℤ) := by
        rw [iterDiff_zero] at hd0_neg1
        omega
      obtain ⟨h_eval_nil, h_idx⟩ :=
        isNilpotentAt_eval_of_one_lt hu.1 (by rw [hu.2]; omega)
      rw [huM, hu.2] at h_idx
      rw [huM] at h_eval_nil
      have hu_prev : u ∈ nilpotentIndexSet ((n + 4 : ℕ) : ℤ) (n + 4) :=
        ⟨h_eval_nil, by omega⟩
      have h_prev_form :
          ∃ q : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc 1 (n + 4), (X - C (j : ℤ))) * q := by
        rcases ih hu_prev with ⟨rfl, h4 | ⟨q, hq⟩⟩ | ⟨_, hq⟩
        · exact h4
        · exfalso
          have he5 := congrArg (fun f : ℤ[X] ↦ f.eval 5) hq
          have hu5 : u.eval 5 = 4 := by simpa [M] using huM
          rw [hu5] at he5
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X] at he5
          omega
        · exact hq
      obtain ⟨q, hq⟩ := h_prev_form
      have hq_root : q.eval ((n + 5 : ℕ) : ℤ) = 0 := by
        have he := congrArg (fun f : ℤ[X] ↦ f.eval ((n + 5 : ℕ) : ℤ)) hq
        have huM' : u.eval ((n + 5 : ℕ) : ℤ) = ((n + 4 : ℕ) : ℤ) := huM
        rw [huM'] at he
        simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one] at he
        have hmul :
            (∏ j ∈ Finset.Icc 1 (n + 4), (X - C (j : ℤ))).eval ((n + 5 : ℕ) : ℤ) *
              q.eval ((n + 5 : ℕ) : ℤ) = 0 := by
          omega
        have hn5 : ((n + 5 : ℕ) : ℤ) = ((n + 4 + 1 : ℕ) : ℤ) := by omega
        rw [hn5] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (eval_prod_Icc_at_succ_ne_zero (n + 4))
      obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hq_root
      refine ⟨p, ?_⟩
      have hM_succ : M = (n + 4) + 1 := by omega
      rw [hM_succ, prod_Icc_one_succ, hq, hp]
      ring
  · rintro (⟨rfl, ⟨p, hp⟩ | ⟨p, hp⟩⟩ | ⟨hr5, p, hp⟩)
    · rw [hp]
      simpa using step_down_mem_nilpotentIndexSet (by decide : 0 < 4) p
    · rw [hp]
      change _ ∈ nilpotentIndexSet 4 4
      rw [mem_nilpotentIndexSet_four_iff]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, p, ?_⟩))))))
      simp only [map_ofNat]
      ring
    · rw [hp]
      have hr_pos : 0 < r.natAbs := by omega
      have hr_cast : ((r.natAbs : ℕ) : ℤ) = r := by omega
      simpa [hr_cast] using step_down_mem_nilpotentIndexSet hr_pos p

/-- Forward classification of `nilpotentIndexSet r r.natAbs` (`N_{r, r}`) for `r > 3`. -/
theorem eq_form_of_mem_nilpotentIndexSet_self {r : ℤ} (hr : 3 < r) {u : ℤ[X]}
    (hu : u ∈ nilpotentIndexSet r r.natAbs) :
    (r = 4 ∧
      ((∃ p : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc (1 : ℕ) 4, (X - C (j : ℤ))) * p) ∨
       (∃ p : ℤ[X], u = -C 2 * X ^ 2 + C 19 * X - C 39 +
         p * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)))) ∨
    (5 ≤ r ∧ ∃ p : ℤ[X], u = (X - 1) + (∏ j ∈ Finset.Icc 1 r.natAbs, (X - C (j : ℤ))) * p) :=
  (mem_nilpotentIndexSet_self_of_gt_three_iff hr).mp hu

private lemma comp_neg_X_prod_sub (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ) : ℤ[X])).comp (-X) =
      C ((-1 : ℤ) ^ n) * ∏ j ∈ Finset.Icc 1 n, (X + C (j : ℤ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_one_succ, prod_Icc_one_succ, mul_comp, ih]
    simp only [sub_comp, X_comp, C_comp, pow_succ, C_mul, C_neg, C_1]
    ring

private lemma comp_neg_X_prod_add (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (X + C (j : ℤ) : ℤ[X])).comp (-X) =
      C ((-1 : ℤ) ^ n) * ∏ j ∈ Finset.Icc 1 n, (X - C (j : ℤ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_one_succ, prod_Icc_one_succ, mul_comp, ih]
    simp only [add_comp, X_comp, C_comp, pow_succ, C_mul, C_neg, C_1]
    ring

/-- Classification of `nilpotentIndexSet r r.natAbs` (`N_{r, |r|}`) for every integer `r < -3`:
1. At `r = -4`, `u` is either `(X + 1) + (∏ j ∈ Icc 1 4, (X + C j)) * p` or
   `2 * X^2 + 19 * X + 39 + p * (X + 3) * (X + 4) * (X + 5) * (X + 6)`.
2. For `r ≤ -5`, `u` must have the form `(X + 1) + (∏ j ∈ Icc 1 r.natAbs, (X + C j)) * p`. -/
theorem mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff {r : ℤ} (hr : r < -3) {u : ℤ[X]} :
    u ∈ nilpotentIndexSet r r.natAbs ↔
      (r = -4 ∧
        ((∃ p : ℤ[X], u = (X + 1) + (∏ j ∈ Finset.Icc (1 : ℕ) 4, (X + C (j : ℤ))) * p) ∨
         (∃ p : ℤ[X], u = C 2 * X ^ 2 + C 19 * X + C 39 +
           p * (X + C 3) * (X + C 4) * (X + C 5) * (X + C 6)))) ∨
      (r ≤ -5 ∧ ∃ p : ℤ[X], u = (X + 1) + (∏ j ∈ Finset.Icc 1 r.natAbs, (X + C (j : ℤ))) * p) := by
  have hconj : u ∈ nilpotentIndexSet r r.natAbs ↔
      negConj u ∈ nilpotentIndexSet (-r) (-r).natAbs := by
    simpa only [Int.natAbs_neg] using negConj_mem_nilpotentIndexSet_iff u r r.natAbs
  rw [hconj, mem_nilpotentIndexSet_self_of_gt_three_iff (by omega)]
  constructor
  · rintro (⟨h4, ⟨q, hq⟩ | ⟨q, hq⟩⟩ | ⟨h5, q, hq⟩)
    · left
      refine ⟨by omega, Or.inl ⟨-(q.comp (-X)), ?_⟩⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def, prod_Icc_four_sub] at hu
      rw [hu, prod_Icc_four_add]
      simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp]
      ring
    · left
      refine ⟨by omega, Or.inr ⟨-(q.comp (-X)), ?_⟩⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]
      simp only [add_comp, sub_comp, mul_comp, neg_comp, pow_comp, C_comp, X_comp]
      ring
    · right
      refine ⟨by omega, -C ((-1 : ℤ) ^ r.natAbs) * q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def, Int.natAbs_neg] at hu
      rw [hu, add_comp, sub_comp, mul_comp, X_comp, one_comp, comp_neg_X_prod_sub]
      ring
  · rintro (⟨rfl, ⟨p, hp⟩ | ⟨p, hp⟩⟩ | ⟨h5, p, hp⟩)
    · left
      refine ⟨by omega, Or.inl ⟨-(p.comp (-X)), ?_⟩⟩
      rw [hp, negConj_def, prod_Icc_four_add, prod_Icc_four_sub]
      simp only [add_comp, mul_comp, C_comp, X_comp, one_comp]
      ring
    · left
      refine ⟨by omega, Or.inr ⟨-(p.comp (-X)), ?_⟩⟩
      rw [hp, negConj_def]
      simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
      ring
    · right
      refine ⟨by omega, -C ((-1 : ℤ) ^ r.natAbs) * p.comp (-X), ?_⟩
      rw [hp, negConj_def, Int.natAbs_neg]
      simp only [add_comp, mul_comp, X_comp, one_comp, comp_neg_X_prod_add]
      ring

/-- Counterexample showing that for negative `r < -3`, the nodal product in the index-`|r|`
classification terminates at `(X + C |r|) = (X - C r)` rather than `(X + C r)`: at `r = -5` and
`p = 1`, replacing `(X + C 5)` by `(X + C (-5))` fails to lie in `nilpotentIndexSet (-5) 5`. -/
theorem counterexample_cor44_endpoint_sign :
    ((X + 1) + (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C (-5)) : ℤ[X]) ∉
      nilpotentIndexSet (-5) 5 := by
  let u : ℤ[X] := (X + 1) + (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C (-5))
  intro hu
  have heval : u.eval (-5) = -244 := by norm_num [u]
  change u ∈ nilpotentIndexSet (-5) (-5 : ℤ).natAbs at hu
  rw [mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff (r := -5) (by decide)] at hu
  rcases hu with ⟨h4, _⟩ | ⟨_, p, hp⟩
  · omega
  · have h5 := congrArg (fun f : ℤ[X] ↦ f.eval (-5)) hp
    rw [heval] at h5
    have hprod0 : (∏ j ∈ Finset.Icc 1 (-5 : ℤ).natAbs, (X + C (j : ℤ))).eval (-5 : ℤ) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (i := 5) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) (by norm_num)
    simp only [eval_add, eval_mul, eval_X, eval_one, hprod0, zero_mul, add_zero] at h5
    omega

/-- Forward-direction counterexample showing that at `r = -5`, the polynomial
`u = (X + 1) + (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)` lies in
`nilpotentIndexSet (-5) 5`, yet cannot be written in the literal `(X + C (-5))` form. -/
theorem counterexample_cor44_forward_endpoint_sign :
    ∃ u : ℤ[X], u ∈ nilpotentIndexSet (-5) 5 ∧
      ¬ ∃ p : ℤ[X],
        u = (X + 1) + (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C (-5)) * p := by
  let u : ℤ[X] := (X + 1) + (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5)
  refine ⟨u, ?_, ?_⟩
  · change u ∈ nilpotentIndexSet (-5) (-5 : ℤ).natAbs
    rw [mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff (r := -5) (by decide)]
    refine Or.inr ⟨by decide, 1, ?_⟩
    rw [show (-5 : ℤ).natAbs = 5 from rfl, prod_Icc_one_succ 4, prod_Icc_four_add,
      show ((4 + 1 : ℕ) : ℤ) = 5 from rfl, mul_one]
  · rintro ⟨p, hp⟩
    have h5 := congrArg (fun f : ℤ[X] ↦ f.eval 5) hp
    have heval : u.eval 5 = 30246 := by norm_num [u]
    rw [heval] at h5
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_one] at h5
    norm_num at h5

/-- Unified classification of `nilpotentIndexSet r r.natAbs` for every integer `r` with
`5 ≤ r.natAbs`: `u` lies in `nilpotentIndexSet r r.natAbs` if and only if
`u = (X - C r.sign) + (∏ j ∈ Icc 1 r.natAbs, (X - C (j * r.sign))) * p` for some `p : ℤ[X]`. -/
theorem mem_nilpotentIndexSet_natAbs_of_five_le_iff {r : ℤ} (hr : 5 ≤ r.natAbs) {u : ℤ[X]} :
    u ∈ nilpotentIndexSet r r.natAbs ↔
      ∃ p : ℤ[X],
        u = (X - C r.sign) + (∏ j ∈ Finset.Icc 1 r.natAbs, (X - C ((j : ℤ) * r.sign))) * p := by
  rcases lt_or_gt_of_ne (show r ≠ 0 by omega) with hneg | hpos
  · have hr5 : r ≤ -5 := by omega
    have hsign : r.sign = -1 := int_sign_of_neg hneg
    rw [mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff (by omega), hsign]
    have hprod_eq :
        (∏ j ∈ Finset.Icc 1 r.natAbs, (X - C ((j : ℤ) * (-1)) : ℤ[X])) =
          ∏ j ∈ Finset.Icc 1 r.natAbs, (X + C (j : ℤ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hprod_eq]
    constructor
    · rintro (⟨h4, _⟩ | ⟨_, p, hp⟩)
      · omega
      · exact ⟨p, by rw [hp]; simp [sub_eq_add_neg]⟩
    · rintro ⟨p, hp⟩
      exact Or.inr ⟨hr5, p, by rw [hp]; simp [sub_eq_add_neg]⟩
  · have hr5 : 5 ≤ r := by omega
    have hsign : r.sign = 1 := int_sign_of_pos hpos
    rw [mem_nilpotentIndexSet_self_of_gt_three_iff (by omega), hsign]
    simp only [mul_one, C_1]
    constructor
    · rintro (⟨h4, _⟩ | ⟨_, hp⟩)
      · omega
      · exact hp
    · intro hp
      exact Or.inr ⟨hr5, hp⟩

/-- Counterexample showing that in `mem_nilpotentIndexSet_natAbs_of_five_le_iff` at `r = -5`
(`ε = (-5).sign = -1`), the final factor of the nodal product is `X - C (|r| * ε) = X + C 5` rather
than `X - C (ε * r) = X - C 5`. -/
theorem counterexample_thm16_neg_five :
    let r : ℤ := -5
    let ε : ℤ := r.sign
    5 ≤ r.natAbs ∧
    ((X - C ε) + (X - C ε) * (X - C (2 * ε)) * (X - C (3 * ε)) * (X - C (4 * ε)) *
      (X - C (ε * r)) : ℤ[X]) ∉ nilpotentIndexSet r r.natAbs := by
  refine ⟨by decide, ?_⟩
  have hsign : (-5 : ℤ).sign = -1 := rfl
  have heq :
      ((X - C (-5 : ℤ).sign) +
        (X - C (-5 : ℤ).sign) * (X - C (2 * (-5 : ℤ).sign)) *
        (X - C (3 * (-5 : ℤ).sign)) * (X - C (4 * (-5 : ℤ).sign)) *
        (X - C ((-5 : ℤ).sign * (-5 : ℤ))) : ℤ[X]) =
      (X + 1) + (X + 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C (-5)) := by
    have h1 : (2 : ℤ) * (-1) = -(2 : ℤ) := by norm_num
    have h2 : (3 : ℤ) * (-1) = -(3 : ℤ) := by norm_num
    have h3 : (4 : ℤ) * (-1) = -(4 : ℤ) := by norm_num
    have h4 : (-1 : ℤ) * (-5 : ℤ) = -(-5 : ℤ) := by norm_num
    rw [hsign, h1, h2, h3, h4]
    simp only [C_neg, C_1, sub_neg_eq_add]
  rw [heq]
  exact counterexample_cor44_endpoint_sign

/-- Forward-direction counterexample at `r = -5` (`ε = (-5).sign = -1`): there exists
`u ∈ nilpotentIndexSet r r.natAbs` that cannot be expressed with the literal final factor
`(X - C (ε * r))` instead of `(X - C (|r| * ε))`. -/
theorem counterexample_thm16_forward_neg_five :
    let r : ℤ := -5
    let ε : ℤ := r.sign
    5 ≤ r.natAbs ∧
    ∃ u : ℤ[X], u ∈ nilpotentIndexSet r r.natAbs ∧
      ¬ ∃ p : ℤ[X],
        u = (X - C ε) + (X - C ε) * (X - C (2 * ε)) * (X - C (3 * ε)) * (X - C (4 * ε)) *
          (X - C (ε * r)) * p := by
  refine ⟨by decide, ?_⟩
  obtain ⟨u, hu, hnot⟩ := counterexample_cor44_forward_endpoint_sign
  refine ⟨u, hu, ?_⟩
  have hsign : (-5 : ℤ).sign = -1 := rfl
  have h1 : (2 : ℤ) * (-1) = -(2 : ℤ) := by norm_num
  have h2 : (3 : ℤ) * (-1) = -(3 : ℤ) := by norm_num
  have h3 : (4 : ℤ) * (-1) = -(4 : ℤ) := by norm_num
  have h4 : (-1 : ℤ) * (-5 : ℤ) = -(-5 : ℤ) := by norm_num
  rintro ⟨p, hp⟩
  rw [hsign, h1, h2, h3, h4] at hp
  simp only [C_neg, C_1, sub_neg_eq_add] at hp
  rw [← C_neg] at hp
  exact hnot ⟨p, hp⟩

end Theorem43AndCorollary44

section ClosingSharpnessAndExamples

/-- Sharpness of `consecutiveStepCount_le_stepBound`: for every `k ≥ 3` and
`r = (k! : ℤ) - k - 1`, `nilpotentStepBound r = k`, and the degree-`k` polynomial
`u = (X + 1) - ∏ i ∈ Finset.range k, (X - C (r + i))` satisfies `ConsecutiveStepAt u r k` and lies
in `nilpotentIndexDegSet r (k + 1) k`. -/
theorem stepBound_attained_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    let r : ℤ := (k.factorial : ℤ) - k - 1
    let u : ℤ[X] := (X + 1) - ∏ i ∈ Finset.range k, (X - C (r + (i : ℤ)))
    2 ≤ r ∧
    nilpotentStepBound r = k ∧
    ConsecutiveStepAt u r k ∧
    u ∈ nilpotentIndexDegSet r (k + 1) k := by
  intro r u
  have hk_fac6 : (6 : ℤ) ≤ (k.factorial : ℤ) := by
    have := Nat.factorial_le hk
    exact_mod_cast le_trans (by decide : 6 ≤ Nat.factorial 3) this
  have hr2 : 2 ≤ r := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction d with
    | zero =>
      dsimp only [r]
      decide
    | succ m ih =>
      have hm_fac : (6 : ℤ) ≤ ((m + 3).factorial : ℤ) := by
        have := Nat.factorial_le (by omega : 3 ≤ m + 3)
        exact_mod_cast le_trans (by decide : 6 ≤ Nat.factorial 3) this
      dsimp only [r] at ih ⊢
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.factorial_succ]
      push_cast
      have hmul : 2 * ((m + 3).factorial : ℤ) ≤ ((m + 3 : ℤ) + 1) * ((m + 3).factorial : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have hstep_eq : nilpotentStepBound r = k := by
    apply le_antisymm
    · have hs := nilpotentStepBound_spec (by omega : 0 ≤ r)
      by_contra hgt
      have hge : k + 1 ≤ nilpotentStepBound r := by omega
      have hmono :
          (((k + 1).factorial : ℤ) - (k + 1 : ℕ) - 1) ≤
            (((nilpotentStepBound r).factorial : ℤ) - (nilpotentStepBound r) - 1) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        rw [hd]
        clear hge hd
        induction d with
        | zero => simp
        | succ t ih =>
          have ht_pos : (1 : ℤ) ≤ ((k + 1 + t).factorial : ℤ) := by
            exact_mod_cast Nat.factorial_pos (k + 1 + t)
          rw [show k + 1 + (t + 1) = (k + 1 + t) + 1 by omega, Nat.factorial_succ (k + 1 + t)]
          push_cast at ih ⊢
          have hmul :
              2 * ((k + 1 + t).factorial : ℤ) ≤
                ((k : ℤ) + 1 + (t : ℤ) + 1) * ((k + 1 + t).factorial : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      have hgt_r : r < ((k + 1).factorial : ℤ) - (k + 1 : ℕ) - 1 := by
        dsimp only [r]
        rw [Nat.factorial_succ]
        push_cast
        have hmul : 2 * (k.factorial : ℤ) ≤ ((k : ℤ) + 1) * (k.factorial : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      omega
    · exact le_nilpotentStepBound (by omega) le_rfl
  have hprod_eval_lt : ∀ i : ℕ, i < k →
      (∏ j ∈ Finset.range k, (X - C (r + (j : ℤ)))).eval (r + (i : ℤ)) = 0 := by
    intro i hi
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)
  have hprod_eval_k :
      (∏ j ∈ Finset.range k, (X - C (r + (j : ℤ)))).eval (r + (k : ℤ)) = (k.factorial : ℤ) := by
    rw [eval_prod]
    have hshift : ∀ m : ℕ,
        ∏ j ∈ Finset.range m, ((X - C (r + (j : ℤ))).eval (r + (m : ℤ))) =
          (m.factorial : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ']
        have hhead :
            (∏ i ∈ Finset.range j,
                (X - C (r + ((i + 1 : ℕ) : ℤ))).eval (r + ((j + 1 : ℕ) : ℤ))) =
              (∏ i ∈ Finset.range j, (X - C (r + (i : ℤ))).eval (r + (j : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [eval_sub, eval_X, eval_C]
          push_cast
          ring
        rw [hhead, ih]
        simp only [eval_sub, eval_X, eval_C, Nat.cast_zero, add_zero, add_sub_cancel_left]
        rw [Nat.factorial_succ]
        push_cast
        ring
    exact hshift k
  have hurk0 : u.eval (r + (k : ℤ)) = 0 := by
    simp only [u, eval_sub, eval_add, eval_X, eval_one, hprod_eval_k]
    dsimp only [r]
    ring
  have hcs : ConsecutiveStepAt u r k := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [u, eval_sub, eval_add, eval_X, eval_one, hprod_eval_lt i hi, sub_zero]
    · rw [hurk0]
      omega
  refine ⟨hr2, hstep_eq, hcs, ?_, ?_⟩
  · rw [mem_nilpotentIndexSet_iff_pos (Nat.succ_pos k)]
    refine ⟨?_, fun j hj0 hjk ↦ ?_⟩
    · rw [Function.iterate_succ_apply', iterate_eval_eq_add_of_le hcs le_rfl, hurk0]
    · rw [iterate_eval_eq_add_of_le hcs (by omega)]
      omega
  · set P : ℤ[X] := ∏ i ∈ Finset.range k, (X - C (r + (i : ℤ)))
    have hP_deg : P.natDegree = k := by
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hX1_deg : (X + 1 : ℤ[X]).natDegree < (-P).natDegree := by
      have h1 : (X + 1 : ℤ[X]).natDegree ≤ 1 :=
        le_trans (natDegree_add_le (X : ℤ[X]) 1) (by simp)
      rw [natDegree_neg, hP_deg]
      omega
    change ((X + 1) - P).natDegree = k
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt hX1_deg, natDegree_neg, hP_deg]

/-- Concrete non-divisibility example `-X^3 + 12*X^2 - 43*X + 46 ∈ N_{5, 4}` with `4 ∤ 5`. -/
theorem example_N_5_4_not_dvd :
    ¬ ((4 : ℤ) ∣ 5) ∧
    (-X ^ 3 + C 12 * X ^ 2 - C 43 * X + C 46 : ℤ[X]) ∈ nilpotentIndexSet 5 4 := by
  let u : ℤ[X] := -X ^ 3 + C 12 * X ^ 2 - C 43 * X + C 46
  have h1 : u.eval 5 = 6 := by norm_num [u]
  have h2 : u.eval 6 = 4 := by norm_num [u]
  have h3 : u.eval 4 = 2 := by norm_num [u]
  have h4 : u.eval 2 = 0 := by norm_num [u]
  refine ⟨by omega, ⟨⟨4, by decide, ?_⟩, index_four_of_eval h1 h2 h3 h4
    (by decide) (by decide) (by decide)⟩⟩
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
    show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
    show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    Function.iterate_one, h1, h2, h3, h4]

end ClosingSharpnessAndExamples

end Papers.arxiv_2401_01435
