module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_09553.Defs

import Papers.arxiv_2409_09553.RadialBounds

/-!
# Real-Interval Zero-Count Bounds for Constrained Polynomials

This module formalizes Theorems 3.1 and 3.2 from Sections 3 and 5 of Tamás Erdélyi, *The number
of real zeros of polynomials with constrained coefficients* (`arXiv:2409.09553`), completely under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_09553.theorem_3_2`:
  real-interval zero-count bound `O((1 + log M) / a)` on `[-1 + a, 1 - a]` for `a ∈ (0, 1)`.
* `Papers.arxiv_2409_09553.theorem_3_1`:
  main real-interval zero-count bound `O((n * (1 + log M)) ^ (1 / 2))` on `[-1, 1]`.

## Source correspondence

* `main.tex`:
  - Section 3 lines 87–99 and Section 5 lines 341–359: `theorem_3_2`, `theorem_3_1`.
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-! ### Section 5 Proofs of Theorems 3.2 and 3.1 -/

private lemma geom_sum_four_fifths_le_five (k : ℕ) :
    ∑ j ∈ Finset.range k, (4 / 5 : ℝ) ^ j ≤ 5 := by
  have hid : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (4 / 5 : ℝ) ^ j + 5 * (4 / 5 : ℝ) ^ m = 5 := by
    intro m
    induction m with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hpow : (4 / 5 : ℝ) ^ (d + 1) = (4 / 5 : ℝ) ^ d * (4 / 5) := pow_succ _ _
      linarith
  have h1 := hid k
  have h2 : 0 ≤ 5 * (4 / 5 : ℝ) ^ k := by positivity
  linarith

private lemma exists_pow_five_fourths_mul_ge {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 / 4 ≤ (5 / 4 : ℝ) ^ k * a := by
  have hstep : ∀ m : ℕ, 1 + (m : ℝ) / 4 ≤ (5 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ d ih =>
      push_cast
      rw [pow_succ]
      have hnonneg : 0 ≤ (d : ℝ) / 16 := by positivity
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / a)
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  have hpow : 1 + ((m + 1 : ℕ) : ℝ) / 4 ≤ (5 / 4 : ℝ) ^ (m + 1) := hstep (m + 1)
  have hm_mul : 3 < (m : ℝ) * a := (div_lt_iff₀ ha).mp hm
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hpow
  nlinarith

/-- Theorem 3.2: there exists an absolute constant `c > 0` such that for every `a ∈ (0, 1)` and
every polynomial `P` of the form (1.1), `P` has at most `(c / a) * (1 + log M)` zeros in the
interval `[-1 + a, 1 - a]`. -/
theorem theorem_3_2 :
    ∃ c > 0, ∀ {a : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {n : ℕ} {M : ℝ} {P : ℂ[X]}, IsConstrainedPoly n M P →
      (realZeroCountIn P (Set.Icc (-1 + a) (1 - a)) : ℝ) ≤ (c / a) * (1 + Real.log M) := by
  obtain ⟨c₅, hc₅, hlem45⟩ := lemma_4_5
  set c₇ : ℝ := 2 * (5 * c₅ + 1 / Real.log 2)
  have hc₇_pos : 0 < c₇ := by positivity
  have hsmall : ∀ {a : ℝ}, a ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      ∀ {n : ℕ} {M : ℝ} {P : ℂ[X]}, IsConstrainedPoly n M P →
      (realZeroCountIn P (Set.Icc (-1 + a) (1 - a)) : ℝ) ≤ (c₇ / a) * (1 + Real.log M) := by
    intro a ha n M P hP
    rcases ha with ⟨ha_pos, ha_le14⟩
    have hM : 1 ≤ M := hP.one_le_bound
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
    have hL_pos : 0 < 1 + Real.log M := by linarith
    have hind : ∀ {Q : ℂ[X]}, IsConstrainedPoly n M Q →
        ∀ k : ℕ, 1 ≤ k → (5 / 4 : ℝ) ^ (k - 1) * a ≤ 4 / 5 →
        (realZeroCountIn Q (Set.Icc (1 - (5 / 4 : ℝ) ^ k * a) (1 - a)) : ℝ) ≤
          (∑ j ∈ Finset.range k, (4 / 5 : ℝ) ^ j) * ((c₅ / a) * (1 + Real.log M)) := by
      intro Q hQ k
      induction k with
      | zero => intro hk; omega
      | succ d ih =>
        intro _ hd_bound
        simp only [Nat.add_sub_cancel] at hd_bound
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp only [zero_add, pow_one, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton]
          rw [show 1 - (5 / 4 : ℝ) * a = 1 - 5 * a / 4 by ring]
          exact hlem45 hQ ⟨ha_pos, by linarith⟩
        · have hd_prev : (5 / 4 : ℝ) ^ (d - 1) * a ≤ 4 / 5 := by
            have hle : (5 / 4 : ℝ) ^ (d - 1) ≤ (5 / 4 : ℝ) ^ d :=
              pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
            nlinarith
          have ih_d := ih hd_pos hd_prev
          set a_d : ℝ := (5 / 4 : ℝ) ^ d * a
          have ha_d_mem : a_d ∈ Set.Ioc 0 (4 / 5) := ⟨by positivity, hd_bound⟩
          have h45_d := hlem45 hQ ha_d_mem
          have ha_d_inv : c₅ / a_d = (4 / 5 : ℝ) ^ d * (c₅ / a) := by
            dsimp [a_d]
            have hpow_inv : ((5 / 4 : ℝ) ^ d)⁻¹ = (4 / 5 : ℝ) ^ d := by
              rw [← inv_pow]
              norm_num
            rw [div_eq_mul_inv, mul_inv, hpow_inv, div_eq_mul_inv]
            ring
          rw [ha_d_inv] at h45_d
          have h54_eq : 1 - 5 * a_d / 4 = 1 - (5 / 4 : ℝ) ^ (d + 1) * a := by
            dsimp [a_d]
            rw [pow_succ]
            ring
          rw [h54_eq] at h45_d
          have hunion : Set.Icc (1 - (5 / 4 : ℝ) ^ (d + 1) * a) (1 - a) ⊆
              Set.Icc (1 - (5 / 4 : ℝ) ^ (d + 1) * a) (1 - (5 / 4 : ℝ) ^ d * a) ∪
                Set.Icc (1 - (5 / 4 : ℝ) ^ d * a) (1 - a) := by
            intro x hx
            by_cases hle : x ≤ 1 - (5 / 4 : ℝ) ^ d * a
            · exact Or.inl ⟨hx.1, hle⟩
            · exact Or.inr ⟨by linarith, hx.2⟩
          have hmono := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_mono Q hunion)
          have hsubadd := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_union_le Q
            (Set.Icc (1 - (5 / 4 : ℝ) ^ (d + 1) * a) (1 - (5 / 4 : ℝ) ^ d * a))
            (Set.Icc (1 - (5 / 4 : ℝ) ^ d * a) (1 - a)))
          rw [Nat.cast_add] at hsubadd
          rw [Finset.sum_range_succ, add_mul]
          linarith
    have hpos_bound : ∀ {Q : ℂ[X]}, IsConstrainedPoly n M Q →
        (realZeroCountIn Q (Set.Icc 0 (1 - a)) : ℝ) ≤
          ((5 * c₅ + 1 / Real.log 2) / a) * (1 + Real.log M) := by
      intro Q hQ
      obtain ⟨k₀, hk₀_ge1, hk₀_ge34⟩ := exists_pow_five_fourths_mul_ge ha_pos
      have hex : ∃ k : ℕ, 1 ≤ k ∧ 3 / 4 ≤ (5 / 4 : ℝ) ^ k * a := ⟨k₀, hk₀_ge1, hk₀_ge34⟩
      classical
      let k := Nat.find hex
      have hk_spec : 1 ≤ k ∧ 3 / 4 ≤ (5 / 4 : ℝ) ^ k * a := Nat.find_spec hex
      have hk_prev : (5 / 4 : ℝ) ^ (k - 1) * a ≤ 4 / 5 := by
        rcases Nat.eq_or_lt_of_le hk_spec.1 with hk1 | hk_gt1
        · rw [← hk1]
          simp only [Nat.sub_self, pow_zero, one_mul]
          linarith
        · have hlt : k - 1 < k := Nat.sub_lt (by omega) zero_lt_one
          have hnot := Nat.find_min hex hlt
          have hk1_ge1 : 1 ≤ k - 1 := by omega
          have hlt34 : (5 / 4 : ℝ) ^ (k - 1) * a < 3 / 4 := by
            by_contra hge34
            exact hnot ⟨hk1_ge1, not_lt.mp hge34⟩
          linarith
      have h_ik := hind hQ k hk_spec.1 hk_prev
      have hgeom := geom_sum_four_fifths_le_five k
      have hupper_sub : Set.Icc (1 / 4 : ℝ) (1 - a) ⊆
          Set.Icc (1 - (5 / 4 : ℝ) ^ k * a) (1 - a) := fun x hx ↦
        ⟨by linarith [hx.1, hk_spec.2], hx.2⟩
      have hupper : (realZeroCountIn Q (Set.Icc (1 / 4) (1 - a)) : ℝ) ≤
          (5 * c₅ / a) * (1 + Real.log M) := by
        have hmono := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_mono Q hupper_sub)
        have hmul := mul_le_mul_of_nonneg_right hgeom
          (show 0 ≤ (c₅ / a) * (1 + Real.log M) by positivity)
        have h5eq : 5 * ((c₅ / a) * (1 + Real.log M)) = (5 * c₅ / a) * (1 + Real.log M) := by
          ring
        linarith
      have hlower_sub : ((↑) : ℝ → ℂ) '' Set.Icc 0 (1 / 4) ⊆ Metric.closedBall 0 (1 / 4) := by
        rintro _ ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hx.1]
        exact hx.2
      have hlower : (realZeroCountIn Q (Set.Icc 0 (1 / 4)) : ℝ) ≤
          ((1 / Real.log 2) / a) * (1 + Real.log M) := by
        rw [realZeroCountIn_def]
        have hmono := Nat.cast_le (α := ℝ).mpr (zeroCountIn_mono Q hlower_sub)
        have h46 := lemma_4_6 hQ
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hlog2M : Real.log (2 * M) ≤ 1 + Real.log M := by
          rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hM).ne']
          linarith
        have ha_inv_ge1 : 1 ≤ a⁻¹ := by
          rw [one_le_inv₀ ha_pos]
          linarith
        have hscale : Real.log (2 * M) / Real.log 2 ≤
            ((1 / Real.log 2) / a) * (1 + Real.log M) := by
          calc
            Real.log (2 * M) / Real.log 2
              ≤ (1 + Real.log M) / Real.log 2 :=
                div_le_div_of_nonneg_right hlog2M (Real.log_pos (by norm_num)).le
            _ = (1 / Real.log 2) * (1 + Real.log M) := by ring
            _ ≤ (1 / Real.log 2) * (a⁻¹ * (1 + Real.log M)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                nlinarith
            _ = ((1 / Real.log 2) / a) * (1 + Real.log M) := by
                rw [div_eq_mul_inv]
                ring
        exact (hmono.trans h46).trans hscale
      have hunion0 : Set.Icc (0 : ℝ) (1 - a) ⊆ Set.Icc 0 (1 / 4) ∪ Set.Icc (1 / 4) (1 - a) := by
        intro x hx
        by_cases hle : x ≤ 1 / 4
        · exact Or.inl ⟨hx.1, hle⟩
        · exact Or.inr ⟨by linarith, hx.2⟩
      have hmono0 := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_mono Q hunion0)
      have hsubadd0 := Nat.cast_le (α := ℝ).mpr
        (realZeroCountIn_union_le Q (Set.Icc 0 (1 / 4)) (Set.Icc (1 / 4) (1 - a)))
      rw [Nat.cast_add] at hsubadd0
      have hsum_eq : (5 * c₅ / a) * (1 + Real.log M) + ((1 / Real.log 2) / a) * (1 + Real.log M) =
          ((5 * c₅ + 1 / Real.log 2) / a) * (1 + Real.log M) := by ring
      linarith
    have hright := hpos_bound hP
    have hleft : (realZeroCountIn P (Set.Icc (-1 + a) 0) : ℝ) ≤
        ((5 * c₅ + 1 / Real.log 2) / a) * (1 + Real.log M) := by
      have hrefl := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_Icc_le_comp_neg hP.ne_zero 0 (1 - a))
      rw [show -(1 - a) = -1 + a by ring, neg_zero] at hrefl
      exact hrefl.trans (hpos_bound hP.comp_neg)
    have hunion_full : Set.Icc (-1 + a) (1 - a) ⊆ Set.Icc (-1 + a) 0 ∪ Set.Icc 0 (1 - a) := by
      intro x hx
      by_cases hle : x ≤ 0
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨by linarith, hx.2⟩
    have hmono_full := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_mono P hunion_full)
    have hsubadd_full := Nat.cast_le (α := ℝ).mpr
      (realZeroCountIn_union_le P (Set.Icc (-1 + a) 0) (Set.Icc 0 (1 - a)))
    rw [Nat.cast_add] at hsubadd_full
    have hdouble : 2 * (((5 * c₅ + 1 / Real.log 2) / a) * (1 + Real.log M)) =
        (c₇ / a) * (1 + Real.log M) := by
      dsimp [c₇]
      ring
    linarith
  refine ⟨4 * c₇, by positivity, fun {a} ha {n} {M} {P} hP ↦ ?_⟩
  rcases ha with ⟨ha_pos, ha_lt1⟩
  by_cases ha_le14 : a ≤ 1 / 4
  · exact (hsmall ⟨ha_pos, ha_le14⟩ hP).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) ha_pos.le)
        (by linarith [Real.log_nonneg hP.one_le_bound]))
  · push Not at ha_le14
    have hsub_quarter : Set.Icc (-1 + a) (1 - a) ⊆ Set.Icc (-1 + 1 / 4) (1 - 1 / 4) := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmono := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_mono P hsub_quarter)
    have hq := hsmall ⟨by norm_num, le_rfl⟩ hP
    have hdiv_le : c₇ / (1 / 4 : ℝ) ≤ (4 * c₇) / a := by
      rw [div_le_div_iff₀ (by norm_num) ha_pos]
      nlinarith
    exact (hmono.trans hq).trans
      (mul_le_mul_of_nonneg_right hdiv_le (by linarith [Real.log_nonneg hP.one_le_bound]))

/-- Theorem 3.1: there exists an absolute constant `c > 0` such that every polynomial `P` of the
form (1.1) has at most `c * (n * (1 + log M)) ^ (1 / 2)` zeros in `[-1, 1]`. -/
theorem theorem_3_1 :
    ∃ c > 0, ∀ {n : ℕ} {M : ℝ} {P : ℂ[X]}, IsConstrainedPoly n M P →
      (realZeroCountIn P (Set.Icc (-1) 1) : ℝ) ≤
        c * ((n : ℝ) * (1 + Real.log M)) ^ (1 / 2 : ℝ) := by
  obtain ⟨c₄, hc₄, hlem44⟩ := lemma_4_4
  obtain ⟨c₇, hc₇, hthm32⟩ := theorem_3_2
  refine ⟨max 2 (2 * c₄ + c₇), by positivity, fun {n} {M} {P} hP ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP.natDegree_le
    have hzc0 : realZeroCountIn P (Set.Icc (-1) 1) = 0 :=
      Nat.eq_zero_of_le_zero ((realZeroCountIn_le_natDegree hP.ne_zero _).trans_eq hdeg0)
    rw [hzc0]
    simp
  · have hM : 1 ≤ M := hP.one_le_bound
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
    have hL_ge1 : 1 ≤ 1 + Real.log M := by linarith
    have hL_pos : 0 < 1 + Real.log M := by linarith
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    set Y : ℝ := ((n : ℝ) * (1 + Real.log M)) ^ (1 / 2 : ℝ)
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (mul_pos hn_real_pos hL_pos) _
    have hY_ge1 : 1 ≤ Y := Real.one_le_rpow (by nlinarith) (by norm_num)
    have hY_sq : Y ^ 2 = (n : ℝ) * (1 + Real.log M) := by
      rw [← Real.rpow_two]
      dsimp [Y]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    by_cases hlog_large : (n : ℝ) / 4 < Real.log M
    · have hzc_le_n : (realZeroCountIn P (Set.Icc (-1) 1) : ℝ) ≤ (n : ℝ) :=
        (Nat.cast_le.mpr (realZeroCountIn_le_natDegree hP.ne_zero _)).trans
          (Nat.cast_le.mpr hP.natDegree_le)
      have hn_le_2Y : (n : ℝ) ≤ 2 * Y := by
        have hsq : (n : ℝ) ^ 2 ≤ (2 * Y) ^ 2 := by nlinarith
        nlinarith
      exact hzc_le_n.trans (hn_le_2Y.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hY_pos.le))
    · push Not at hlog_large
      by_cases hn_lt2 : n < 2
      · have hn1 : n = 1 := by omega
        have hzc_le_2 : (realZeroCountIn P (Set.Icc (-1) 1) : ℝ) ≤ 2 := by
          have h1 := (Nat.cast_le (α := ℝ).mpr
            (realZeroCountIn_le_natDegree hP.ne_zero (Set.Icc (-1) 1))).trans
            (Nat.cast_le.mpr hP.natDegree_le)
          rw [hn1] at h1
          norm_num at h1 ⊢
          linarith
        nlinarith [le_max_left (2 : ℝ) (2 * c₄ + c₇)]
      · push Not at hn_lt2
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lt2
        have h1L_lt_n : 1 + Real.log M < (n : ℝ) := by linarith
        set a : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log M) ^ (1 / 2 : ℝ)
        have ha_pos : 0 < a :=
          mul_pos (Real.rpow_pos_of_pos hn_real_pos _) (Real.rpow_pos_of_pos hL_pos _)
        have ha_lt1 : a < 1 := by
          have hL_rpow : (1 + Real.log M) ^ (1 / 2 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow hL_pos.le h1L_lt_n (by norm_num)
          calc
            a = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log M) ^ (1 / 2 : ℝ) := rfl
            _ < (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
              mul_lt_mul_of_pos_left hL_rpow (Real.rpow_pos_of_pos hn_real_pos _)
            _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hn_real_pos _ _).symm
            _ = 1 := by norm_num
        have hright := hlem44 hP h1L_lt_n.le
        have hleft : (realZeroCountIn P (Set.Icc (-1) (-1 + a)) : ℝ) ≤ c₄ * Y := by
          have hrefl := Nat.cast_le (α := ℝ).mpr
            (realZeroCountIn_Icc_le_comp_neg hP.ne_zero (1 - a) 1)
          rw [show -(1 - a) = -1 + a by ring] at hrefl
          exact hrefl.trans (hlem44 hP.comp_neg h1L_lt_n.le)
        have hmid : (realZeroCountIn P (Set.Icc (-1 + a) (1 - a)) : ℝ) ≤ c₇ * Y := by
          have h32 := hthm32 ⟨ha_pos, ha_lt1⟩ hP
          have hdiv_eq : ((1 + Real.log M) / a) = Y := by
            have ha_inv : a⁻¹ = (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log M) ^ (-(1 / 2 : ℝ)) := by
              dsimp [a]
              rw [mul_inv, ← Real.rpow_neg hn_real_pos.le, neg_neg, ← Real.rpow_neg hL_pos.le]
            have hL_split : (1 + Real.log M) * (1 + Real.log M) ^ (-(1 / 2 : ℝ)) =
                (1 + Real.log M) ^ (1 / 2 : ℝ) := by
              calc
                (1 + Real.log M) * (1 + Real.log M) ^ (-(1 / 2 : ℝ))
                  = (1 + Real.log M) ^ (1 : ℝ) * (1 + Real.log M) ^ (-(1 / 2 : ℝ)) := by
                    rw [Real.rpow_one]
                _ = (1 + Real.log M) ^ (1 + -(1 / 2 : ℝ)) :=
                    (Real.rpow_add hL_pos _ _).symm
                _ = (1 + Real.log M) ^ (1 / 2 : ℝ) := by norm_num
            calc
              (1 + Real.log M) / a = (1 + Real.log M) * a⁻¹ := div_eq_mul_inv _ _
              _ = (n : ℝ) ^ (1 / 2 : ℝ) *
                    ((1 + Real.log M) * (1 + Real.log M) ^ (-(1 / 2 : ℝ))) := by
                  rw [ha_inv]
                  ring
              _ = (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log M) ^ (1 / 2 : ℝ) := by rw [hL_split]
              _ = Y := by
                  dsimp [Y]
                  rw [Real.mul_rpow hn_real_pos.le hL_pos.le]
          calc
            (realZeroCountIn P (Set.Icc (-1 + a) (1 - a)) : ℝ)
              ≤ (c₇ / a) * (1 + Real.log M) := h32
            _ = c₇ * ((1 + Real.log M) / a) := by ring
            _ = c₇ * Y := by rw [hdiv_eq]
        have hunion : Set.Icc (-1 : ℝ) 1 ⊆
            Set.Icc (-1) (-1 + a) ∪ Set.Icc (-1 + a) (1 - a) ∪ Set.Icc (1 - a) 1 := by
          intro x hx
          by_cases h1 : x ≤ -1 + a
          · exact Or.inl (Or.inl ⟨hx.1, h1⟩)
          · by_cases h2 : x ≤ 1 - a
            · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
            · exact Or.inr ⟨by linarith, hx.2⟩
        have hmono := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_mono P hunion)
        have hsub1 := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_union_le P
          (Set.Icc (-1) (-1 + a) ∪ Set.Icc (-1 + a) (1 - a)) (Set.Icc (1 - a) 1))
        have hsub2 := Nat.cast_le (α := ℝ).mpr (realZeroCountIn_union_le P
          (Set.Icc (-1) (-1 + a)) (Set.Icc (-1 + a) (1 - a)))
        rw [Nat.cast_add] at hsub1 hsub2
        calc
          (realZeroCountIn P (Set.Icc (-1) 1) : ℝ)
            ≤ (2 * c₄ + c₇) * Y := by linarith
          _ ≤ max 2 (2 * c₄ + c₇) * Y :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hY_pos.le

end Papers.arxiv_2409_09553
