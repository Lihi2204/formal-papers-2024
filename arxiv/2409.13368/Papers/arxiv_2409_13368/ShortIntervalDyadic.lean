module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.ShortIntervalPerronSq
public import Papers.arxiv_2409_13368.ShortIntervalZeroMoments

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dyadic Short-Interval Mean-Square Bound for Centered von Mangoldt Sums

This module formalizes the dyadic short-interval `L²` bound on `[Y / 2, Y]` used in
Thi Thu Nguyen, *Goldbach representations with several primes* (`arXiv:2409.13368v1`, §2.3 & §4):

* `exists_integral_shortIntervalCenteredSum_dyadic_le`: bounds
  `∫_a^b (shortIntervalCenteredSum x h t)² dt` for `[a, b] ⊆ [Y / 2, Y]` by
  `O(h Y^{2 B₀} (log Y)²)` via the truncated explicit formula with `T = (Y / 4) log Y` and
  splitting the zeta-zero sum at height `Y / h`.

* **Source correspondence** (`arXiv:2409.13368v1`): §2.3 and §4 dyadic short-interval `L²` bound
  supporting Lemma `\label{EX}`.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

private lemma dyadic_inv_im_sq_tail_le {C_u h Y T' : ℝ}
    (hC_u : 0 < C_u) (hh1 : 1 ≤ h) (hY_lo : 4 * h + 64 ≤ Y) (hlogY_ge : 3 ≤ Real.log Y)
    (hT'_le_Ylog2 : T' ≤ Y * (Real.log Y) ^ 2)
    (hunit : ∀ (T' : ℝ) (k : ℤ),
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ Int.floor ρ.im = k),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_u * Real.log (|(k : ℝ)| + 4)) :
    ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / |ρ.im| ^ 2 ≤
      128 * C_u * (h / Y) * Real.log Y := by
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set S_hi : Finset ℂ := S.filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h)
  let m : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ)
  have hY_pos : 0 < Y := by linarith
  let R_lo : ℕ := max 1 ⌊Y / h⌋₊
  let R_hi : ℕ := ⌊Y * (Real.log Y) ^ 2⌋₊ + 1
  have hR_lo_ge2 : 2 ≤ R_lo := by
    have hYh4 : (2 : ℝ) ≤ Y / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact le_trans (Nat.le_floor hYh4) (le_max_right 1 ⌊Y / h⌋₊)
  have hS_hi_sub : S_hi ⊆ RiemannZeta.zetaZerosInBox 0 (Y * (Real.log Y) ^ 2) := fun ρ hρ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans hT'_le_Ylog2⟩
  have hsum_all := sum_zetaZerosInBox_le_sum_floor_im hS_hi_sub
    (f := fun ρ ↦ m ρ / |ρ.im| ^ 2) (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hS_hi_zero0 : ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0} : Finset ℤ)),
      m ρ / |ρ.im| ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun ρ hρ ↦ ?_; exfalso
    obtain ⟨hρhi, hfl⟩ := Finset.mem_filter.mp hρ
    have hnot := (Finset.mem_filter.mp hρhi).2; push Not at hnot
    have hlo := Int.floor_le ρ.im; have hhi := Int.lt_floor_add_one ρ.im
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfl
    have hYh1 : 1 ≤ Y / h := (one_le_div (by linarith)).mpr (by linarith)
    rcases hfl with h0 | h0
    · rw [h0] at hlo hhi; push_cast at hlo hhi
      exact absurd (abs_le.mpr ⟨by linarith [hYh1, hlo, hhi], by linarith [hYh1, hlo, hhi]⟩)
        (not_le.mpr hnot)
    · rw [h0] at hlo hhi; push_cast at hlo hhi
      exact absurd (abs_le.mpr ⟨by linarith [hYh1, hlo, hhi], by linarith [hYh1, hlo, hhi]⟩)
        (not_le.mpr hnot)
  have hS_hi_lo : ∀ r ∈ Finset.Icc 1 R_hi, r < R_lo →
      (∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)), m ρ / |ρ.im| ^ 2) +
        (∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)), m ρ / |ρ.im| ^ 2) = 0 := by
    intro r _ hlt
    have hlt1 : ¬ (max 1 ⌊Y / h⌋₊ ≤ r) := not_le.mpr hlt
    rw [max_le_iff, not_and_or] at hlt1
    have hlt' : r < ⌊Y / h⌋₊ := by rcases hlt1 with h1 | h2 <;> omega
    have hzero_k : ∀ k ∈ ({-(r : ℤ), (r : ℤ)} : Finset ℤ),
        ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ / |ρ.im| ^ 2 = 0 := by
      intro k hk; refine Finset.sum_eq_zero fun ρ hρ ↦ ?_; exfalso
      obtain ⟨hρhi, hk_eq⟩ := Finset.mem_filter.mp hρ
      have hnot := (Finset.mem_filter.mp hρhi).2; push Not at hnot
      have hlo := Int.floor_le ρ.im; rw [hk_eq] at hlo
      have hhi := Int.lt_floor_add_one ρ.im; rw [hk_eq] at hhi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      have hr_lt : (r : ℝ) + 1 ≤ Y / h := by
        have hle_fl : ((r + 1 : ℕ) : ℝ) ≤ (⌊Y / h⌋₊ : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt'
        push_cast at hle_fl
        exact hle_fl.trans (Nat.floor_le (div_nonneg (by linarith) (by linarith)))
      rcases hk with rfl | rfl
      · push_cast at hlo hhi
        exact absurd (abs_le.mpr ⟨by linarith [hr_lt, hlo, hhi], by linarith [hr_lt, hlo, hhi]⟩)
          (not_le.mpr hnot)
      · push_cast at hlo hhi
        exact absurd (abs_le.mpr ⟨by linarith [hr_lt, hlo, hhi], by linarith [hr_lt, hlo, hhi]⟩)
          (not_le.mpr hnot)
    rw [hzero_k (-(r : ℤ)) (by simp), hzero_k (r : ℤ) (by simp), add_zero]
  have hk_bd : ∀ r ∈ Finset.Icc R_lo R_hi, ∀ k ∈ ({-(r : ℤ), (r : ℤ)} : Finset ℤ),
      ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ / |ρ.im| ^ 2 ≤
        (32 * C_u * Real.log Y) * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) := by
    intro r hr k hk
    have hr2 : 2 ≤ r := hR_lo_ge2.trans (Finset.mem_Icc.mp hr).1
    have hr1 : 1 ≤ r := by omega
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hk_abs : |(k : ℝ)| = (r : ℝ) := by
      rcases hk with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
    have him_ge : ∀ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k),
        ((r : ℝ) / 2) ^ 2 ≤ |ρ.im| ^ 2 := fun ρ hρ ↦ by
      have hk_eq := (Finset.mem_filter.mp hρ).2
      have hlo := Int.floor_le ρ.im; rw [hk_eq] at hlo
      have hhi := Int.lt_floor_add_one ρ.im; rw [hk_eq] at hhi
      have him : (r : ℝ) / 2 ≤ |ρ.im| := by
        rcases hk with rfl | rfl
        · push_cast at hlo hhi; rw [abs_of_neg (by linarith)]; linarith
        · push_cast at hlo hhi; rw [abs_of_nonneg (by linarith)]; linarith
      exact sq_le_sq.mpr
        (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (abs_nonneg ρ.im)]; exact him)
    have hmult : ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ ≤ 4 * C_u * Real.log Y := by
      have hsub : S_hi.filter (fun ρ ↦ Int.floor ρ.im = k) ⊆
          (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ Int.floor ρ.im = k) := fun ρ hρ ↦ by
          rw [Finset.mem_filter] at hρ ⊢
          exact ⟨(Finset.mem_filter.mp hρ.1).1, hρ.2⟩
      have hr_le : (r : ℝ) + 4 ≤ Y ^ (4 : ℕ) := by
        have : (r : ℝ) ≤ (R_hi : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        dsimp only [R_hi] at this; push_cast at this
        have hfl : (⌊Y * (Real.log Y) ^ 2⌋₊ : ℝ) ≤ Y * (Real.log Y) ^ 2 :=
          Nat.floor_le (mul_nonneg (by linarith) (sq_nonneg _))
        have hlog_Y : Real.log Y ≤ Y := by
          have hexp : Real.log Y ≤ Real.log (Real.exp Y) :=
            Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp Y])
          linarith [Real.log_exp Y]
        have hlog_sq : (Real.log Y) ^ 2 ≤ Y ^ 2 := sq_le_sq.mpr
            (by rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
              abs_of_nonneg (by linarith)]; exact hlog_Y)
        have hY3 : Y * (Real.log Y) ^ 2 ≤ Y ^ 3 := by
          calc Y * (Real.log Y) ^ 2 ≤ Y * Y ^ 2 := mul_le_mul_of_nonneg_left hlog_sq (by linarith)
            _ = Y ^ 3 := by ring
        have hY4 : Y ^ 3 + 5 ≤ Y ^ (4 : ℕ) := by
          have h5_le : (5 : ℝ) ≤ Y ^ 3 := by
            calc (5 : ℝ) ≤ 4 ^ 3 := by norm_num
              _ ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          have h2_le : (2 : ℝ) ≤ Y := by linarith
          calc Y ^ 3 + 5 ≤ Y ^ 3 + Y ^ 3 := by linarith
            _ = 2 * Y ^ 3 := by ring
            _ ≤ Y * Y ^ 3 := mul_le_mul_of_nonneg_right h2_le (pow_nonneg (by linarith) 3)
            _ = Y ^ (4 : ℕ) := by ring
        linarith
      have hlog_r : Real.log ((r : ℝ) + 4) ≤ 4 * Real.log Y :=
        (Real.log_le_log (by positivity) hr_le).trans_eq
          (by rw [Real.log_pow]; norm_num)
      have hmul : C_u * Real.log ((r : ℝ) + 4) ≤ 4 * C_u * Real.log Y :=
        (mul_le_mul_of_nonneg_left hlog_r hC_u.le).trans_eq (by ring)
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
        (by simpa only [hk_abs] using hunit T' k)).trans hmul
    have hinv_diff : 1 / (r : ℝ) ^ 2 ≤ 2 * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
      have heq : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) := by
        field_simp [hr_pos.ne', hr1_pos.ne']; ring
      rw [heq]
      have h1 : (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
      calc 1 / (r : ℝ) ^ 2 = 2 / (2 * (r : ℝ) ^ 2) := by ring
        _ ≤ 2 / ((r : ℝ) * ((r : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hr_pos hr1_pos) h1
        _ = 2 * (1 / ((r : ℝ) * ((r : ℝ) + 1))) := by ring
    calc ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ / |ρ.im| ^ 2
        ≤ ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ / ((r : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum fun ρ hρ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by positivity) (him_ge ρ hρ)
      _ = (4 / (r : ℝ) ^ 2) * ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (4 * (2 * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)))) *
            ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = k), m ρ := mul_le_mul_of_nonneg_right
            (by calc 4 / (r : ℝ) ^ 2 = 4 * (1 / (r : ℝ) ^ 2) := by ring
              _ ≤ 4 * (2 * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hinv_diff (by norm_num))
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ ≤ (4 * (2 * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)))) * (4 * C_u * Real.log Y) :=
          mul_le_mul_of_nonneg_left hmult
            (mul_nonneg (by norm_num) (le_trans (by positivity) hinv_diff))
      _ = _ := by ring
  have htele : ∑ r ∈ Finset.Icc R_lo R_hi, (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) ≤ 2 * (h / Y) := by
    have hR_le : R_lo ≤ R_hi := by
      dsimp only [R_lo, R_hi]
      have hle_fl : ⌊Y / h⌋₊ ≤ ⌊Y * (Real.log Y) ^ 2⌋₊ := by
        apply Nat.floor_mono
        have h1 : Y / h ≤ Y := div_le_self (by linarith) hh1
        have h9 : (1 : ℝ) ≤ (Real.log Y) ^ 2 := by nlinarith
        nlinarith
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hR_le
    have hsum_d : ∀ m' : ℕ, ∑ r ∈ Finset.Icc R_lo (R_lo + m'), (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) =
        1 / (R_lo : ℝ) - 1 / (((R_lo + m' : ℕ) : ℝ) + 1) := by
      intro m'; induction m' with
      | zero => simp
      | succ m' ihm =>
        have hs_eq : R_lo + (m' + 1) = (R_lo + m') + 1 := Nat.add_assoc R_lo m' 1
        rw [hs_eq, Finset.sum_Icc_succ_top
          (Nat.le_add_right R_lo m' |>.trans (Nat.le_succ _)), ihm]
        push_cast; ring
    rw [hd, hsum_d d]
    have hR_ge : Y / (2 * h) ≤ (R_lo : ℝ) := by
      have hfl : Y / h - 1 ≤ (⌊Y / h⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Y / h)]
      have h2 : (⌊Y / h⌋₊ : ℝ) ≤ (R_lo : ℝ) := by exact_mod_cast le_max_right 1 ⌊Y / h⌋₊
      have h3 : Y / (2 * h) ≤ Y / h - 1 := by
        have h1 : 1 ≤ Y / (2 * h) := (one_le_div (by positivity)).mpr (by linarith)
        have hdiff : Y / h - Y / (2 * h) = Y / (2 * h) := by
          field_simp [show h ≠ 0 by linarith]; ring
        linarith
      linarith
    have h1 : 1 / (R_lo : ℝ) ≤ 2 * (h / Y) := by
      rw [div_le_iff₀ (by positivity), mul_comm (2 * (h / Y))]
      calc (R_lo : ℝ) * (2 * (h / Y)) ≥ (Y / (2 * h)) * (2 * (h / Y)) :=
            mul_le_mul_of_nonneg_right hR_ge (by positivity)
        _ = 1 := by field_simp [show Y ≠ 0 by linarith, show h ≠ 0 by linarith]
    linarith [show 0 ≤ 1 / (((R_lo + d : ℕ) : ℝ) + 1) by positivity]
  calc ∑ ρ ∈ S_hi, m ρ / |ρ.im| ^ 2
      ≤ ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ)),
            m ρ / |ρ.im| ^ 2 +
          ∑ r ∈ Finset.Icc 2 R_hi,
            ((∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)), m ρ / |ρ.im| ^ 2) +
              ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)), m ρ / |ρ.im| ^ 2) :=
        hsum_all
    _ = ∑ r ∈ Finset.Icc 1 R_hi,
            ((∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)), m ρ / |ρ.im| ^ 2) +
              ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)), m ρ / |ρ.im| ^ 2) := by
        have hsplit1 :
            ({-1, 0, 1} : Finset ℤ) = insert (1 : ℤ) ({-1, 0} : Finset ℤ) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hdisj1 : Disjoint (S_hi.filter (fun ρ ↦ Int.floor ρ.im = (1 : ℤ)))
            (S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0} : Finset ℤ))) :=
          Finset.disjoint_filter.mpr fun ρ _ h1 h2 ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
        have hpart1 :
            S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ)) =
              S_hi.filter (fun ρ ↦ Int.floor ρ.im = (1 : ℤ)) ∪
                S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0} : Finset ℤ)) := by
          ext ρ; simp only [Finset.mem_filter, Finset.mem_union, hsplit1, Finset.mem_insert,
            Finset.mem_singleton]; tauto
        have hsum_1 :
            ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ)),
              m ρ / |ρ.im| ^ 2 =
            ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = (1 : ℤ)), m ρ / |ρ.im| ^ 2 := by
          rw [hpart1, Finset.sum_union hdisj1, hS_hi_zero0, add_zero]
        have hneg1_zero :
            ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = (-(1 : ℕ) : ℤ)), m ρ / |ρ.im| ^ 2 = 0 :=
              by
          refine Finset.sum_eq_zero fun ρ hρ ↦ ?_; exfalso
          have h1 := (Finset.mem_filter.mp hρ).2
          have hmem : ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0} : Finset ℤ)) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρ).1, by simp [h1]⟩
          have hpos_m : 0 < m ρ / |ρ.im| ^ 2 := by
            have hρS := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
            have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2; push Not at hnot
            have : 0 < Y / h := by positivity
            have him_pos : 0 < |ρ.im| := by linarith
            have hρ1 : ρ ≠ 1 := fun h1 ↦ by
              rw [h1, Complex.one_im, abs_zero] at him_pos; linarith
            have hord := RiemannZeta.zetaZeroOrder_pos_of_eq_zero
              (RiemannZeta.mem_zetaZerosInBox.mp hρS).1 hρ1
            have hm_pos : 0 < m ρ := Nat.cast_pos.mpr hord
            positivity
          have hle_sum := Finset.single_le_sum (s := S_hi.filter (fun ρ ↦
              Int.floor ρ.im ∈ ({-1, 0} : Finset ℤ))) (f := fun ρ ↦ m ρ / |ρ.im| ^ 2)
            (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hmem
          linarith
        have hIcc1 : Finset.Icc 1 R_hi = insert 1 (Finset.Icc 2 R_hi) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsum_1, hIcc1, Finset.sum_insert (by simp)]
        simp only [Nat.cast_one] at hneg1_zero ⊢
        rw [hneg1_zero, zero_add]
    _ = ∑ r ∈ Finset.Icc R_lo R_hi,
          ((∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)), m ρ / |ρ.im| ^ 2) +
            ∑ ρ ∈ S_hi.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)), m ρ / |ρ.im| ^ 2) := by
        have hsub : Finset.Icc R_lo R_hi ⊆ Finset.Icc 1 R_hi :=
          Finset.Icc_subset_Icc (le_max_left 1 _) le_rfl
        rw [← Finset.sum_subset hsub]
        intro r hr hnot
        rw [Finset.mem_Icc] at hr hnot
        exact hS_hi_lo r (Finset.mem_Icc.mpr hr) (by omega)
    _ ≤ ∑ r ∈ Finset.Icc R_lo R_hi,
          2 * ((32 * C_u * Real.log Y) * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1))) :=
        Finset.sum_le_sum fun r hr ↦ by
          linarith [hk_bd r hr (-(r : ℤ)) (by simp), hk_bd r hr (r : ℤ) (by simp)]
    _ = (64 * C_u * Real.log Y) * ∑ r ∈ Finset.Icc R_lo R_hi,
          (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (64 * C_u * Real.log Y) * (2 * (h / Y)) := mul_le_mul_of_nonneg_left htele (by positivity)
    _ = 128 * C_u * (h / Y) * Real.log Y := by ring

private lemma dyadic_G_hi_integral_le {C_u C_i h Y B₀ T' : ℝ}
    (hC_u : 0 < C_u) (hC_i : 0 < C_i) (hh1 : 1 ≤ h) (hY_lo : 4 * h + 64 ≤ Y)
    (hlogY_ge : 3 ≤ Real.log Y) (hT'_le_Ylog2 : T' ≤ Y * (Real.log Y) ^ 2)
    (hzero : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (Y ^ 2), ρ.re ≤ B₀)
    (hinv_tail : ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / |ρ.im| ^ 2 ≤ 128 * C_u * (h / Y) * Real.log Y)
    (hint_c : ∀ {Y a b T' : ℝ} {S : Finset ℂ}, 0 < Y → Y / 2 ≤ a → a ≤ b → b ≤ 2 * Y →
      S ⊆ RiemannZeta.zetaZerosInBox 0 T' → ∀ (w : ℂ → ℂ),
        ∫ t in a..b, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * w ρ * (t : ℂ) ^ ρ‖ ^ 2 ≤
        C_i * Y * ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖w ρ‖ ^ 2 *
          (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)) :
    ∫ u in (Y / 4)..(2 * Y),
      ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2 ≤
      768 * C_i * C_u * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set S_hi : Finset ℂ := S.filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h)
  let m : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ)
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  let G_hi : ℝ → ℂ := fun u ↦ ∑ ρ ∈ S_hi, mc ρ * (1 / ρ) * (u : ℂ) ^ ρ
  have hY_pos : 0 < Y := by linarith
  have hYlog2_le_Y2 : Y * (Real.log Y) ^ 2 ≤ Y ^ 2 := by
    have h1 : (Real.log Y) ^ 2 ≤ Y := by
      set u : ℝ := Y ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hY_pos (1 / 4 : ℝ)
      have hu4 : u ^ 4 = Y := by
        dsimp only [u]; rw [← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hY_pos.le]
        norm_num
      have h16_le_Y : (16 : ℝ) ≤ Y := by linarith
      have hu2 : 2 ≤ u := by
        refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hu_pos.le ?_
        rw [hu4]; norm_num; exact h16_le_Y
      have hexp : Real.log Y ≤ 4 * (u - 1) := by
        have h := Real.log_le_sub_one_of_pos hu_pos
        dsimp only [u] at h ⊢; rw [Real.log_rpow hY_pos] at h; linarith
      have hsq : (Real.log Y) ^ 2 ≤ 16 * (u - 1) ^ 2 := by
        have h1' : (Real.log Y) ^ 2 ≤ (4 * (u - 1)) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)]
          exact hexp)
        linarith
      have hpoly : 16 * (u - 1) ^ 2 ≤ u ^ 4 := by
        nlinarith [sq_nonneg ((u - 2) * (u ^ 2 + 4 * u - 4)),
          show 0 ≤ u ^ 2 + 4 * u - 4 by nlinarith, sq_nonneg (u - 2)]
      linarith
    nlinarith [show (0 : ℝ) ≤ Y by linarith]
  have hS_sub : S ⊆ RiemannZeta.zetaZerosInBox 0 (Y ^ 2) := fun ρ hρ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr
      ⟨h1, h2, h3, h4.trans (hT'_le_Ylog2.trans hYlog2_le_Y2)⟩
  have hS_hi_sub : S_hi ⊆ RiemannZeta.zetaZerosInBox 0 (Y ^ 2) :=
    (Finset.filter_subset _ S).trans hS_sub
  have hG_cont : ContinuousOn G_hi (Set.Ioi 0) :=
    continuousOn_finset_sum' S_hi _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := Y / 4) (b := Y / 2) (c := 2 * Y)
    ((hG_cont.norm.mono fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hr; simp only [Set.mem_Ioi]; linarith [hr.1]).pow
      2).intervalIntegrable
    ((hG_cont.norm.mono fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hr; simp only [Set.mem_Ioi]; linarith [hr.1]).pow
      2).intervalIntegrable
  have h1 := hint_c (Y := Y / 2) (a := Y / 4) (b := Y / 2) (T' := Y ^ 2)
    (by linarith) (by linarith) (by linarith) (by linarith) hS_hi_sub (fun ρ ↦ 1 / ρ)
  have h2 := hint_c (Y := Y) (a := Y / 2) (b := 2 * Y) (T' := Y ^ 2)
    hY_pos le_rfl (by linarith) le_rfl hS_hi_sub (fun ρ ↦ 1 / ρ)
  have hlogY_sq : (Real.log Y) ^ 2 ≤ Y ^ 2 := by
    have h1' : Real.log Y ≤ Y := by
      have hl := Real.log_le_log (by positivity)
        (by linarith [Real.add_one_le_exp Y] : Y ≤ Real.exp Y)
      rwa [Real.log_exp] at hl
    have hlnn := Real.log_nonneg (by linarith : 1 ≤ Y)
    nlinarith
  have h68 : (68 : ℝ) ≤ Y := by linarith
  have hY3 : Y * (Real.log Y) ^ 2 ≤ Y ^ 3 := by nlinarith
  have hY4_ge : (4 : ℝ) ≤ Y ^ 3 := by nlinarith
  have hpt_hi : ∀ ρ ∈ S_hi, m ρ * ‖(1 : ℂ) / ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
        Real.log (|ρ.im| + 4) ≤
      (4 * (2 * Y) ^ (2 * B₀) * Real.log Y) * (m ρ / |ρ.im| ^ 2) := fun ρ hρ ↦ by
    have hρS := (Finset.mem_filter.mp hρ).1
    have him_mid : |ρ.im| ≤ Y * (Real.log Y) ^ 2 :=
      (RiemannZeta.mem_zetaZerosInBox.mp hρS).2.2.2.trans hT'_le_Ylog2
    have hpow : (2 * Y) ^ (2 * ρ.re) ≤ (2 * Y) ^ (2 * B₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hzero ρ (hS_sub hρS)])
    have hlog_im : Real.log (|ρ.im| + 4) ≤ 4 * Real.log Y := by
      have h4_le : |ρ.im| + 4 ≤ Y ^ (4 : ℕ) := by
        calc |ρ.im| + 4 ≤ Y ^ 3 + Y ^ 3 := by linarith only [him_mid, hY3, hY4_ge]
          _ = 2 * Y ^ 3 := by ring
          _ ≤ Y * Y ^ 3 := mul_le_mul_of_nonneg_right (by linarith only [h68]) (by positivity)
          _ = Y ^ (4 : ℕ) := by ring
      exact (Real.log_le_log (by positivity) h4_le).trans_eq
        (by rw [Real.log_pow]; push_cast; ring)
    have hnorm_ge : |ρ.im| ^ 2 ≤ ‖ρ‖ ^ 2 := sq_le_sq.mpr
      (by rw [abs_abs, abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_im_le_norm ρ)
    have him_pos : 0 < |ρ.im| := by
      have hnot := (Finset.mem_filter.mp hρ).2; push Not at hnot
      have hYh_pos : 0 < Y / h := by positivity
      linarith only [hYh_pos, hnot]
    rw [norm_div, norm_one, one_div, inv_pow, ← div_eq_mul_inv]
    have hdiv_le : m ρ / ‖ρ‖ ^ 2 ≤ m ρ / |ρ.im| ^ 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hnorm_ge
    have hlog_nn : 0 ≤ Real.log (|ρ.im| + 4) :=
      Real.log_nonneg (by linarith only [abs_nonneg ρ.im])
    have h12 : m ρ / ‖ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) ≤
        (m ρ / |ρ.im| ^ 2) * (2 * Y) ^ (2 * B₀) :=
      mul_le_mul hdiv_le hpow (by positivity) (by positivity)
    calc m ρ / ‖ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)
        ≤ (m ρ / |ρ.im| ^ 2) * (2 * Y) ^ (2 * B₀) * (4 * Real.log Y) :=
          mul_le_mul h12 hlog_im hlog_nn (by positivity)
      _ = _ := by ring
  have hsum_hi : ∑ ρ ∈ S_hi, m ρ * ‖(1 : ℂ) / ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
        Real.log (|ρ.im| + 4) ≤
      512 * C_u * (h / Y) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
    calc ∑ ρ ∈ S_hi, m ρ * ‖(1 : ℂ) / ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)
        ≤ (4 * (2 * Y) ^ (2 * B₀) * Real.log Y) * (128 * C_u * (h / Y) * Real.log Y) :=
          (Finset.sum_le_sum hpt_hi).trans
            ((Finset.mul_sum ..).symm.le.trans
              (mul_le_mul_of_nonneg_left hinv_tail (by positivity)))
      _ = 512 * C_u * (h / Y) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by ring
  have h1_le : ∫ u in (Y / 4)..(Y / 2), ‖G_hi u‖ ^ 2 ≤
      C_i * (Y / 2) * (512 * C_u * (h / Y) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2) := by
    have hsum1 : ∑ ρ ∈ S_hi, m ρ * ‖(1 : ℂ) / ρ‖ ^ 2 * (2 * (Y / 2)) ^ (2 * ρ.re) *
          Real.log (|ρ.im| + 4) ≤
        ∑ ρ ∈ S_hi, m ρ * ‖(1 : ℂ) / ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4) :=
      Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
          (by linarith [(RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl
            (hS_hi_sub hρ)).1])) (by positivity))
        (Real.log_nonneg (by linarith only [abs_nonneg ρ.im]))
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum1.trans hsum_hi) (by positivity))
  have h2_le : ∫ u in (Y / 2)..(2 * Y), ‖G_hi u‖ ^ 2 ≤
      C_i * Y * (512 * C_u * (h / Y) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_left hsum_hi (by positivity))
  simp only [Pi.pow_apply] at hsplit
  change ∫ u in (Y / 4)..(2 * Y), ‖G_hi u‖ ^ 2 ≤ _
  rw [← hsplit]
  calc (∫ u in (Y / 4)..(Y / 2), ‖G_hi u‖ ^ 2) + ∫ u in (Y / 2)..(2 * Y), ‖G_hi u‖ ^ 2
      ≤ C_i * (Y / 2) * (512 * C_u * (h / Y) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2) +
          C_i * Y * (512 * C_u * (h / Y) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2) :=
        add_le_add h1_le h2_le
    _ = 768 * C_i * C_u * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
        field_simp [hY_pos.ne']; ring

private lemma unit_interval_avg_G_hi {G : ℝ → ℂ} {c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hG_cont : ContinuousOn G (Set.Ioi 0))
    (hpt : ∀ y ∈ Set.Icc ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4), c ≤ 4 * ‖G y‖ ^ 2) :
    c ≤ 8 * ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖G u‖ ^ 2 := by
  set a : ℝ := (m : ℝ) + 1 / 4; set b : ℝ := (m : ℝ) + 3 / 4
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub_m : Set.uIcc (m : ℝ) ((m : ℝ) + 1) ⊆ Set.Ioi 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hu; simp only [Set.mem_Ioi]; linarith [hu.1, hm_pos]
  have hsub_ab : Set.uIcc a b ⊆ Set.Ioi 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu; dsimp only [a] at hu; simp only [Set.mem_Ioi]
    linarith [hu.1, hm_pos]
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (intervalIntegrable_const (c := c))
    (((hG_cont.norm.mono hsub_ab).pow 2).const_mul 4).intervalIntegrable
    fun y hy ↦ hpt y hy
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    show b - a = 1 / 2 by dsimp only [a, b]; ring] at hint
  change 1 / 2 * c ≤ 4 * ∫ x in a..b, ‖G x‖ ^ 2 at hint
  have hmono : ∫ y in a..b, ‖G y‖ ^ 2 ≤ ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖G u‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by dsimp only [a]; linarith) hab
      (by dsimp only [b]; linarith) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hG_cont.norm.mono hsub_m).pow 2).intervalIntegrable
  linarith

private lemma dyadic_unit_pt_bound {C_p x h Y T' : ℝ}
    (hC_p : 0 < C_p) (hh1 : 1 ≤ h) (hY_lo : 4 * h + 64 ≤ Y) (hYx : Y ≤ x)
    (hlogY_ge : 3 ≤ Real.log Y) (hlogY4 : Real.log (Y + 6) ≤ 2 * Real.log Y)
    (hT' : ∀ (m : ℕ) (u : ℝ), 2 ≤ m → (m : ℝ) + 1 / 4 ≤ u → u ≤ (m : ℝ) + 3 / 4 →
      (Y / 4) * Real.log Y ≤ u ^ 2 →
      ‖(Chebyshev.psi u : ℂ) - (u : ℂ) + ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖ ≤
        C_p * (u * (Real.log u) ^ 2 / ((Y / 4) * Real.log Y) + Real.log u))
    {k : ℕ} (hk : k ∈ Finset.Icc ⌊Y / 2⌋₊ ⌊Y⌋₊)
    (hH_lo_cont : ContinuousOn (fun r : ℝ ↦
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ |ρ.im| ≤ Y / h),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (r : ℂ) ^ (ρ - 1)) (Set.Ioi 0))
    (hG_hi_cont : ContinuousOn (fun u : ℝ ↦
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ) (Set.Ioi 0))
    (hftc_lo : ∀ r ∈ Set.Icc (Y / 4) (2 * Y),
      HasDerivAt (fun s : ℝ ↦
        ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ |ρ.im| ≤ Y / h),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (s : ℂ) ^ ρ / ρ)
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ |ρ.im| ≤ Y / h),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (r : ℂ) ^ (ρ - 1)) r)
    (hT_le_Y4sq : (Y / 4) * Real.log Y ≤ (Y / 4) ^ 2)
    (hKh_le : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ h + 2)
    (hM₁_sub : Y / 4 ≤ ((⌊Y / 2⌋₊ - (⌈h⌉₊ + 1) : ℕ) : ℝ))
    (hk_ge : 34 ≤ k)
    {t : ℝ} (ht : t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    (shortIntervalCenteredSum x h t) ^ 2 ≤
      (16 * h) * (∫ r in ((k : ℝ) - ((⌈h⌉₊ + 1 : ℕ) : ℝ))..((k : ℝ) + 1),
        ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ |ρ.im| ≤ Y / h),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (r : ℂ) ^ (ρ - 1)‖ ^ 2) +
        8 * (∫ u in (k : ℝ)..((k : ℝ) + 1),
          ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2) +
        8 * ((∫ u in (⌊(k : ℝ) - h⌋₊ : ℝ)..((⌊(k : ℝ) - h⌋₊ : ℝ) + 1),
            ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2) +
          (∫ u in ((⌊(k : ℝ) - h⌋₊ + 1 : ℕ) : ℝ)..(((⌊(k : ℝ) - h⌋₊ + 1 : ℕ) : ℝ) + 1),
            ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2)) +
        600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2 := by
  set M₁ : ℕ := ⌊Y / 2⌋₊; set K_h : ℕ := ⌈h⌉₊ + 1
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set S_lo : Finset ℂ := S.filter (fun ρ ↦ |ρ.im| ≤ Y / h)
  set S_hi : Finset ℂ := S.filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h)
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  let H_lo : ℝ → ℂ := fun r ↦ ∑ ρ ∈ S_lo, mc ρ * (r : ℂ) ^ (ρ - 1)
  let G_hi : ℝ → ℂ := fun u ↦ ∑ ρ ∈ S_hi, mc ρ * (1 / ρ) * (u : ℂ) ^ ρ
  set T : ℝ := (Y / 4) * Real.log Y
  have hY_pos : 0 < Y := by linarith only [hh1, hY_lo]
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hk_ge_Y2 : Y / 2 - 1 ≤ (k : ℝ) := by
    have h1 : Y / 2 - 1 ≤ (M₁ : ℝ) := by linarith only [Nat.lt_floor_add_one (Y / 2)]
    have h2 : (M₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    linarith only [h1, h2]
  have hk_le_Y : (k : ℝ) ≤ Y := (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ ⌊Y⌋₊).trans
    (Nat.floor_le (by linarith only [hY_pos]))
  have hth_ge : 32 ≤ t - h := by linarith only [ht.1, hY_lo, hk_ge_Y2, hh1]
  have hkh_nn : 0 ≤ (k : ℝ) - h := by linarith only [hY_lo, hk_ge_Y2, hh1]
  have hfl_eq : ⌊t - h⌋₊ = ⌊(k : ℝ) - h⌋₊ ∨ ⌊t - h⌋₊ = ⌊(k : ℝ) - h⌋₊ + 1 := by
    have hlo1 : (⌊(k : ℝ) - h⌋₊ : ℝ) ≤ t - h :=
      (Nat.floor_le hkh_nn).trans (by linarith only [ht.1])
    have hhi1 : t - h < ((⌊(k : ℝ) - h⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast; linarith only [Nat.lt_floor_add_one ((k : ℝ) - h), ht.2]
    have h1 : ⌊(k : ℝ) - h⌋₊ ≤ ⌊t - h⌋₊ := Nat.le_floor hlo1
    have h2 : ⌊t - h⌋₊ < ⌊(k : ℝ) - h⌋₊ + 2 := (Nat.floor_lt (by linarith only [hth_ge])).mpr hhi1
    omega
  set m₁ : ℕ := ⌊t - h⌋₊
  have hm₁_ge : 32 ≤ m₁ := Nat.le_floor hth_ge
  have hm₁_real : (32 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_ge
  have hk_real : (34 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hm₁_lt_k : m₁ < k := by
    have hfl_m₁ : (m₁ : ℝ) ≤ t - h := Nat.floor_le (by linarith only [hth_ge])
    have hm₁_lt : (m₁ : ℝ) < (k : ℝ) := by linarith only [hfl_m₁, ht.2, hh1]
    exact Nat.cast_lt.mp hm₁_lt
  have hdiff := shortIntervalCenteredSum_eq_psi_sub (x := x) (h := h)
    (by linarith only [hY_pos, hYx]) (by linarith only [hh1]) t
  dsimp only at hdiff
  set u₂ : ℝ := min (max t 0) x
  have hu₁_eq : min (max (t - h) 0) x = t - h := by
    rw [max_eq_left (by linarith only [hth_ge]),
      min_eq_left (by linarith only [ht.2, hk_le_Y, hYx, hh1])]
  have hu₂_ge : (k : ℝ) ≤ u₂ := by
    dsimp only [u₂]
    refine le_min (le_max_of_le_left ht.1.le) (hk_le_Y.trans hYx)
  have hu₂_le_t : u₂ ≤ t :=
    (min_le_left _ _).trans (max_le le_rfl (by linarith only [ht.1]))
  rw [hu₁_eq] at hdiff
  have hfl_u₂ : ⌊u₂⌋₊ = k := (Nat.floor_eq_iff (by linarith only [hk_real, hu₂_ge])).mpr
    ⟨hu₂_ge, by linarith only [hu₂_le_t, ht.2]⟩
  have hsum_split : ∀ u : ℝ, ∑ ρ ∈ S, mc ρ * (u : ℂ) ^ ρ / ρ =
        (∑ ρ ∈ S_lo, mc ρ * (u : ℂ) ^ ρ / ρ) + G_hi u := fun u ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ |ρ.im| ≤ Y / h)]
    congr 1; dsimp only [G_hi]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr_per : ∀ (u : ℝ), 1 ≤ u → u ≤ Y + 6 →
      ‖(Chebyshev.psi u : ℂ) - (u : ℂ) + ∑ ρ ∈ S, mc ρ * (u : ℂ) ^ ρ / ρ‖ ≤
        C_p * (u * (Real.log u) ^ 2 / T + Real.log u) →
      ‖(Chebyshev.psi u : ℂ) - (u : ℂ) + ∑ ρ ∈ S, mc ρ * (u : ℂ) ^ ρ / ρ‖ ≤
        130 * C_p * Real.log Y := fun u hu1 hu hbd ↦ by
    have hu_pos : 0 < u := by linarith only [hu1]
    have hlog_u : Real.log u ≤ 2 * Real.log Y := (Real.log_le_log hu_pos hu).trans hlogY4
    have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hdiv : u * (Real.log u) ^ 2 / T ≤ 32 * Real.log Y := by
      rw [div_le_iff₀ hT_pos]; dsimp only [T]
      have hsq : (Real.log u) ^ 2 ≤ 4 * (Real.log Y) ^ 2 := by
        have hsq1 : (Real.log u) ^ 2 ≤ (2 * Real.log Y) ^ 2 := sq_le_sq.mpr
          (by rw [abs_of_nonneg hlog_u_nn, abs_of_nonneg (by positivity)]; exact hlog_u)
        linarith only [hsq1]
      have h68 : (68 : ℝ) ≤ Y := by linarith only [hh1, hY_lo]
      calc u * (Real.log u) ^ 2
          ≤ (2 * Y) * (4 * (Real.log Y) ^ 2) :=
            mul_le_mul (by linarith only [hu, h68]) hsq (sq_nonneg _) (by positivity)
        _ = 32 * Real.log Y * ((Y / 4) * Real.log Y) := by ring
    exact hbd.trans ((mul_le_mul_of_nonneg_left
      (by linarith only [hdiv, hlog_u, hlogY_ge] :
        u * (Real.log u) ^ 2 / T + Real.log u ≤ 130 * Real.log Y) hC_p.le).trans_eq (by ring))
  set L_val : ℝ :=
    (16 * h) * (∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2)
  set E_val : ℝ := 600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2
  have htwo_var : ∀ y₁ y₂ : ℝ,
      y₁ ∈ Set.Icc ((m₁ : ℝ) + 1 / 4) ((m₁ : ℝ) + 3 / 4) →
      y₂ ∈ Set.Icc ((k : ℝ) + 1 / 4) ((k : ℝ) + 3 / 4) →
      (shortIntervalCenteredSum x h t) ^ 2 ≤
        L_val + 4 * ‖G_hi y₂‖ ^ 2 + 4 * ‖G_hi y₁‖ ^ 2 + E_val := by
    intro y₁ y₂ hy₁ hy₂
    have hy₁_le : y₁ ≤ y₂ := by
      have hm1k : (m₁ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hm₁_lt_k
      linarith only [hy₁.2, hy₂.1, hm1k]
    have hy₁_ge_Y4 : Y / 4 ≤ y₁ := by
      have hfl_m₁ : t - h - 1 ≤ (m₁ : ℝ) := by linarith only [Nat.lt_floor_add_one (t - h)]
      linarith only [hy₁.1, hfl_m₁, ht.1, hk_ge_Y2, hY_lo]
    have hy₂_ge_Y4 : Y / 4 ≤ y₂ := hy₁_ge_Y4.trans hy₁_le
    have hper1 := hT' m₁ y₁ (by omega) hy₁.1 hy₁.2 (hT_le_Y4sq.trans (sq_le_sq.mpr
      (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith only [hY_pos, hy₁_ge_Y4])]
          exact hy₁_ge_Y4)))
    have hper2 := hT' k y₂ (by omega) hy₂.1 hy₂.2 (hT_le_Y4sq.trans (sq_le_sq.mpr
      (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith only [hY_pos, hy₂_ge_Y4])]
          exact hy₂_ge_Y4)))
    change ‖(Chebyshev.psi y₁ : ℂ) - (y₁ : ℂ) + ∑ ρ ∈ S, mc ρ * (y₁ : ℂ) ^ ρ / ρ‖ ≤
      C_p * (y₁ * (Real.log y₁) ^ 2 / T + Real.log y₁) at hper1
    change ‖(Chebyshev.psi y₂ : ℂ) - (y₂ : ℂ) + ∑ ρ ∈ S, mc ρ * (y₂ : ℂ) ^ ρ / ρ‖ ≤
      C_p * (y₂ * (Real.log y₂) ^ 2 / T + Real.log y₂) at hper2
    have hfl_y₂ : ⌊y₂⌋₊ = k := (Nat.floor_eq_iff (by linarith only [hy₂.1, hk_real])).mpr
      ⟨by linarith only [hy₂.1], by linarith only [hy₂.2]⟩
    have hpsi2 : Chebyshev.psi u₂ = Chebyshev.psi y₂ := by
      rw [Chebyshev.psi, Chebyshev.psi, hfl_u₂, hfl_y₂]
    have hfl_y₁ : ⌊y₁⌋₊ = m₁ := (Nat.floor_eq_iff (by linarith only [hy₁.1, hm₁_real])).mpr
      ⟨by linarith only [hy₁.1], by linarith only [hy₁.2]⟩
    have hpsi1 : Chebyshev.psi (t - h) = Chebyshev.psi y₁ := by
      rw [Chebyshev.psi, Chebyshev.psi]; change _ = ∑ _ ∈ _, _
      rw [show ⌊t - h⌋₊ = m₁ from rfl, hfl_y₁]
    have hper1' := herr_per y₁ (by linarith only [hy₁.1, hm₁_real])
      (hy₁_le.trans (by linarith only [hy₂.2, hk_le_Y])) hper1
    have hper2' := herr_per y₂ (by linarith only [hy₂.1, hk_real])
      (by linarith only [hy₂.2, hk_le_Y]) hper2
    have hlo_diff : ‖(∑ ρ ∈ S_lo, mc ρ * (y₂ : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ S_lo, mc ρ * (y₁ : ℂ) ^ ρ / ρ‖ ≤ Real.sqrt (4 * h) *
          Real.sqrt (∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2) := by
      have hy₁_sub : Set.uIcc y₁ y₂ ⊆ Set.Icc (Y / 4) (2 * Y) := fun r hr ↦ by
        rw [Set.uIcc_of_le hy₁_le] at hr
        have h68 : (68 : ℝ) ≤ Y := by linarith only [hh1, hY_lo]
        exact ⟨hy₁_ge_Y4.trans hr.1, by linarith only [hr.2, hy₂.2, hk_le_Y, h68]⟩
      have hy₁_sub' : Set.uIcc y₁ y₂ ⊆ Set.Ioi 0 := fun r hr ↦ by
        have hr1 := (hy₁_sub hr).1; simp only [Set.mem_Ioi]; linarith only [hr1, hY_pos]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hftc_lo r (hy₁_sub hr))
        (hH_lo_cont.mono hy₁_sub').intervalIntegrable
      have hnorm_int : ‖(∑ ρ ∈ S_lo, mc ρ * (y₂ : ℂ) ^ ρ / ρ) -
            ∑ ρ ∈ S_lo, mc ρ * (y₁ : ℂ) ^ ρ / ρ‖ ≤ ∫ r in y₁..y₂, ‖H_lo r‖ := by
        rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hy₁_le
      have hcs := intervalIntegral_sq_le_sub_mul hy₁_le (hH_lo_cont.norm.mono hy₁_sub')
      have hfl : (k : ℝ) - h - 1 ≤ (m₁ : ℝ) := by
        linarith only [Nat.lt_floor_add_one (t - h), ht.1]
      have hy_diff : y₂ - y₁ ≤ 4 * h := by linarith only [hy₂.2, hy₁.1, hfl, hh1]
      have hsub_k : Set.uIcc ((k : ℝ) - (K_h : ℝ)) ((k : ℝ) + 1) ⊆ Set.Ioi 0 := fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith only [hh1])] at hr
        have h1 : Y / 4 ≤ ((M₁ - K_h : ℕ) : ℝ) := hM₁_sub
        have h2 : ((M₁ - K_h : ℕ) : ℝ) ≤ ((k - K_h : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).1 K_h
        have hle_k : K_h ≤ k := by exact_mod_cast (by linarith only [hKh_le, hk_ge_Y2, hY_lo, hh1] :
          (K_h : ℝ) ≤ (k : ℝ))
        rw [Nat.cast_sub hle_k] at h2; simp only [Set.mem_Ioi]; linarith only [hr.1, h1, h2, hY_pos]
      have hy₁_ge_k : (k : ℝ) - (K_h : ℝ) ≤ y₁ := by
        have h1 : h + 1 ≤ (K_h : ℝ) := by
          dsimp only [K_h]; push_cast; linarith only [Nat.le_ceil h]
        linarith only [hy₁.1, hfl, h1]
      have hy₂_le_k1 : y₂ ≤ (k : ℝ) + 1 := by linarith only [hy₂.2]
      have hint_mono : ∫ r in y₁..y₂, ‖H_lo r‖ ^ 2 ≤
          ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2 :=
        intervalIntegral.integral_mono_interval hy₁_ge_k hy₁_le hy₂_le_k1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((hH_lo_cont.norm.mono hsub_k).pow 2).intervalIntegrable
      have hprod : (∫ r in y₁..y₂, ‖H_lo r‖) ^ 2 ≤
          (4 * h) * ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2 :=
        hcs.trans (mul_le_mul hy_diff hint_mono
          (intervalIntegral.integral_nonneg hy₁_le fun _ _ ↦ sq_nonneg _) (by positivity))
      calc ‖(∑ ρ ∈ S_lo, mc ρ * (y₂ : ℂ) ^ ρ / ρ) - ∑ ρ ∈ S_lo, mc ρ * (y₁ : ℂ) ^ ρ / ρ‖
          ≤ ∫ r in y₁..y₂, ‖H_lo r‖ := hnorm_int
        _ = Real.sqrt ((∫ r in y₁..y₂, ‖H_lo r‖) ^ 2) :=
            (Real.sqrt_sq (intervalIntegral.integral_nonneg hy₁_le fun _ _ ↦ norm_nonneg _)).symm
        _ ≤ Real.sqrt ((4 * h) * ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2) :=
            Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (4 * h) *
          Real.sqrt (∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2) :=
            Real.sqrt_mul (by positivity) _
    have habs_sc : |shortIntervalCenteredSum x h t| ≤
        ‖(∑ ρ ∈ S_lo, mc ρ * (y₂ : ℂ) ^ ρ / ρ) - ∑ ρ ∈ S_lo, mc ρ * (y₁ : ℂ) ^ ρ / ρ‖ +
          ‖G_hi y₂‖ + ‖G_hi y₁‖ + 260 * C_p * Real.log Y + 4 := by
      have h1 : |shortIntervalCenteredSum x h t| ≤
          |(Chebyshev.psi y₂ - y₂) - (Chebyshev.psi y₁ - y₁)| + 4 := by
        have hy₂_u : |u₂ - y₂| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith only [hu₂_ge, hu₂_le_t, ht.2, hy₂.1, hy₂.2]
        have hy₁_th : |(t - h) - y₁| ≤ 1 := by
          dsimp only [m₁] at hy₁
          have hfl1 := Nat.floor_le (by linarith only [hth_ge] : 0 ≤ t - h)
          have hfl2 := Nat.lt_floor_add_one (t - h)
          rw [abs_le]; constructor <;> linarith only [hfl1, hfl2, hy₁.1, hy₁.2]
        rw [hpsi2, hpsi1] at hdiff
        have h_eq : (Chebyshev.psi y₂ - u₂ - (Chebyshev.psi y₁ - (t - h))) -
            ((Chebyshev.psi y₂ - y₂) - (Chebyshev.psi y₁ - y₁)) = (y₂ - u₂) - (y₁ - (t - h)) := by
          ring
        have h_tri1 := abs_sub_abs_le_abs_sub (shortIntervalCenteredSum x h t)
          (Chebyshev.psi y₂ - u₂ - (Chebyshev.psi y₁ - (t - h)))
        have h_tri2 := abs_sub_abs_le_abs_sub
          (Chebyshev.psi y₂ - u₂ - (Chebyshev.psi y₁ - (t - h)))
          ((Chebyshev.psi y₂ - y₂) - (Chebyshev.psi y₁ - y₁))
        rw [h_eq] at h_tri2
        have h_bd : |(y₂ - u₂) - (y₁ - (t - h))| ≤ 2 := by
          have hsub_abs := abs_sub (y₂ - u₂) (y₁ - (t - h))
          rw [abs_sub_comm y₂ u₂, abs_sub_comm y₁ (t - h)] at hsub_abs
          linarith only [hsub_abs, hy₂_u, hy₁_th]
        linarith only [hdiff, h_tri1, h_tri2, h_bd]
      have h2 : |(Chebyshev.psi y₂ - y₂) - (Chebyshev.psi y₁ - y₁)| =
          ‖((Chebyshev.psi y₂ : ℂ) - (y₂ : ℂ)) - ((Chebyshev.psi y₁ : ℂ) - (y₁ : ℂ))‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
      set P₂ : ℂ := (Chebyshev.psi y₂ : ℂ) - (y₂ : ℂ) + ∑ ρ ∈ S, mc ρ * (y₂ : ℂ) ^ ρ / ρ
      set P₁ : ℂ := (Chebyshev.psi y₁ : ℂ) - (y₁ : ℂ) + ∑ ρ ∈ S, mc ρ * (y₁ : ℂ) ^ ρ / ρ
      set D_lo : ℂ := (∑ ρ ∈ S_lo, mc ρ * (y₂ : ℂ) ^ ρ / ρ) - ∑ ρ ∈ S_lo, mc ρ * (y₁ : ℂ) ^ ρ / ρ
      have hid : ((Chebyshev.psi y₂ : ℂ) - (y₂ : ℂ)) - ((Chebyshev.psi y₁ : ℂ) - (y₁ : ℂ)) =
          P₂ - P₁ - D_lo - G_hi y₂ + G_hi y₁ := by
        dsimp only [P₂, P₁, D_lo]; rw [hsum_split y₂, hsum_split y₁]; ring
      rw [h2, hid] at h1
      have hns1 := norm_sub_le (P₂ - P₁ - D_lo) (G_hi y₂)
      have hns2 := norm_sub_le (P₂ - P₁) D_lo
      have hns3 := norm_sub_le P₂ P₁
      have hadd := norm_add_le (P₂ - P₁ - D_lo - G_hi y₂) (G_hi y₁)
      linarith only [h1, hadd, hns1, hns2, hns3, hper1', hper2']
    set L := Real.sqrt (4 * h) *
      Real.sqrt (∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2)
    set G2 := ‖G_hi y₂‖; set G1 := ‖G_hi y₁‖; set E := 260 * C_p * Real.log Y + 4
    have h4sq : (L + G2 + G1 + E) ^ 2 ≤ 4 * L ^ 2 + 4 * G2 ^ 2 + 4 * G1 ^ 2 + 4 * E ^ 2 := by
      have hs1 : 0 ≤ (L - G2) ^ 2 := sq_nonneg _
      have hs2 : 0 ≤ (G1 - E) ^ 2 := sq_nonneg _
      have hs3 : 0 ≤ ((L + G2) - (G1 + E)) ^ 2 := sq_nonneg _
      have hsq1 : (L + G2) ^ 2 ≤ 2 * L ^ 2 + 2 * G2 ^ 2 := by linarith only [hs1]
      have hsq2 : (G1 + E) ^ 2 ≤ 2 * G1 ^ 2 + 2 * E ^ 2 := by linarith only [hs2]
      have hsq3 : ((L + G2) + (G1 + E)) ^ 2 ≤ 2 * (L + G2) ^ 2 + 2 * (G1 + E) ^ 2 := by
        linarith only [hs3]
      linarith only [hsq1, hsq2, hsq3]
    have hL_sq : L ^ 2 = (4 * h) * ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2 := by
      dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (intervalIntegral.integral_nonneg (by linarith only [hh1])
          fun _ _ ↦ sq_nonneg _)]
    have hE_sq : 4 * E ^ 2 ≤ E_val := by
      dsimp only [E, E_val]
      have h1 : (260 * C_p * Real.log Y + 4) ^ 2 ≤
          2 * (260 * C_p * Real.log Y) ^ 2 + 2 * 4 ^ 2 := by
        have hs := sq_nonneg (260 * C_p * Real.log Y - 4); linarith only [hs]
      have hlog9 : 9 ≤ (Real.log Y) ^ 2 := by nlinarith only [hlogY_ge]
      have hterm1 : 8 * (260 * C_p * Real.log Y) ^ 2 ≤ 600000 * C_p ^ 2 * (Real.log Y) ^ 2 := by
        have hc : 0 ≤ C_p ^ 2 * (Real.log Y) ^ 2 := by positivity
        nlinarith only [hc]
      have hterm2 : (128 : ℝ) ≤ 600000 * (Real.log Y) ^ 2 := by linarith only [hlog9]
      calc 4 * (260 * C_p * Real.log Y + 4) ^ 2
          ≤ 8 * (260 * C_p * Real.log Y) ^ 2 + 128 := by linarith only [h1]
        _ ≤ 600000 * C_p ^ 2 * (Real.log Y) ^ 2 + 600000 * (Real.log Y) ^ 2 :=
            add_le_add hterm1 hterm2
        _ = 600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2 := by ring
    have hRHS_nn : 0 ≤ L + G2 + G1 + E := by dsimp only [L, G2, G1, E]; positivity
    have hsc_sq : (shortIntervalCenteredSum x h t) ^ 2 ≤ (L + G2 + G1 + E) ^ 2 :=
      sq_le_sq.mpr ((by linarith only [habs_sc, hlo_diff] :
        |shortIntervalCenteredSum x h t| ≤ L + G2 + G1 + E).trans_eq
        (abs_of_nonneg hRHS_nn).symm)
    have h4L' : 4 * L ^ 2 = L_val := by dsimp only [L_val]; rw [hL_sq]; ring
    linarith only [hsc_sq, h4sq, hE_sq, h4L']
  have hstep_y₂ : ∀ y₁ ∈ Set.Icc ((m₁ : ℝ) + 1 / 4) ((m₁ : ℝ) + 3 / 4),
      (shortIntervalCenteredSum x h t) ^ 2 - L_val - 4 * ‖G_hi y₁‖ ^ 2 - E_val ≤
        8 * ∫ u in (k : ℝ)..((k : ℝ) + 1), ‖G_hi u‖ ^ 2 := fun y₁ hy₁ ↦
    unit_interval_avg_G_hi (by omega) hG_hi_cont fun y₂ hy₂ ↦ by
      linarith only [htwo_var y₁ y₂ hy₁ hy₂]
  have hstep_y₁ :
      (shortIntervalCenteredSum x h t) ^ 2 - L_val -
          8 * (∫ u in (k : ℝ)..((k : ℝ) + 1), ‖G_hi u‖ ^ 2) - E_val ≤
        8 * ∫ u in (m₁ : ℝ)..((m₁ : ℝ) + 1), ‖G_hi u‖ ^ 2 :=
    unit_interval_avg_G_hi (by omega) hG_hi_cont fun y₁ hy₁ ↦ by
      linarith only [hstep_y₂ y₁ hy₁]
  have hm₁_int_le :
      (∫ u in (m₁ : ℝ)..((m₁ : ℝ) + 1), ‖G_hi u‖ ^ 2) ≤
        (∫ u in (⌊(k : ℝ) - h⌋₊ : ℝ)..((⌊(k : ℝ) - h⌋₊ : ℝ) + 1), ‖G_hi u‖ ^ 2) +
          ∫ u in ((⌊(k : ℝ) - h⌋₊ + 1 : ℕ) : ℝ)..(((⌊(k : ℝ) - h⌋₊ + 1 : ℕ) : ℝ) + 1),
            ‖G_hi u‖ ^ 2 := by
    have hnn : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ)..((r : ℝ) + 1), ‖G_hi u‖ ^ 2 := fun r ↦
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    rcases hfl_eq with h1 | h2
    · rw [show m₁ = ⌊(k : ℝ) - h⌋₊ from h1]; linarith only [hnn (⌊(k : ℝ) - h⌋₊ + 1)]
    · rw [show m₁ = ⌊(k : ℝ) - h⌋₊ + 1 from h2]; linarith only [hnn ⌊(k : ℝ) - h⌋₊]
  linarith only [hstep_y₁, hm₁_int_le]

private lemma dyadic_unit_interval_bound {C_p x h Y T' : ℝ}
    (hC_p : 0 < C_p) (hh1 : 1 ≤ h) (hY_lo : 4 * h + 64 ≤ Y) (hYx : Y ≤ x)
    (hlogY_ge : 3 ≤ Real.log Y) (hlogY4 : Real.log (Y + 6) ≤ 2 * Real.log Y)
    (hT' : ∀ (m : ℕ) (u : ℝ), 2 ≤ m → (m : ℝ) + 1 / 4 ≤ u → u ≤ (m : ℝ) + 3 / 4 →
      (Y / 4) * Real.log Y ≤ u ^ 2 →
      ‖(Chebyshev.psi u : ℂ) - (u : ℂ) + ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖ ≤
        C_p * (u * (Real.log u) ^ 2 / ((Y / 4) * Real.log Y) + Real.log u))
    {k : ℕ} (hk : k ∈ Finset.Icc ⌊Y / 2⌋₊ ⌊Y⌋₊) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), (shortIntervalCenteredSum x h t) ^ 2 ≤
      (16 * h) * (∫ r in ((k : ℝ) - ((⌈h⌉₊ + 1 : ℕ) : ℝ))..((k : ℝ) + 1),
        ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ |ρ.im| ≤ Y / h),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (r : ℂ) ^ (ρ - 1)‖ ^ 2) +
        8 * (∫ u in (k : ℝ)..((k : ℝ) + 1),
          ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2) +
        8 * ((∫ u in (⌊(k : ℝ) - h⌋₊ : ℝ)..((⌊(k : ℝ) - h⌋₊ : ℝ) + 1),
            ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2) +
          (∫ u in ((⌊(k : ℝ) - h⌋₊ + 1 : ℕ) : ℝ)..(((⌊(k : ℝ) - h⌋₊ + 1 : ℕ) : ℝ) + 1),
            ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (u : ℂ) ^ ρ‖ ^ 2)) +
        600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2 := by
  set M₁ : ℕ := ⌊Y / 2⌋₊; set K_h : ℕ := ⌈h⌉₊ + 1
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set S_lo : Finset ℂ := S.filter (fun ρ ↦ |ρ.im| ≤ Y / h)
  set S_hi : Finset ℂ := S.filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h)
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  let H_lo : ℝ → ℂ := fun r ↦ ∑ ρ ∈ S_lo, mc ρ * (r : ℂ) ^ (ρ - 1)
  let G_hi : ℝ → ℂ := fun u ↦ ∑ ρ ∈ S_hi, mc ρ * (1 / ρ) * (u : ℂ) ^ ρ
  set T : ℝ := (Y / 4) * Real.log Y
  have hY_pos : 0 < Y := by linarith
  have hlogY_le_Y4 : Real.log Y ≤ Y / 4 := by
    have hexp : Real.log Y ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hY_pos] at h; linarith
    have h1 : (2 * Y ^ (1 / 2 : ℝ)) ^ 2 ≤ (Y / 4) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hY_pos.le]
      norm_num
      have : (68 : ℝ) ≤ Y := by linarith
      nlinarith
    exact hexp.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith) h1)
  have hT_le_Y4sq : T ≤ (Y / 4) ^ 2 := by
    dsimp only [T]; rw [sq]; exact mul_le_mul_of_nonneg_left hlogY_le_Y4 (by positivity)
  have hM₁_ge : 34 ≤ M₁ := Nat.le_floor (by linarith)
  have hKh_le : (K_h : ℝ) ≤ h + 2 := by
    dsimp only [K_h]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ h)]
  have hM₁_sub : Y / 4 ≤ ((M₁ - K_h : ℕ) : ℝ) := by
    have h1 : Y / 2 - 1 ≤ (M₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Y / 2)]
    have hle : K_h ≤ M₁ := by
      exact_mod_cast (by linarith [hKh_le] : (K_h : ℝ) ≤ (M₁ : ℝ))
    rw [Nat.cast_sub hle]; linarith
  have hH_lo_cont : ContinuousOn H_lo (Set.Ioi 0) :=
    continuousOn_finset_sum' S_lo _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have hG_hi_cont : ContinuousOn G_hi (Set.Ioi 0) :=
    continuousOn_finset_sum' S_hi _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have hftc_lo : ∀ r ∈ Set.Icc (Y / 4) (2 * Y),
      HasDerivAt (fun s : ℝ ↦ ∑ ρ ∈ S_lo, mc ρ * (s : ℂ) ^ ρ / ρ) (H_lo r) r := by
    intro r hr; have hr_pos : 0 < r := by linarith [hr.1]
    have h1 : HasDerivAt (∑ ρ ∈ S_lo, fun s : ℝ ↦ mc ρ * (s : ℂ) ^ ρ / ρ)
        (∑ ρ ∈ S_lo, mc ρ * (ρ * (r : ℂ) ^ (ρ - 1) * 1 * Complex.ofRealCLM 1) / ρ) r :=
      HasDerivAt.sum (u := S_lo) fun ρ _ ↦ ((((hasDerivAt_id (r : ℂ)).cpow_const
          (Or.inl (by simpa [Complex.ofReal_re] using hr_pos))).comp r
          (Complex.ofRealCLM.hasDerivAt (x := r))).const_mul (mc ρ)).div_const ρ
    have hfn : (∑ ρ ∈ S_lo, fun s : ℝ ↦ mc ρ * (s : ℂ) ^ ρ / ρ) =
        fun s : ℝ ↦ ∑ ρ ∈ S_lo, mc ρ * (s : ℂ) ^ ρ / ρ := funext fun s ↦ by simp
    rw [hfn] at h1
    exact h1.congr_deriv (Finset.sum_congr rfl fun ρ hρ ↦ by
      have hζ := (RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1).1
      have hρ0 : ρ ≠ 0 := by intro h0; rw [h0, riemannZeta_zero] at hζ; norm_num at hζ
      field_simp [hρ0]; simp)
  have hk_ge : 34 ≤ k := hM₁_ge.trans (Finset.mem_Icc.mp hk).1
  have hpt : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
      (shortIntervalCenteredSum x h t) ^ 2 ≤ _ := fun t ht ↦
    dyadic_unit_pt_bound hC_p hh1 hY_lo hYx hlogY_ge hlogY4 hT' hk hH_lo_cont hG_hi_cont
      hftc_lo hT_le_Y4sq hKh_le hM₁_sub hk_ge ht
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine (MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_shortIntervalCenteredSum_sq x h (k : ℝ) ((k : ℝ) + 1)).1.mono_set
      Set.Ioo_subset_Ioc_self)
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt).trans_eq ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
  have hlen : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hlen, one_mul]


private lemma dyadic_H_lo_integral_le {C_z C_i h Y B₀ T' : ℝ}
    (hC_z : 0 < C_z) (hC_i : 0 < C_i) (hh1 : 1 ≤ h) (hY_lo : 4 * h + 64 ≤ Y)
    (hlogY_ge : 3 ≤ Real.log Y) (hT'_le_Y2 : T' ≤ Y ^ 2)
    (hzero : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (Y ^ 2), ρ.re ≤ B₀)
    (hcnt : ∀ T : ℝ, 2 ≤ T → (RiemannZeta.zetaZeroCount 0 T : ℝ) ≤ C_z * T * Real.log T)
    (hint_c : ∀ {Y a b T' : ℝ} {S : Finset ℂ}, 0 < Y → Y / 2 ≤ a → a ≤ b → b ≤ 2 * Y →
      S ⊆ RiemannZeta.zetaZerosInBox 0 T' → ∀ (w : ℂ → ℂ),
        ∫ t in a..b, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * w ρ * (t : ℂ) ^ ρ‖ ^ 2 ≤
        C_i * Y * ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖w ρ‖ ^ 2 *
          (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)) :
    ∫ r in (Y / 4)..(2 * Y),
      ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ |ρ.im| ≤ Y / h),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (r : ℂ) ^ (ρ - 1)‖ ^ 2 ≤
      96 * C_i * C_z * (1 / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := by linarith
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set S_lo : Finset ℂ := S.filter (fun ρ ↦ |ρ.im| ≤ Y / h)
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  let m : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ)
  let H_lo : ℝ → ℂ := fun r ↦ ∑ ρ ∈ S_lo, mc ρ * (r : ℂ) ^ (ρ - 1)
  have hS_sub : S ⊆ RiemannZeta.zetaZerosInBox 0 (Y ^ 2) := fun ρ hρ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans hT'_le_Y2⟩
  have hH_lo_cont : ContinuousOn H_lo (Set.Ioi 0) :=
    continuousOn_finset_sum' S_lo _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have h1 := hint_c (Y := Y) (a := Y / 2) (b := 2 * Y) (by linarith) le_rfl (by linarith) le_rfl
    ((Finset.filter_subset (fun ρ : ℂ ↦ |ρ.im| ≤ Y / h) S).trans hS_sub) (fun _ ↦ 1)
  have h2 := hint_c (Y := Y / 2) (a := Y / 4) (b := Y / 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
    ((Finset.filter_subset (fun ρ : ℂ ↦ |ρ.im| ≤ Y / h) S).trans hS_sub) (fun _ ↦ 1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := Y / 4) (b := Y / 2) (c := 2 * Y)
    ((hH_lo_cont.norm.mono (fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hr; simp only [Set.mem_Ioi]
      linarith [hr.1, hh1, hY_lo])).pow 2).intervalIntegrable
    ((hH_lo_cont.norm.mono (fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hr; simp only [Set.mem_Ioi]
      linarith [hr.1, hh1, hY_lo])).pow 2).intervalIntegrable
  have hrew_1 : ∀ r : ℝ, Y / 4 ≤ r → ‖H_lo r‖ ^ 2 ≤ (16 / Y ^ 2) *
      ‖∑ ρ ∈ S_lo, mc ρ * (1 : ℂ) * (r : ℂ) ^ ρ‖ ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := by linarith
    have heq : H_lo r = (r : ℂ)⁻¹ * ∑ ρ ∈ S_lo, mc ρ * (1 : ℂ) * (r : ℂ) ^ ρ := by
      dsimp only [H_lo]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), Complex.cpow_one]; ring
    rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow,
      inv_pow]
    have hinv : (r ^ 2)⁻¹ ≤ 16 / Y ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hr_pos) (sq_pos_of_pos hY_pos)]; nlinarith
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hsum_lo : ∑ ρ ∈ S_lo, m ρ * ‖(1 : ℂ)‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4) ≤
      4 * C_z * (Y / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
    have hcnt_lo : ∑ ρ ∈ S_lo, m ρ ≤ 2 * C_z * (Y / h) * Real.log Y := by
      have hsub_box : S_lo ⊆ RiemannZeta.zetaZerosInBox 0 (Y / h) := fun ρ hρ ↦ by
        obtain ⟨hρS, him⟩ := Finset.mem_filter.mp hρ
        obtain ⟨h1, h2, h3, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρS
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, him⟩
      have hle_cnt : ∑ ρ ∈ S_lo, m ρ ≤ (RiemannZeta.zetaZeroCount 0 (Y / h) : ℝ) := by
        have hnat : ∑ ρ ∈ S_lo, RiemannZeta.zetaZeroOrder ρ ≤
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (Y / h), RiemannZeta.zetaZeroOrder ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ ↦ Nat.zero_le _
        have hnat' :
            ∑ ρ ∈ S_lo, RiemannZeta.zetaZeroOrder ρ ≤ RiemannZeta.zetaZeroCount 0 (Y / h) := hnat
        dsimp only [m]; exact_mod_cast hnat'
      refine hle_cnt.trans ((hcnt (Y / h) (by rw [le_div_iff₀ (by linarith)]; linarith)).trans ?_)
      have hYh_pos : 0 < Y / h := div_pos hY_pos (by linarith)
      have hlog_le : Real.log (Y / h) ≤ Real.log Y :=
        Real.log_le_log hYh_pos (div_le_self hY_pos.le hh1)
      have hpre_nn : 0 ≤ C_z * (Y / h) := by positivity
      exact (mul_le_mul_of_nonneg_left hlog_le hpre_nn).trans
        (by nlinarith [show 0 ≤ C_z * (Y / h) * Real.log Y by positivity])
    calc ∑ ρ ∈ S_lo, m ρ * ‖(1 : ℂ)‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)
        ≤ ∑ ρ ∈ S_lo, m ρ * ((2 * Y) ^ (2 * B₀) * (2 * Real.log Y)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hpow : (2 * Y) ^ (2 * ρ.re) ≤ (2 * Y) ^ (2 * B₀) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by linarith [hzero ρ (hS_sub (Finset.mem_filter.mp hρ).1)])
          have him_le : |ρ.im| ≤ Y / h := (Finset.mem_filter.mp hρ).2
          have hlog : Real.log (|ρ.im| + 4) ≤ 2 * Real.log Y := by
            have h4_le : |ρ.im| + 4 ≤ Y ^ (2 : ℕ) := by
              have : Y / h ≤ Y := div_le_self hY_pos.le hh1
              have h68 : 68 ≤ Y := by linarith
              nlinarith
            exact (Real.log_le_log (by positivity) h4_le).trans_eq
              (by rw [Real.log_pow]; push_cast; ring)
          rw [norm_one, one_pow, mul_one]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hlog
            (Real.log_nonneg (by linarith [abs_nonneg ρ.im])) (by positivity)).trans_eq (by ring)
      _ = (∑ ρ ∈ S_lo, m ρ) * ((2 * Y) ^ (2 * B₀) * (2 * Real.log Y)) := by rw [← Finset.sum_mul]
      _ ≤ (2 * C_z * (Y / h) * Real.log Y) * ((2 * Y) ^ (2 * B₀) * (2 * Real.log Y)) :=
          mul_le_mul_of_nonneg_right hcnt_lo (by positivity)
      _ = _ := by ring
  have hG_lo_cont : ContinuousOn (fun r : ℝ ↦ ‖∑ ρ ∈ S_lo, mc ρ * (1 : ℂ) * (r : ℂ) ^ ρ‖ ^ 2)
      (Set.Ioi 0) := (continuousOn_finset_sum' S_lo _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))).norm.pow 2
  have hpart1 : ∫ r in (Y / 4)..(Y / 2), ‖H_lo r‖ ^ 2 ≤
      (16 / Y ^ 2) * (C_i * (Y / 2) *
        (4 * C_z * (Y / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (a := Y / 4) (b := Y / 2) (by linarith)
      ((hH_lo_cont.norm.mono (fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr; simp only [Set.mem_Ioi]; linarith [hr.1])).pow
        2).intervalIntegrable
      ((hG_lo_cont.mono (fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr
        simp only [Set.mem_Ioi]; linarith [hr.1])).const_mul (16 / Y ^ 2)).intervalIntegrable
      (fun r hr ↦ hrew_1 r hr.1)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsum_h : ∑ ρ ∈ S_lo, m ρ * ‖(1 : ℂ)‖ ^ 2 * (2 * (Y / 2)) ^ (2 * ρ.re) *
        Real.log (|ρ.im| + 4) ≤ 4 * C_z * (Y / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 :=
      (Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
          (by linarith [(RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl
            (Finset.mem_filter.mp hρ).1).1])) (by positivity))
        (Real.log_nonneg (by linarith [abs_nonneg ρ.im]))).trans hsum_lo
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left hsum_h (by positivity))) (by positivity))
  have hpart2 : ∫ r in (Y / 2)..(2 * Y), ‖H_lo r‖ ^ 2 ≤
      (16 / Y ^ 2) * (C_i * Y *
        (4 * C_z * (Y / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (a := Y / 2) (b := 2 * Y) (by linarith)
      ((hH_lo_cont.norm.mono (fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr; simp only [Set.mem_Ioi]; linarith [hr.1])).pow
        2).intervalIntegrable
      ((hG_lo_cont.mono (fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr
        simp only [Set.mem_Ioi]; linarith [hr.1])).const_mul (16 / Y ^ 2)).intervalIntegrable
      (fun r hr ↦ hrew_1 r (by linarith [hr.1]))
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left hsum_lo (by positivity))) (by positivity))
  simp only [Pi.pow_apply] at hsplit
  rw [← hsplit]
  calc _ ≤ (16 / Y ^ 2) * (C_i * (Y / 2) *
            (4 * C_z * (Y / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)) +
          (16 / Y ^ 2) * (C_i * Y *
            (4 * C_z * (Y / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)) :=
        add_le_add hpart1 hpart2
    _ = 96 * C_i * C_z * (1 / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
        field_simp [hY_pos.ne', show h ≠ 0 by linarith]; ring

private lemma dyadic_hi_triple_sum_le {h Y : ℝ} (g : ℕ → ℝ) (hg : ∀ r : ℕ, 0 ≤ g r)
    (hh1 : 1 ≤ h) (hY_lo : 4 * h + 64 ≤ Y) :
    ∑ k ∈ Finset.Icc ⌊Y / 2⌋₊ ⌊Y⌋₊,
        (g k + (g ⌊(k : ℝ) - h⌋₊ + g (⌊(k : ℝ) - h⌋₊ + 1))) ≤
      3 * ∑ r ∈ Finset.Icc (⌊Y / 2⌋₊ - (⌈h⌉₊ + 1)) ⌊Y⌋₊, g r := by
  set M₁ : ℕ := ⌊Y / 2⌋₊; set M₂ : ℕ := ⌊Y⌋₊; set K_h : ℕ := ⌈h⌉₊ + 1
  have hh_le_Kh : h + 1 ≤ (K_h : ℝ) := by
    dsimp only [K_h]; push_cast; linarith [Nat.le_ceil h]
  have hKh_le : (K_h : ℝ) ≤ h + 2 := by
    dsimp only [K_h]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ h)]
  have hM₁_gt : h ≤ (M₁ : ℝ) := by have := Nat.lt_floor_add_one (Y / 2); linarith
  have hle : K_h ≤ M₁ := by
    have := Nat.lt_floor_add_one (Y / 2); exact_mod_cast (by linarith [hKh_le] : (K_h : ℝ) ≤ M₁)
  have hinj1 : Set.InjOn (fun k : ℕ ↦ ⌊(k : ℝ) - h⌋₊) (Finset.Icc M₁ M₂) :=
    fun k₁ hk₁ k₂ hk₂ heq ↦ by
    dsimp only at heq
    have hk₁_lo : (M₁ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₁).1
    have hk₂_lo : (M₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₂).1
    have h1 := Nat.floor_le (by linarith : 0 ≤ (k₁ : ℝ) - h)
    have h2 := Nat.lt_floor_add_one ((k₁ : ℝ) - h)
    have h3 := Nat.floor_le (by linarith : 0 ≤ (k₂ : ℝ) - h)
    have h4 := Nat.lt_floor_add_one ((k₂ : ℝ) - h)
    rw [heq] at h1 h2
    have : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega
  have hmaps1 : Set.MapsTo (fun k : ℕ ↦ ⌊(k : ℝ) - h⌋₊) (Finset.Icc M₁ M₂)
    (Finset.Icc (M₁ - K_h) M₂) := fun k hk ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢
    have hk_lo : (M₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk_hi : (k : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hk.2
    have h1_sub : ((M₁ - K_h : ℕ) : ℝ) ≤ (k : ℝ) - h := by
      rw [Nat.cast_sub hle]; linarith [hh_le_Kh]
    exact ⟨Nat.le_floor h1_sub, ((Nat.floor_lt (by linarith)).mpr (by linarith [hh1])).le⟩
  have hmaps2 : Set.MapsTo (fun k : ℕ ↦ ⌊(k : ℝ) - h⌋₊ + 1) (Finset.Icc M₁ M₂)
    (Finset.Icc (M₁ - K_h) M₂) := fun k hk ↦ by
    have h1 := Finset.mem_Icc.mp (hmaps1 (Finset.mem_coe.mpr hk)); dsimp only at h1
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢
    have hk_hi : (k : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hk.2
    have hk_lo : (M₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact ⟨by omega, Nat.succ_le_of_lt ((Nat.floor_lt (by linarith)).mpr (by linarith [hh1]))⟩
  have hs0 : ∑ k ∈ Finset.Icc M₁ M₂, g k ≤ ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (Nat.sub_le M₁ K_h) le_rfl) fun r _ _ ↦ hg r
  have hs1 : ∑ k ∈ Finset.Icc M₁ M₂, g ⌊(k : ℝ) - h⌋₊ ≤ ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r := by
    let e : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) - h⌋₊
    calc ∑ k ∈ Finset.Icc M₁ M₂, g (e k)
        = ∑ r ∈ (Finset.Icc M₁ M₂).image e, g r :=
          (Finset.sum_image (fun x hx y hy hxy ↦ hinj1 hx hy hxy)).symm
      _ ≤ ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun k hk ↦ hmaps1 (Finset.mem_coe.mpr hk))
            fun r _ _ ↦ hg r
  have hs2 : ∑ k ∈ Finset.Icc M₁ M₂, g (⌊(k : ℝ) - h⌋₊ + 1) ≤
      ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r := by
    let e : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) - h⌋₊ + 1
    calc ∑ k ∈ Finset.Icc M₁ M₂, g (e k)
        = ∑ r ∈ (Finset.Icc M₁ M₂).image e, g r :=
          (Finset.sum_image (fun x hx y hy hxy ↦ hinj1 hx hy (Nat.succ.inj hxy))).symm
      _ ≤ ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun k hk ↦ hmaps2 (Finset.mem_coe.mpr hk))
            fun r _ _ ↦ hg r
  simp only [Finset.sum_add_distrib]
  calc (∑ k ∈ Finset.Icc M₁ M₂, g k) +
        ((∑ k ∈ Finset.Icc M₁ M₂, g ⌊(k : ℝ) - h⌋₊) +
          (∑ k ∈ Finset.Icc M₁ M₂, g (⌊(k : ℝ) - h⌋₊ + 1)))
      ≤ (∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r) +
        ((∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r) + (∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r)) :=
        add_le_add hs0 (add_le_add hs1 hs2)
    _ = 3 * ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g r := by ring

private lemma dyadic_combine_terms {C_i C_z C_u C_p h Y B₀ S_lo_term S_hi_term S_err_term : ℝ}
    (hC_i : 0 ≤ C_i) (hC_z : 0 ≤ C_z) (hC_u : 0 ≤ C_u)
    (hh : 0 ≤ h) (hY : 1 ≤ Y) (hB₀_hi : B₀ ≤ 1)
    (h1_lo : (16 * h) * S_lo_term ≤
      6144 * C_i * C_z * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)
    (h2_hi : 8 * S_hi_term ≤
      18432 * C_i * C_u * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)
    (h3_err : S_err_term ≤ 600000 * (C_p ^ 2 + 1) * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2) :
    (16 * h) * S_lo_term + 8 * S_hi_term + S_err_term ≤
      (24576 * C_i * C_z + 73728 * C_i * C_u + 2400000 * (C_p ^ 2 + 1)) *
        h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := by
  have h2Y_pow : (2 * Y) ^ (2 * B₀) ≤ 4 * Y ^ (2 * B₀) :=
    (Real.mul_rpow (by norm_num) (by positivity)).trans_le (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * B₀ ≤ (2 : ℝ))).trans_eq
        (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)) (by positivity))
  let P : ℝ := Y ^ (2 * B₀)
  let L : ℝ := (Real.log Y) ^ 2
  have hP_nn : 0 ≤ P := by dsimp only [P]; positivity
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  let K₁ : ℝ := 6144 * C_i * C_z + 18432 * C_i * C_u
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have h12a : (16 * h) * S_lo_term + 8 * S_hi_term ≤ K₁ * h * (2 * Y) ^ (2 * B₀) * L :=
    (add_le_add h1_lo h2_hi).trans_eq (by dsimp only [K₁, L]; ring)
  have h12b : K₁ * h * (2 * Y) ^ (2 * B₀) * L ≤ K₁ * h * (4 * P) * L := by
    dsimp only [P]; gcongr
  have h12 : (16 * h) * S_lo_term + 8 * S_hi_term ≤ 4 * K₁ * h * P * L :=
    (h12a.trans h12b).trans_eq (by ring)
  have h3' : S_err_term ≤ 600000 * (C_p ^ 2 + 1) * h * P * L := h3_err
  have herr_nn : 0 ≤ (C_p ^ 2 + 1) * h * P * L := by positivity
  calc (16 * h) * S_lo_term + 8 * S_hi_term + S_err_term
      ≤ 4 * K₁ * h * P * L + 600000 * (C_p ^ 2 + 1) * h * P * L := add_le_add h12 h3'
    _ ≤ (24576 * C_i * C_z + 73728 * C_i * C_u + 2400000 * (C_p ^ 2 + 1)) * h * P * L := by
        dsimp only [K₁]; linarith [herr_nn]


private lemma dyadic_lo_double_sum_le {h Y : ℝ} (H_lo : ℝ → ℂ)
    (hH_lo_cont : ContinuousOn H_lo (Set.Ioi 0))
    (hh1 : 1 ≤ h) (hY_pos : 0 < Y)
    (hKh_le : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ h + 2)
    (hM₁_sub : Y / 4 ≤ ((⌊Y / 2⌋₊ - (⌈h⌉₊ + 1) : ℕ) : ℝ))
    (hM₁₂ : ⌊Y / 2⌋₊ ≤ ⌊Y⌋₊) :
    ∑ k ∈ Finset.Icc ⌊Y / 2⌋₊ ⌊Y⌋₊,
        ∫ r in ((k : ℝ) - ((⌈h⌉₊ + 1 : ℕ) : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2 ≤
      (4 * h) * ∫ r in (Y / 4)..(2 * Y), ‖H_lo r‖ ^ 2 := by
  set M₁ : ℕ := ⌊Y / 2⌋₊; set M₂ : ℕ := ⌊Y⌋₊; set K_h : ℕ := ⌈h⌉₊ + 1
  have hsub_all : Set.uIcc (Y / 4) (2 * Y) ⊆ Set.Ioi 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le (by linarith : Y / 4 ≤ 2 * Y)] at hr
    simp only [Set.mem_Ioi]; linarith [hr.1, hY_pos]
  have hstep_sum : ∀ k ∈ Finset.Icc M₁ M₂,
      ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc (k - K_h) k, ∫ r in (j : ℝ)..((j : ℝ) + 1), ‖H_lo r‖ ^ 2 := by
    intro k hk
    have hmk : Y / 4 ≤ ((k - K_h : ℕ) : ℝ) := hM₁_sub.trans
      (by exact_mod_cast Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).1 K_h)
    have hle_k : K_h ≤ k := by
      by_contra hlt; push Not at hlt; rw [Nat.sub_eq_zero_of_le hlt.le] at hmk
      simp at hmk; linarith
    have h1 := sum_Icc_unit_intervalIntegral (f := fun r ↦ ‖H_lo r‖ ^ 2)
      (M₁ := k - K_h) (M₂ := k) (Nat.sub_le k K_h)
      fun j hj ↦ ((hH_lo_cont.norm.mono fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr
        have hjk : ((k - K_h : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        simp only [Set.mem_Ioi]; linarith [hr.1, hY_pos]).pow 2).intervalIntegrable
    rw [Nat.cast_sub hle_k] at h1; linarith
  have hswap_sum : ∑ k ∈ Finset.Icc M₁ M₂,
      ∑ j ∈ Finset.Icc (k - K_h) k, ∫ r in (j : ℝ)..((j : ℝ) + 1), ‖H_lo r‖ ^ 2 ≤
      ((K_h : ℝ) + 1) * ∑ j ∈ Finset.Icc (M₁ - K_h) M₂, ∫ r in (j : ℝ)..((j : ℝ) + 1),
        ‖H_lo r‖ ^ 2 := by
    let f : ℕ → ℝ := fun j ↦ ∫ r in (j : ℝ)..((j : ℝ) + 1), ‖H_lo r‖ ^ 2
    have hrew' : ∑ k ∈ Finset.Icc M₁ M₂, ∑ j ∈ Finset.Icc (k - K_h) k, f j =
        ∑ j ∈ Finset.Icc (M₁ - K_h) M₂,
          (((Finset.Icc M₁ M₂).filter (fun k ↦ k - K_h ≤ j ∧ j ≤ k)).card : ℝ) * f j := by
      calc ∑ k ∈ Finset.Icc M₁ M₂, ∑ j ∈ Finset.Icc (k - K_h) k, f j
          = ∑ k ∈ Finset.Icc M₁ M₂, ∑ j ∈ Finset.Icc (M₁ - K_h) M₂,
              (if k - K_h ≤ j ∧ j ≤ k then f j else 0) := Finset.sum_congr rfl fun k hk ↦ by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
              have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega
        _ = ∑ j ∈ Finset.Icc (M₁ - K_h) M₂, ∑ k ∈ Finset.Icc M₁ M₂,
              (if k - K_h ≤ j ∧ j ≤ k then f j else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
    exact_mod_cast (Finset.card_le_card (t := Finset.Icc j (j + K_h)) fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega).trans
      (by rw [Nat.card_Icc]; omega)
  have hadj_all : ∑ j ∈ Finset.Icc (M₁ - K_h) M₂, ∫ r in (j : ℝ)..((j : ℝ) + 1), ‖H_lo r‖ ^ 2 ≤
      ∫ r in (Y / 4)..(2 * Y), ‖H_lo r‖ ^ 2 := by
    rw [sum_Icc_unit_intervalIntegral (f := fun r ↦ ‖H_lo r‖ ^ 2)
      (Nat.sub_le_of_le_add (hM₁₂.trans (Nat.le_add_right _ _))) fun j hj ↦
        ((hH_lo_cont.norm.mono fun r hr ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hr
          have : Y / 4 ≤ (j : ℝ) := hM₁_sub.trans (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
          simp only [Set.mem_Ioi]; linarith [hr.1, hY_pos]).pow 2).intervalIntegrable]
    have hsub_M₂ : ((M₁ - K_h : ℕ) : ℝ) ≤ M₂ := by exact_mod_cast (Nat.sub_le M₁ K_h).trans hM₁₂
    have hM₂_le : (M₂ : ℝ) ≤ Y := Nat.floor_le (by linarith only [hY_pos])
    have hY_ge6 : 6 ≤ Y := by
      have hpos_sub : 0 < M₁ - K_h := by
        by_contra! hle
        have h0 : M₁ - K_h = 0 := by omega
        have hle0 : Y / 4 ≤ 0 := by simpa [h0] using hM₁_sub
        linarith only [hle0, hY_pos]
      have hKh2 : 2 ≤ K_h := by
        dsimp only [K_h]
        have h1 : (1 : ℝ) ≤ (⌈h⌉₊ : ℝ) := hh1.trans (Nat.le_ceil h)
        have h1' : 1 ≤ ⌈h⌉₊ := by exact_mod_cast h1
        omega
      have hM1_3 : (3 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 3 ≤ M₁)
      have hM1_Y2 : (M₁ : ℝ) ≤ Y / 2 := Nat.floor_le (by linarith only [hY_pos])
      linarith only [hM1_3, hM1_Y2]
    exact intervalIntegral.integral_mono_interval hM₁_sub (by linarith only [hsub_M₂])
      (by linarith only [hM₂_le, hY_ge6])
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hH_lo_cont.norm.mono hsub_all).pow 2).intervalIntegrable
  calc ∑ k ∈ Finset.Icc M₁ M₂, ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc M₁ M₂, ∑ j ∈ Finset.Icc (k - K_h) k, ∫ r in (j : ℝ)..((j : ℝ) + 1),
        ‖H_lo r‖ ^ 2 := Finset.sum_le_sum hstep_sum
    _ ≤ ((K_h : ℝ) + 1) * ∑ j ∈ Finset.Icc (M₁ - K_h) M₂, ∫ r in (j : ℝ)..((j : ℝ) + 1),
      ‖H_lo r‖ ^ 2 := hswap_sum
    _ ≤ (4 * h) * ∫ r in (Y / 4)..(2 * Y), ‖H_lo r‖ ^ 2 := mul_le_mul (by linarith) hadj_all
          (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
            sq_nonneg _) (by positivity)

private lemma dyadic_subinterval_integral_le {x h Y a b : ℝ}
    (ha : Y / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    (hM₁₂ : ⌊Y / 2⌋₊ ≤ ⌊Y⌋₊)
    {f : ℕ → ℝ} (hstep : ∀ k ∈ Finset.Icc ⌊Y / 2⌋₊ ⌊Y⌋₊,
      ∫ t in (k : ℝ)..((k : ℝ) + 1), (shortIntervalCenteredSum x h t) ^ 2 ≤ f k) :
    ∫ t in a..b, (shortIntervalCenteredSum x h t) ^ 2 ≤ ∑ k ∈ Finset.Icc ⌊Y / 2⌋₊ ⌊Y⌋₊, f k := by
  set M₁ : ℕ := ⌊Y / 2⌋₊; set M₂ : ℕ := ⌊Y⌋₊
  have ha_ge_M₁ : (M₁ : ℝ) ≤ a := (Nat.floor_le (by linarith)).trans ha
  have hb_le_M₂1 : b ≤ (M₂ : ℝ) + 1 := hb.trans (Nat.lt_floor_add_one Y).le
  calc ∫ t in a..b, (shortIntervalCenteredSum x h t) ^ 2
      ≤ ∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), (shortIntervalCenteredSum x h t) ^ 2 :=
        intervalIntegral.integral_mono_interval ha_ge_M₁ hab hb_le_M₂1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (intervalIntegrable_shortIntervalCenteredSum_sq x h (M₁ : ℝ) ((M₂ : ℝ) + 1))
    _ = ∑ k ∈ Finset.Icc M₁ M₂, ∫ t in (k : ℝ)..((k : ℝ) + 1),
          (shortIntervalCenteredSum x h t) ^ 2 :=
        (sum_Icc_unit_intervalIntegral hM₁₂ fun k _ ↦
          intervalIntegrable_shortIntervalCenteredSum_sq x h (k : ℝ) ((k : ℝ) + 1)).symm
    _ ≤ ∑ k ∈ Finset.Icc M₁ M₂, f k := Finset.sum_le_sum hstep

lemma exists_integral_shortIntervalCenteredSum_dyadic_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {x h Y a b B₀ : ℝ},
      1 ≤ h → 4 * h + 64 ≤ Y → Y ≤ x → Y / 2 ≤ a → a ≤ b → b ≤ Y → 1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (Y ^ 2), ρ.re ≤ B₀) →
      ∫ t in a..b, (shortIntervalCenteredSum x h t) ^ 2 ≤
        C * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := by
  classical
  obtain ⟨C_p, hC_p, hexp⟩ := exists_psi_truncated_explicit_formula_interval
  obtain ⟨C_z, hC_z, hcnt⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  obtain ⟨C_u, hC_u, hunit⟩ := exists_sum_zetaZeroOrder_floor_im_le
  obtain ⟨C_i, hC_i, hint_c⟩ := exists_integral_norm_cpow_zero_sum_le
  refine ⟨24576 * C_i * C_z + 73728 * C_i * C_u +
    2400000 * (C_p ^ 2 + 1), by positivity,
    fun {x h Y a b B₀} hh1 hY_lo hYx ha hab hb hB₀_lo hB₀_hi hzero ↦ ?_⟩
  set M₁ : ℕ := ⌊Y / 2⌋₊; set M₂ : ℕ := ⌊Y⌋₊; set K_h : ℕ := ⌈h⌉₊ + 1
  have hY_pos : 0 < Y := by linarith
  have hM₁_ge : 34 ≤ M₁ := Nat.le_floor (by linarith)
  have hM₁₂ : M₁ ≤ M₂ := Nat.floor_mono (by linarith)
  have hKh_le : (K_h : ℝ) ≤ h + 2 := by
    dsimp only [K_h]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ h)]
  have hM₁_sub : Y / 4 ≤ ((M₁ - K_h : ℕ) : ℝ) := by
    have h1 : Y / 2 - 1 ≤ (M₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Y / 2)]
    have hle : K_h ≤ M₁ := by exact_mod_cast (by linarith : (K_h : ℝ) ≤ (M₁ : ℝ))
    rw [Nat.cast_sub hle]; linarith
  have hlogY_ge : 3 ≤ Real.log Y := by
    have h27 : Real.exp 3 ≤ Y := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 3).symm.trans_le (Real.log_le_log (Real.exp_pos 3) h27)
  have hlogY4 : Real.log (Y + 6) ≤ 2 * Real.log Y := by
    have hy6 : Y + 6 ≤ Y ^ (2 : ℕ) := by nlinarith [sq_nonneg Y]
    exact (Real.log_le_log (by linarith) hy6).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  set T : ℝ := (Y / 4) * Real.log Y
  have hT_ge2 : 2 ≤ T := by dsimp only [T]; nlinarith
  obtain ⟨T', hT'lo, hT'hi, hT'⟩ := hexp T hT_ge2
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set S_lo : Finset ℂ := S.filter (fun ρ ↦ |ρ.im| ≤ Y / h)
  set S_hi : Finset ℂ := S.filter (fun ρ ↦ ¬ |ρ.im| ≤ Y / h)
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  have hT'_le_Ylog2 : T' ≤ Y * (Real.log Y) ^ 2 := by
    dsimp only [T] at hT'hi; nlinarith
  have hT'_le_Y2 : T' ≤ Y ^ 2 := by
    have h1 : Real.log Y ≤ Y / 4 := by
      have hexp' : Real.log Y ≤ 2 * Y ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hY_pos] at h; linarith
      have hsq' : (2 * Y ^ (1 / 2 : ℝ)) ^ 2 ≤ (Y / 4) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hY_pos.le]
        norm_num
        have : (68 : ℝ) ≤ Y := by linarith
        nlinarith
      exact hexp'.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith) hsq')
    dsimp only [T] at hT'hi; nlinarith [show (0 : ℝ) ≤ Y by linarith]
  let H_lo : ℝ → ℂ := fun r ↦ ∑ ρ ∈ S_lo, mc ρ * (r : ℂ) ^ (ρ - 1)
  have hH_lo_cont : ContinuousOn H_lo (Set.Ioi 0) :=
    continuousOn_finset_sum' S_lo _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have hH_lo_int : ∫ r in (Y / 4)..(2 * Y), ‖H_lo r‖ ^ 2 ≤
      96 * C_i * C_z * (1 / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 :=
    dyadic_H_lo_integral_le hC_z hC_i hh1 hY_lo hlogY_ge hT'_le_Y2 hzero hcnt hint_c
  let G_hi : ℝ → ℂ := fun u ↦ ∑ ρ ∈ S_hi, mc ρ * (1 / ρ) * (u : ℂ) ^ ρ
  have hG_hi_cont : ContinuousOn G_hi (Set.Ioi 0) :=
    continuousOn_finset_sum' S_hi _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  let g_hi : ℕ → ℝ := fun r ↦ ∫ u in (r : ℝ)..((r : ℝ) + 1), ‖G_hi u‖ ^ 2
  have hinv_tail := dyadic_inv_im_sq_tail_le hC_u hh1 hY_lo hlogY_ge hT'_le_Ylog2 hunit
  have hG_hi_int : ∫ u in (Y / 4)..(2 * Y), ‖G_hi u‖ ^ 2 ≤
      768 * C_i * C_u * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 :=
    dyadic_G_hi_integral_le hC_u hC_i hh1 hY_lo hlogY_ge hT'_le_Ylog2
      hzero hinv_tail hint_c
  have hG_hi_sum : ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g_hi r ≤
      768 * C_i * C_u * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
    have hM₁_sub_M₂ : M₁ - K_h ≤ M₂ := (Nat.sub_le M₁ K_h).trans hM₁₂
    have hsub_all : Set.uIcc (Y / 4) (2 * Y) ⊆ Set.Ioi 0 := fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith : Y / 4 ≤ 2 * Y)] at hr
      simp only [Set.mem_Ioi]; linarith [hr.1, hY_pos]
    have hsum_eq : ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g_hi r =
        ∫ u in ((M₁ - K_h : ℕ) : ℝ)..((M₂ : ℝ) + 1), ‖G_hi u‖ ^ 2 :=
      sum_Icc_unit_intervalIntegral hM₁_sub_M₂ fun j hj ↦
        ((hG_hi_cont.norm.mono fun r hr ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hr
          have : Y / 4 ≤ (j : ℝ) := hM₁_sub.trans (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
          simp only [Set.mem_Ioi]; linarith [hr.1, hY_pos]).pow 2).intervalIntegrable
    have hsub_M₂ : ((M₁ - K_h : ℕ) : ℝ) ≤ (M₂ : ℝ) + 1 := by
      exact_mod_cast hM₁_sub_M₂.trans (Nat.le_succ M₂)
    have hM₂_le_2Y : (M₂ : ℝ) + 1 ≤ 2 * Y := by
      have : (M₂ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
      linarith
    rw [hsum_eq]
    exact (intervalIntegral.integral_mono_interval hM₁_sub hsub_M₂ hM₂_le_2Y
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hG_hi_cont.norm.mono hsub_all).pow 2).intervalIntegrable).trans hG_hi_int
  have hunit_step : ∀ k ∈ Finset.Icc M₁ M₂,
      ∫ t in (k : ℝ)..((k : ℝ) + 1), (shortIntervalCenteredSum x h t) ^ 2 ≤
        (16 * h) * (∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2) +
          8 * g_hi k + 8 * (g_hi ⌊(k : ℝ) - h⌋₊ + g_hi (⌊(k : ℝ) - h⌋₊ + 1)) +
          600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2 := fun _ hk ↦
    dyadic_unit_interval_bound hC_p hh1 hY_lo hYx hlogY_ge hlogY4 hT' hk
  have hh_pos : 0 < h := by linarith
  have hlo_double := dyadic_lo_double_sum_le H_lo hH_lo_cont hh1 hY_pos hKh_le hM₁_sub hM₁₂
  have hhi_triple := dyadic_hi_triple_sum_le g_hi
    (fun r ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _) hh1 hY_lo
  have hcard_le : ((Finset.Icc M₁ M₂).card : ℝ) ≤ Y := by
    rw [Nat.card_Icc]; exact (by exact_mod_cast (by omega : M₂ + 1 - M₁ ≤ M₂) :
      ((M₂ + 1 - M₁ : ℕ) : ℝ) ≤ M₂).trans (Nat.floor_le (by linarith))
  have hY_le_hYB : Y ≤ h * Y ^ (2 * B₀) := by
    have h1 : Y ≤ Y ^ (2 * B₀) := (Real.rpow_one Y).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    nlinarith [show 0 ≤ Y ^ (2 * B₀) by positivity]
  set S_lo_term : ℝ :=
    ∑ k ∈ Finset.Icc M₁ M₂, ∫ r in ((k : ℝ) - (K_h : ℝ))..((k : ℝ) + 1), ‖H_lo r‖ ^ 2
  set S_hi_term : ℝ :=
    (∑ k ∈ Finset.Icc M₁ M₂, g_hi k) +
      ((∑ k ∈ Finset.Icc M₁ M₂, g_hi ⌊(k : ℝ) - h⌋₊) +
        (∑ k ∈ Finset.Icc M₁ M₂, g_hi (⌊(k : ℝ) - h⌋₊ + 1)))
  set S_err_term : ℝ :=
    ((Finset.Icc M₁ M₂).card : ℝ) * (600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2)
  have h1_lo : (16 * h) * S_lo_term ≤
      6144 * C_i * C_z * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
    have h1 : (16 * h) * S_lo_term ≤
        (16 * h) * ((4 * h) *
          (96 * C_i * C_z * (1 / h) * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (hlo_double.trans (mul_le_mul_of_nonneg_left hH_lo_int (by positivity))) (by positivity)
    have hh_inv : h * (1 / h) = 1 := mul_one_div_cancel (show h ≠ 0 by linarith)
    have h2 : (16 * h) * ((4 * h) * (96 * C_i * C_z * (1 / h) * (2 * Y) ^ (2 * B₀) *
          (Real.log Y) ^ 2)) =
        6144 * C_i * C_z * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
      calc _ = 6144 * C_i * C_z * (h * (1 / h)) * h * (2 * Y) ^ (2 * B₀) *
            (Real.log Y) ^ 2 := by ring
        _ = _ := by rw [hh_inv]; ring
    exact h1.trans h2.le
  have h2_hi : 8 * S_hi_term ≤
      18432 * C_i * C_u * h * (2 * Y) ^ (2 * B₀) * (Real.log Y) ^ 2 := by
    have hhi_sum : S_hi_term ≤ 3 * ∑ r ∈ Finset.Icc (M₁ - K_h) M₂, g_hi r := by
      dsimp only [S_hi_term]
      simpa only [Finset.sum_add_distrib] using hhi_triple
    have hhi2 := hhi_sum.trans (mul_le_mul_of_nonneg_left hG_hi_sum (by norm_num))
    exact (mul_le_mul_of_nonneg_left hhi2 (by norm_num)).trans_eq (by ring)
  have h3_err : S_err_term ≤ 600000 * (C_p ^ 2 + 1) * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := by
    have h1 : S_err_term ≤ Y * (600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have h2 : Y * (600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2) ≤
        h * Y ^ (2 * B₀) * (600000 * (C_p ^ 2 + 1) * (Real.log Y) ^ 2) :=
      mul_le_mul_of_nonneg_right hY_le_hYB (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have hsum_int : ∫ t in a..b, (shortIntervalCenteredSum x h t) ^ 2 ≤
      (16 * h) * S_lo_term + 8 * S_hi_term + S_err_term := by
    have hsub := dyadic_subinterval_integral_le ha hab hb hM₁₂ hunit_step
    refine hsub.trans_eq ?_
    dsimp only [S_lo_term, S_hi_term, S_err_term]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  exact hsum_int.trans (dyadic_combine_terms hC_i.le hC_z.le hC_u.le hh_pos.le
    (by linarith) hB₀_hi h1_lo h2_hi h3_err)

end Papers.arxiv_2409_13368
