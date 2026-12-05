module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.ModifiedFejerDefs

import Papers.arxiv_2410_17681.KernelDirichletBounds
import Papers.arxiv_2410_17681.BesselRemainder
import Papers.arxiv_2410_17681.BesselZeros
import Mathlib.Analysis.PSeries

/-!
# Uniform Lower and `L^1` Bounds for Weighted Modified Bessel--Fejér Kernels

Formalization of Lemma 3.3 (`\label{lem:xFbounds}`, `wdthm.tex` lines 32--36) and the uniform
weighted `L^1` bound (`wdthm.tex` lines 60--98) of Acosta Babb, *A partial converse to the
Riemann--Lebesgue lemma for Bessel--Fourier series of order zero* (`arXiv:2410.17681v1`), proved
under standard Lean axioms.

## Main declarations (`Papers.arxiv_2410_17681`)

* `exists_le_rpow_mul_besselFejerKernel`:
  uniform lower bound `-C ≤ x ^ (α + 1) * besselFejerKernel α M x` for
  `0 ≤ α < 1 / 2`, `M : ℕ`, and `x ∈ [0, 1]`.
* `exists_integral_abs_rpow_mul_besselFejerKernel_le`:
  uniform weighted `L^1` bound `∫ x in 0..1, |x ^ (α + 1) * besselFejerKernel α M x| ≤ C` for
  `0 ≤ α < 1 / 2` and all `M : ℕ`.

## Source correspondence

* `wdthm.tex`:
  - Lines 32--36 (`\label{lem:xFbounds}`, Lemma 3.3): `exists_le_rpow_mul_besselFejerKernel`.
  - Lines 60--98 (`\label{eqn:intxKM}`--`\label{eqn:int1jmRalpha}`):
    `exists_integral_abs_rpow_mul_besselFejerKernel_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### Lemma 3.3: uniform lower bound on `x^{α+1} K_M^α(x)` -/

/-- Uniform lower bound on `x ^ (α + 1) * K_M^α(x)` (`\label{lem:xFbounds}`, Lemma 3.3): for
`0 ≤ α < 1 / 2`, there exists `C > 0` such that `-C ≤ x ^ (α + 1) * besselFejerKernel α M x`
for all `M : ℕ` and `x ∈ [0, 1]`. -/
theorem exists_le_rpow_mul_besselFejerKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      -C ≤ x ^ (α + 1) * besselFejerKernel α M x := by
  obtain ⟨C, hC, hS⟩ := exists_le_rpow_mul_besselDirichletSum hα0 hα1
  refine ⟨C, hC, fun M x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [besselFejerKernel_zero, mul_one]
    linarith [rpow_nonneg hx.1 (α + 1)]
  · rw [besselFejerKernel_eq_avg_besselDirichletSum α hM x,
      ← mul_assoc, mul_comm (x ^ (α + 1)), mul_assoc, Finset.mul_sum]
    have hsum : -((M : ℝ) * C) ≤
        ∑ m ∈ Finset.Icc 1 M, x ^ (α + 1) * besselDirichletSum α m x := by
      have hconst : ∑ _m ∈ Finset.Icc 1 M, (-C) = -((M : ℝ) * C) := by
        rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]; ring
      rw [← hconst]
      exact Finset.sum_le_sum fun m _ ↦ hS m x hx
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hfrac : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hM1]; linarith
    calc -C ≤ -((M : ℝ) / ((M : ℝ) + 1) * C) := by nlinarith
      _ = (1 / ((M : ℝ) + 1)) * (-((M : ℝ) * C)) := by ring
      _ ≤ (1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, x ^ (α + 1) * besselDirichletSum α m x :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ### Integration-by-parts estimates for `J_0` moments -/

private lemma abs_integral_rpow_sin_le {α c : ℝ} (hα1 : α < 1 / 2) (hc : 1 ≤ c) :
    |∫ y in (1 : ℝ)..c, y ^ (α - 1 / 2) * sin (y - π / 4)| ≤ 3 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let u : ℝ → ℝ := fun y ↦ y ^ (α - 1 / 2)
  let u' : ℝ → ℝ := fun y ↦ (α - 1 / 2) * y ^ (α - 3 / 2)
  let v : ℝ → ℝ := fun y ↦ -cos (y - π / 4)
  let v' : ℝ → ℝ := fun y ↦ sin (y - π / 4)
  have hu_deriv : ∀ y ∈ Set.uIcc 1 c, HasDerivAt u (u' y) y := fun y hy ↦ by
    rw [Set.uIcc_of_le hc] at hy
    convert hasDerivAt_rpow_const (p := α - 1 / 2)
      (Or.inl (zero_lt_one.trans_le hy.1).ne') using 2; ring_nf
  have hv_deriv : ∀ y ∈ Set.uIcc 1 c, HasDerivAt v (v' y) y := fun y _ ↦ by
    have h := (hasDerivAt_cos (y - π / 4)).neg.comp y ((hasDerivAt_id' y).sub_const (π / 4))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [v']; ring
  have hu'_int : IntervalIntegrable u' volume 1 c :=
    (continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
      Or.inl (zero_lt_one.trans_le hy.1).ne')).intervalIntegrable_of_Icc hc
  have hv'_int : IntervalIntegrable v' volume 1 c :=
    (by fun_prop : Continuous v').intervalIntegrable 1 c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have h1 : |u c * v c| ≤ 1 := by
    dsimp only [u, v]
    rw [abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg hc0.le _)]
    exact (mul_le_mul (rpow_le_one_of_one_le_of_nonpos hc (by linarith)) (abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : |u 1 * v 1| ≤ 1 := by
    dsimp only [u, v]; rw [one_rpow, one_mul, abs_neg]; exact abs_cos_le_one _
  have h3 : |∫ y in (1 : ℝ)..c, u' y * v y| ≤ 1 := by
    have hmeas : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 - α) * y ^ (α - 3 / 2)) volume 1 c :=
      (continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
        Or.inl (zero_lt_one.trans_le hy.1).ne')).intervalIntegrable_of_Icc hc
    have hcont_abs : ContinuousOn (fun y : ℝ ↦ |u' y * v y|) (Set.Icc 1 c) :=
      ((continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
        Or.inl (zero_lt_one.trans_le hy.1).ne')).mul (by fun_prop)).abs
    have hle_int : |∫ y in (1 : ℝ)..c, u' y * v y| ≤
        ∫ y in (1 : ℝ)..c, (1 / 2 - α) * y ^ (α - 3 / 2) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hc).trans
        (intervalIntegral.integral_mono_on hc (hcont_abs.intervalIntegrable_of_Icc hc)
          hmeas fun y hy ↦ ?_)
      have hy0 : 0 < y := zero_lt_one.trans_le hy.1
      dsimp only [u', v]
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg hy0.le _),
        abs_of_neg (by linarith : α - 1 / 2 < 0), neg_sub]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith) (rpow_nonneg hy0.le _))
        (abs_cos_le_one _)
    have hrpow_eval : ∫ y in (1 : ℝ)..c, (1 / 2 - α) * y ^ (α - 3 / 2) =
        1 - c ^ (α - 1 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr
        ⟨by linarith, fun h0 ↦ by rw [Set.uIcc_of_le hc] at h0; linarith [h0.1]⟩)]
      have hexp : α - 3 / 2 + 1 = α - 1 / 2 := by ring
      have hne : α - 1 / 2 ≠ 0 := by linarith
      rw [hexp, one_rpow, show (1 / 2 - α : ℝ) = -(α - 1 / 2) by ring, neg_mul,
        mul_div_cancel₀ _ hne, neg_sub]
    rw [hrpow_eval] at hle_int
    linarith [rpow_nonneg hc0.le (α - 1 / 2)]
  have hsub_eq : ∫ y in (1 : ℝ)..c, u y * v' y =
      u c * v c - u 1 * v 1 - ∫ y in (1 : ℝ)..c, u' y * v y := by linarith
  rw [show (∫ y in (1 : ℝ)..c, y ^ (α - 1 / 2) * sin (y - π / 4)) =
      ∫ y in (1 : ℝ)..c, u y * v' y from rfl, hsub_eq]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) h3)).trans (by linarith)

private lemma abs_integral_rpow_cos_pos_le {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hc : 1 ≤ c) :
    |∫ y in (1 : ℝ)..c, y ^ (α + 1 / 2) * cos (y - π / 4)| ≤
      (3 * α + 7 / 2) * c ^ (α + 1 / 2) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hc_ge1 : 1 ≤ c ^ (α + 1 / 2) := one_le_rpow hc (by positivity)
  let u : ℝ → ℝ := fun y ↦ y ^ (α + 1 / 2)
  let u' : ℝ → ℝ := fun y ↦ (α + 1 / 2) * y ^ (α - 1 / 2)
  let v : ℝ → ℝ := fun y ↦ sin (y - π / 4)
  let v' : ℝ → ℝ := fun y ↦ cos (y - π / 4)
  have hu_deriv : ∀ y ∈ Set.uIcc 1 c, HasDerivAt u (u' y) y := fun y hy ↦ by
    rw [Set.uIcc_of_le hc] at hy
    convert hasDerivAt_rpow_const (p := α + 1 / 2)
      (Or.inl (zero_lt_one.trans_le hy.1).ne') using 2; ring_nf
  have hv_deriv : ∀ y ∈ Set.uIcc 1 c, HasDerivAt v (v' y) y := fun y _ ↦ by
    have h := (hasDerivAt_sin (y - π / 4)).comp y ((hasDerivAt_id' y).sub_const (π / 4))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  have hu'_int : IntervalIntegrable u' volume 1 c :=
    (continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
      Or.inl (zero_lt_one.trans_le hy.1).ne')).intervalIntegrable_of_Icc hc
  have hv'_int : IntervalIntegrable v' volume 1 c :=
    (by fun_prop : Continuous v').intervalIntegrable 1 c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have h1 : |u c * v c| ≤ c ^ (α + 1 / 2) := by
    dsimp only [u, v]
    rw [abs_mul, abs_of_nonneg (rpow_nonneg hc0.le _)]
    exact mul_le_of_le_one_right (rpow_nonneg hc0.le _) (abs_sin_le_one _)
  have h2 : |u 1 * v 1| ≤ c ^ (α + 1 / 2) := by
    dsimp only [u, v]; rw [one_rpow, one_mul]
    exact (abs_sin_le_one _).trans hc_ge1
  have h3 : |∫ y in (1 : ℝ)..c, u' y * v y| ≤ (3 * α + 3 / 2) * c ^ (α + 1 / 2) := by
    have hmul_eq : ∫ y in (1 : ℝ)..c, u' y * v y =
        (α + 1 / 2) * ∫ y in (1 : ℝ)..c, y ^ (α - 1 / 2) * sin (y - π / 4) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u', v]; ring
    rw [hmul_eq, abs_mul, abs_of_pos (by positivity : 0 < α + 1 / 2)]
    have hsin_bd := abs_integral_rpow_sin_le hα1 hc
    nlinarith [show 0 < α + 1 / 2 by positivity]
  have hsub_eq : ∫ y in (1 : ℝ)..c, u y * v' y =
      u c * v c - u 1 * v 1 - ∫ y in (1 : ℝ)..c, u' y * v y := by linarith
  rw [show (∫ y in (1 : ℝ)..c, y ^ (α + 1 / 2) * cos (y - π / 4)) =
      ∫ y in (1 : ℝ)..c, u y * v' y from rfl, hsub_eq]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) h3)).trans (by linarith)

private lemma exists_abs_integral_rpow_mul_besselJ_zero_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ B > 0, ∀ c : ℝ, 1 ≤ c →
      |∫ y in (0 : ℝ)..c, y ^ (α + 1) * besselJ 0 y| ≤ B * c ^ (α + 1 / 2) := by
  obtain ⟨C_r, hC_r, hrem_bd⟩ := exists_abs_besselJRemainder0_le_rpow
  have hJ0_cont : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hJ0_bd : ∀ y : ℝ, |besselJ 0 y| ≤ 1 := fun y ↦ by
    simpa using abs_besselJ_natCast_le_one 0 y
  refine ⟨1 + √(2 / π) * (3 * α + 7 / 2) + C_r / (α + 1 / 2), by positivity, fun c hc ↦ ?_⟩
  have hc_ge1 : 1 ≤ c ^ (α + 1 / 2) := one_le_rpow hc (by positivity)
  have h01_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (α + 1) * besselJ 0 y) volume 0 1 :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      hJ0_cont).intervalIntegrable 0 1
  have h1c_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (α + 1) * besselJ 0 y) volume 1 c :=
    ((continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
      Or.inl (zero_lt_one.trans_le hy.1).ne').mul
      hJ0_cont.continuousOn).intervalIntegrable_of_Icc hc
  rw [← intervalIntegral.integral_add_adjacent_intervals h01_int h1c_int]
  have hpart1 : |∫ y in (0 : ℝ)..1, y ^ (α + 1) * besselJ 0 y| ≤ c ^ (α + 1 / 2) := by
    have hle := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one h01_int.abs
        (intervalIntegrable_const (c := (1 : ℝ))) fun y hy ↦ ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
      exact hle.trans hc_ge1
    · rw [abs_mul, abs_of_nonneg (rpow_nonneg hy.1 _)]
      exact (mul_le_of_le_one_right (rpow_nonneg hy.1 _) (hJ0_bd y)).trans
        (rpow_le_one hy.1 hy.2 (by positivity))
  let g1 : ℝ → ℝ := fun y ↦ √(2 / π) * (y ^ (α + 1 / 2) * cos (y - π / 4))
  let g2 : ℝ → ℝ := fun y ↦ y ^ (α + 1) * besselJRemainder0 y
  have hg1_int : IntervalIntegrable g1 volume 1 c :=
    (continuousOn_const.mul ((continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
      Or.inl (zero_lt_one.trans_le hy.1).ne').mul (by fun_prop))).intervalIntegrable_of_Icc hc
  have hg2_int : IntervalIntegrable g2 volume 1 c := by
    have hrem_cont : ContinuousOn besselJRemainder0 (Set.Icc 1 c) :=
      (hJ0_cont.continuousOn.sub ((continuousOn_const.mul
        (by fun_prop : Continuous fun y : ℝ ↦ cos (y - π / 4)).continuousOn).div
        continuous_sqrt.continuousOn
        fun y (hy : y ∈ Set.Icc 1 c) ↦ (sqrt_pos.mpr (zero_lt_one.trans_le hy.1)).ne')).congr
        fun y _ ↦ besselJRemainder0_def y
    exact ((continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
      Or.inl (zero_lt_one.trans_le hy.1).ne').mul hrem_cont).intervalIntegrable_of_Icc hc
  have hsplit : ∫ y in (1 : ℝ)..c, y ^ (α + 1) * besselJ 0 y =
      (∫ y in (1 : ℝ)..c, g1 y) + ∫ y in (1 : ℝ)..c, g2 y := by
    rw [← intervalIntegral.integral_add hg1_int hg2_int]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hc] at hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy.1
    have hpow : y ^ (α + 1) / √y = y ^ (α + 1 / 2) := by
      rw [div_eq_mul_inv, sqrt_eq_rpow, ← rpow_neg hy0.le, ← rpow_add hy0]; congr 1; ring
    dsimp only [g1, g2]
    rw [besselJ_zero_eq_cos_add_remainder, mul_add]
    congr 1
    calc y ^ (α + 1) * (√(2 / π) * cos (y - π / 4) / √y)
        = √(2 / π) * ((y ^ (α + 1) / √y) * cos (y - π / 4)) := by ring
      _ = √(2 / π) * (y ^ (α + 1 / 2) * cos (y - π / 4)) := by rw [hpow]
  have hg1_bd : |∫ y in (1 : ℝ)..c, g1 y| ≤ √(2 / π) * (3 * α + 7 / 2) * c ^ (α + 1 / 2) := by
    rw [show (∫ y in (1 : ℝ)..c, g1 y) =
        √(2 / π) * ∫ y in (1 : ℝ)..c, y ^ (α + 1 / 2) * cos (y - π / 4) from
      intervalIntegral.integral_const_mul _ _, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_integral_rpow_cos_pos_le hα0 hα1 hc) (sqrt_nonneg _)
  have hg2_bd : |∫ y in (1 : ℝ)..c, g2 y| ≤ (C_r / (α + 1 / 2)) * c ^ (α + 1 / 2) := by
    have hrpow_int : IntervalIntegrable (fun y : ℝ ↦ C_r * y ^ (α - 1 / 2)) volume 1 c :=
      (continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
        Or.inl (zero_lt_one.trans_le hy.1).ne')).intervalIntegrable_of_Icc hc
    have hle := (intervalIntegral.abs_integral_le_integral_abs hc).trans
      (intervalIntegral.integral_mono_on hc hg2_int.abs hrpow_int fun y hy ↦ ?_)
    · have heval : ∫ y in (1 : ℝ)..c, C_r * y ^ (α - 1 / 2) =
          (C_r / (α + 1 / 2)) * (c ^ (α + 1 / 2) - 1) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
        rw [show α - 1 / 2 + 1 = α + 1 / 2 by ring, one_rpow]; ring
      rw [heval] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have hy0 : 0 < y := zero_lt_one.trans_le hy.1
      dsimp only [g2]; rw [abs_mul, abs_of_nonneg (rpow_nonneg hy0.le _)]
      have hpow : y ^ (α + 1) * y ^ (-(3 / 2 : ℝ)) = y ^ (α - 1 / 2) := by
        rw [← rpow_add hy0]; congr 1; ring
      calc y ^ (α + 1) * |besselJRemainder0 y|
          ≤ y ^ (α + 1) * (C_r * y ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hrem_bd y hy.1) (rpow_nonneg hy0.le _)
        _ = C_r * y ^ (α - 1 / 2) := by rw [← hpow]; ring
  have hpart2 : |∫ y in (1 : ℝ)..c, y ^ (α + 1) * besselJ 0 y| ≤
      (√(2 / π) * (3 * α + 7 / 2) + C_r / (α + 1 / 2)) * c ^ (α + 1 / 2) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Uniform `L^1` bound on `x^{α+1} K_M^α(x)` over `[0, 1]` -/

/-- Uniform weighted `L^1` bound (`wdthm.tex` lines 60--98): for `0 ≤ α < 1 / 2`, there exists
`C > 0` such that `∫ x in 0..1, |x ^ (α + 1) * besselFejerKernel α M x| ≤ C` for all `M : ℕ`. -/
theorem exists_integral_abs_rpow_mul_besselFejerKernel_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x ^ (α + 1) * besselFejerKernel α M x| ≤ C := by
  obtain ⟨C₀, hC₀, hlo⟩ := exists_le_rpow_mul_besselFejerKernel hα0 hα1
  obtain ⟨B, hB, hJint⟩ := exists_abs_integral_rpow_mul_besselJ_zero_le hα0 hα1
  have hs : Summable (fun m : ℕ ↦ (m : ℝ) ^ (α - 3 / 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨2 * C₀ + B * (∑' m : ℕ, (m : ℝ) ^ (α - 3 / 2)) + 2, by positivity, fun M ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ x ^ (α + 1) * besselFejerKernel α M x
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).mul
      (continuous_besselFejerKernel α M).continuousOn
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hl1_reduce : ∫ x in (0 : ℝ)..1, |g x| ≤ (∫ x in (0 : ℝ)..1, g x) + 2 * C₀ := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one hg_int.abs
      (hg_int.add (intervalIntegrable_const (c := 2 * C₀))) fun x hx ↦
        abs_le.mpr ⟨by linarith [hlo M x hx], by linarith⟩
    rw [intervalIntegral.integral_add hg_int (intervalIntegrable_const (c := 2 * C₀)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
    exact hmono
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : ∫ x in (0 : ℝ)..1, g x ≤ 1 := by
      have hmono := intervalIntegral.integral_mono_on zero_le_one hg_int
        (intervalIntegrable_const (c := (1 : ℝ))) fun x hx ↦ by
          dsimp only [g]; rw [besselFejerKernel_zero, mul_one]
          exact rpow_le_one hx.1 hx.2 (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
      exact hmono
    have hts : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ (α - 3 / 2) :=
      tsum_nonneg fun m : ℕ ↦ rpow_nonneg m.cast_nonneg _
    nlinarith
  · have hJ0_cont : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
    have hterm_int : ∀ m ∈ Finset.Icc 1 M,
        IntervalIntegrable (fun x : ℝ ↦ (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          (x ^ (α + 1) * besselJ 0 (besselJZero m * x))) volume 0 1 := fun m _ ↦
      ((continuousOn_const.mul ((continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (by positivity)).mul (hJ0_cont.comp
          (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc
        zero_le_one)
    have hexpand : ∫ x in (0 : ℝ)..1, g x =
        ∑ m ∈ Finset.Icc 1 M, (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          ∫ x in (0 : ℝ)..1, x ^ (α + 1) * besselJ 0 (besselJZero m * x) := by
      have hcongr : ∫ x in (0 : ℝ)..1, g x =
          ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.Icc 1 M,
            (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
              (x ^ (α + 1) * besselJ 0 (besselJZero m * x)) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          dsimp only [g]; rw [besselFejerKernel_of_pos α hM x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_finsetSum hterm_int]
      exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    have hterm_bd : ∀ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          (∫ x in (0 : ℝ)..1, x ^ (α + 1) * besselJ 0 (besselJZero m * x)) ≤
          B * (m : ℝ) ^ (α - 3 / 2) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hj_pos : 0 < besselJZero m := besselJZero_pos hm1
      have hj_ge_m : (m : ℝ) ≤ besselJZero m := (natCast_lt_besselJZero hm1).le
      have hj_ge1 : 1 ≤ besselJZero m := (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ)).trans hj_ge_m
      have hcoeff_nn : 0 ≤ (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α := by
        have h1 : (m : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : m ≤ M + 1)
        exact mul_nonneg (sub_nonneg.mpr h1) (rpow_nonneg hj_pos.le _)
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y : ℝ ↦ y ^ (α + 1) * besselJ 0 y) hj_pos.ne' (a := 0) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp
      have hchg : ∫ x in (0 : ℝ)..1, x ^ (α + 1) * besselJ 0 (besselJZero m * x) =
          (besselJZero m) ^ (-(α + 2)) *
            ∫ y in (0 : ℝ)..(besselJZero m), y ^ (α + 1) * besselJ 0 y := by
        have h1 : ∫ x in (0 : ℝ)..1, x ^ (α + 1) * besselJ 0 (besselJZero m * x) =
            (besselJZero m) ^ (-(α + 1)) *
              ∫ x in (0 : ℝ)..1, (besselJZero m * x) ^ (α + 1) * besselJ 0 (besselJZero m * x) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hx
          rw [mul_rpow hj_pos.le hx.1]
          have hjp : (besselJZero m) ^ (-(α + 1)) * (besselJZero m) ^ (α + 1) = 1 := by
            rw [← rpow_add hj_pos, neg_add_cancel, rpow_zero]
          linear_combination -(x ^ (α + 1) * besselJ 0 (besselJZero m * x)) * hjp
        have hjp2 : (besselJZero m) ^ (-(α + 1)) * (besselJZero m)⁻¹ =
            (besselJZero m) ^ (-(α + 2)) := by
          rw [← rpow_neg_one, ← rpow_add hj_pos]; congr 1; ring
        rw [h1, hcomp, ← mul_assoc, hjp2]
      have hJ_le := (le_abs_self _).trans (hJint (besselJZero m) hj_ge1)
      have hpow_comb : (besselJZero m) ^ α * ((besselJZero m) ^ (-(α + 2)) *
          (B * (besselJZero m) ^ (α + 1 / 2))) = B * (besselJZero m) ^ (α - 3 / 2) := by
        calc _ = B * ((besselJZero m) ^ α * (besselJZero m) ^ (-(α + 2)) *
              (besselJZero m) ^ (α + 1 / 2)) := by ring
          _ = B * (besselJZero m) ^ (α - 3 / 2) := by
              rw [← rpow_add hj_pos, ← rpow_add hj_pos]; congr 2; ring
      have hcoeff_le : (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α ≤ (besselJZero m) ^ α :=
        mul_le_of_le_one_left (rpow_nonneg hj_pos.le _)
          (by linarith [div_nonneg hm_pos.le (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)])
      have hstep1 : (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
          (∫ x in (0 : ℝ)..1, x ^ (α + 1) * besselJ 0 (besselJZero m * x)) ≤
          B * (besselJZero m) ^ (α - 3 / 2) := by
        rw [hchg]
        calc _ ≤ (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
              ((besselJZero m) ^ (-(α + 2)) * (B * (besselJZero m) ^ (α + 1 / 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hJ_le (rpow_nonneg hj_pos.le _)) hcoeff_nn
          _ ≤ (besselJZero m) ^ α *
              ((besselJZero m) ^ (-(α + 2)) * (B * (besselJZero m) ^ (α + 1 / 2))) :=
              mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
          _ = B * (besselJZero m) ^ (α - 3 / 2) := hpow_comb
      exact hstep1.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hm_pos hj_ge_m (by linarith)) hB.le)
    have hsum_bd : ∫ x in (0 : ℝ)..1, g x ≤ B * (∑' m : ℕ, (m : ℝ) ^ (α - 3 / 2)) := by
      rw [hexpand]
      refine (Finset.sum_le_sum hterm_bd).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum (Finset.Icc 1 M) fun k _ ↦ rpow_nonneg k.cast_nonneg _) hB.le
    linarith

end Papers.arxiv_2410_17681

end
