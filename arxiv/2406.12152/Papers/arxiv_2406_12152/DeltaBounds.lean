module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2406_12152.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2406_12152.FactorialBounds

/-!
# Analytic Bounds, Strict Monotonicity, and Asymptotics for $\Delta_k$

This module formalizes auxiliary-integral bounds, strict monotonicity, and closed-form
simple bounds for the discrete Stieltjes partial approximation error sequence
$\Delta_k = \Delta(e^k)$ (`arXiv:2406.12152v4`):

- **Auxiliary-integral enclosure (`stieltjesPartialSeqError_succ_aux_bounds`,
  `stieltjesPartialSeqError_aux_bounds`)**: two-sided bounds
  $\sqrt{2\pi}\,e^{\frac{1}{12k+1} - \frac{1}{8k}}\,F(k) \le \Delta_{k+1} \le
  \sqrt{2\pi}\,e^{\frac{1}{48k}}\,F(k)$ for all $k \ge 1$ in terms of the auxiliary integral
  $F(k)$ (`stieltjesAuxIntegral`).
- **Strict decreasingness of $\{\Delta_k\}_{k \ge 2}$ (`stieltjesPartialSeqError_succ_lt`,
  `strictAntiOn_stieltjesPartialSeqError`)**: strict inequality $\Delta_{k+1} < \Delta_k$ for all
  $k \ge 2$ (`StrictAntiOn stieltjesPartialSeqError (Set.Ici 2)`).
- **Asymptotic equivalence (`isEquivalent_stieltjesPartialSeqError_succ_aux`,
  `isEquivalent_stieltjesPartialSeqError_aux`)**: $\Delta_k \sim \sqrt{2\pi}\,F(k - 1)$ as
  $k \to \infty$.
- **Closed-form simple bounds (`stieltjesAuxIntegral_bounds`,
  `stieltjesPartialSeqError_succ_simple_bounds`, `stieltjesPartialSeqError_simple_bounds`)**:
  elementary enclosure $\underline{\Delta_k} \le \Delta_k \le \overline{\Delta_k}$ for all
  $k \ge 2$.

## Main declarations

- `stieltjesAuxIntegral_pos`: strict positivity $0 < F(k)$ for all $k \ge 1$.
- `stieltjesPartialSeqError_succ_aux_bounds`, `stieltjesPartialSeqError_aux_bounds`: two-sided
  bounds for $\Delta_{k+1}$ ($k \ge 1$) and $\Delta_k$ ($k \ge 2$) via `stieltjesAuxIntegral`.
- `stieltjesPartialSeqError_succ_lt`, `strictAntiOn_stieltjesPartialSeqError`: strict
  decreasingness $\Delta_{k+1} < \Delta_k$ for all $k \ge 2$.
- `isEquivalent_stieltjesPartialSeqError_succ_aux`, `isEquivalent_stieltjesPartialSeqError_aux`:
  asymptotic equivalence $\Delta_{k+1} \sim \sqrt{2\pi}\,F(k)$ and
  $\Delta_k \sim \sqrt{2\pi}\,F(k - 1)$ as $k \to \infty$.
- `stieltjesAuxIntegral_bounds`: closed-form two-sided bounds on $F(k)$ for $k \ge 1$.
- `stieltjesPartialSeqError_succ_simple_bounds`, `stieltjesPartialSeqError_simple_bounds`:
  closed-form simple bounds $\underline{\Delta_k} \le \Delta_k \le \overline{\Delta_k}$.

## Source correspondence

- Companion auxiliary estimates for $\Delta_k$ building on the factorial ratio bounds in
  `section5.tex` and discrete decrement analysis (`section4.tex`).
-/

public section

namespace Papers.arxiv_2406_12152

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. General auxiliary-integral bounds for $\Delta_{k+1}$ and $\Delta_k$ -/

private noncomputable def stieltjesAuxIntegrand (k : ℕ) (u : ℝ) : ℝ :=
  exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)

private lemma continuousOn_stieltjesAuxIntegrand {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (stieltjesAuxIntegrand k) (Icc 0 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold stieltjesAuxIntegrand
  refine (Continuous.continuousOn (by fun_prop)).div ?_ ?_
  · exact ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
      fun u hu ↦ Or.inl (add_pos_of_pos_of_nonneg hk_pos hu.1).ne'
  · intro u hu
    exact (rpow_pos_of_pos (add_pos_of_pos_of_nonneg hk_pos hu.1) _).ne'

/-- Strict positivity of the auxiliary integral $F(k)$ (`stieltjesAuxIntegral k`) for every
$k \ge 1$. -/
theorem stieltjesAuxIntegral_pos {k : ℕ} (hk : 1 ≤ k) : 0 < stieltjesAuxIntegral k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcont : ContinuousOn (stieltjesAuxIntegrand k) (Icc 0 1) :=
    continuousOn_stieltjesAuxIntegrand hk
  have hnonneg : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ stieltjesAuxIntegrand k u := by
    intro u hu
    unfold stieltjesAuxIntegrand
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hden : 0 < ((k : ℝ) + u) ^ ((3 : ℝ) / 2) :=
      rpow_pos_of_pos (add_pos hk_pos hu.1) _
    exact div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (le_of_lt hu.1)) h1u) hden.le
  have hmid : 0 < stieltjesAuxIntegrand k (1 / 2) := by
    unfold stieltjesAuxIntegrand
    have h12 : (0 : ℝ) < (k : ℝ) + 1 / 2 := add_pos hk_pos (by norm_num)
    have hden : 0 < ((k : ℝ) + 1 / 2) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos h12 _
    exact div_pos (by positivity) hden
  rw [stieltjesAuxIntegral_def]
  exact intervalIntegral.integral_pos zero_lt_one hcont hnonneg
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hmid⟩

private lemma stieltjesKernel_pointwise_aux_bounds {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    √(2 * π) * exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) *
        stieltjesAuxIntegrand k u ≤ stieltjesKernel k u ∧
      stieltjesKernel k u ≤
        √(2 * π) * exp (1 / (48 * (k : ℝ))) * stieltjesAuxIntegrand k u := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hku_pos : 0 < (k : ℝ) + u := add_pos_of_pos_of_nonneg hk_pos hu0
  have hfac := factorial_div_pow_mul_exp_bounds hk hu0 hu1
  have hker_eq : stieltjesKernel k u =
      (u * (1 - u) / ((k : ℝ) + u)) *
        ((k.factorial : ℝ) / ((k : ℝ) + u) ^ (k + 1) * exp ((k : ℝ) + u)) := by
    rw [stieltjesKernel_def, pow_succ]
    have hku_ne : (k : ℝ) + u ≠ 0 := hku_pos.ne'
    have hpow_ne : ((k : ℝ) + u) ^ (k + 1) ≠ 0 := pow_ne_zero _ hku_ne
    field_simp [hku_ne, hpow_ne]
  have hrpow_eq : ((k : ℝ) + u) * √((k : ℝ) + u) = ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hku_pos, rpow_one, sqrt_eq_rpow]
  have hu_nn : 0 ≤ u * (1 - u) / ((k : ℝ) + u) :=
    div_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hu1)) hku_pos.le
  have hexp_lo :
      exp (1 / (12 * (k : ℝ) + 1) - 1 / (16 * (k : ℝ)) - u * (1 - u) / (4 * (k : ℝ))) =
        exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) *
          exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) := by
    rw [← exp_add]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp [hk_ne]
    ring
  have hexp_hi :
      exp (1 / (12 * (k : ℝ)) - u * (1 - u) / (4 * (k : ℝ))) =
        exp (1 / (48 * (k : ℝ))) * exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) := by
    rw [← exp_add]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp [hk_ne]
    ring
  have hhs_ne : √((k : ℝ) + u) ≠ 0 := (sqrt_pos.mpr hku_pos).ne'
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hfac.1.le hu_nn
    rw [← hker_eq, hexp_lo] at hmul
    refine le_trans ?_ hmul
    unfold stieltjesAuxIntegrand
    rw [← hrpow_eq]
    field_simp [hku_pos.ne', hhs_ne]
    ring_nf
    exact le_rfl
  · have hmul := mul_le_mul_of_nonneg_left hfac.2.le hu_nn
    rw [← hker_eq, hexp_hi] at hmul
    refine hmul.trans ?_
    unfold stieltjesAuxIntegrand
    rw [← hrpow_eq]
    field_simp [hku_pos.ne', hhs_ne]
    ring_nf
    exact le_rfl

/-- General two-sided bounds for $\Delta_{k+1}$ ($k \ge 1$) in terms of the auxiliary integral
$F(k)$:
$$\sqrt{2\pi}\,e^{\frac{1}{12k + 1} - \frac{1}{8k}}\,F(k) \le \Delta_{k+1} \le
  \sqrt{2\pi}\,e^{\frac{1}{48k}}\,F(k).$$ -/
theorem stieltjesPartialSeqError_succ_aux_bounds {k : ℕ} (hk : 1 ≤ k) :
    √(2 * π) * exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) * stieltjesAuxIntegral k ≤
      stieltjesPartialSeqError (k + 1) ∧
    stieltjesPartialSeqError (k + 1) ≤
      √(2 * π) * exp (1 / (48 * (k : ℝ))) * stieltjesAuxIntegral k := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint_ker : IntervalIntegrable (stieltjesKernel k) volume 0 1 :=
    (uIcc_of_le h01 ▸ continuousOn_stieltjesKernel hk).intervalIntegrable
  have hint_aux : IntervalIntegrable (stieltjesAuxIntegrand k) volume 0 1 :=
    (uIcc_of_le h01 ▸ continuousOn_stieltjesAuxIntegrand hk).intervalIntegrable
  rw [stieltjesPartialSeqError_succ_eq_integral_kernel hk, stieltjesAuxIntegral_def]
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h01 (hint_aux.const_mul _) hint_ker
      fun u hu ↦ (stieltjesKernel_pointwise_aux_bounds hk hu.1 hu.2).1
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h01 hint_ker (hint_aux.const_mul _)
      fun u hu ↦ (stieltjesKernel_pointwise_aux_bounds hk hu.1 hu.2).2

/-- General two-sided bounds for $\Delta_k$ ($k \ge 2$) in terms of `stieltjesAuxIntegral (k - 1)`.
-/
theorem stieltjesPartialSeqError_aux_bounds {k : ℕ} (hk : 2 ≤ k) :
    √(2 * π) *
        exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
        stieltjesAuxIntegral (k - 1) ≤
      stieltjesPartialSeqError k ∧
    stieltjesPartialSeqError k ≤
      √(2 * π) * exp (1 / (48 * ((k - 1 : ℕ) : ℝ))) * stieltjesAuxIntegral (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h := stieltjesPartialSeqError_succ_aux_bounds hk1
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h

/-! ### 2. Strict decreasingness of $\{\Delta_k\}_{k \ge 2}$ -/

private lemma exp_ratio_rpow_lt {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    exp (1 / (48 * (k : ℝ))) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) <
      exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) /
        (((k - 1 : ℕ) : ℝ) + u) ^ ((3 : ℝ) / 2) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hkm1_eq]
  have hnum_pos : 0 < (k : ℝ) - 1 + u := by linarith
  have hden_pos : 0 < (k : ℝ) + u := by linarith
  have hr_pos : 0 < ((k : ℝ) - 1 + u) / ((k : ℝ) + u) := div_pos hnum_pos hden_pos
  have hr_le : ((k : ℝ) - 1 + u) / ((k : ℝ) + u) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hrpow_le : (((k : ℝ) - 1 + u) / ((k : ℝ) + u)) ^ ((3 : ℝ) / 2) ≤
      ((k : ℝ) - 1 + u) / ((k : ℝ) + u) :=
    rpow_le_self_of_le_one hr_pos.le hr_le (by norm_num)
  have hsub_exp : ((k : ℝ) - 1 + u) / ((k : ℝ) + u) ≤ exp (-1 / ((k : ℝ) + u)) := by
    have heq : ((k : ℝ) - 1 + u) / ((k : ℝ) + u) = -1 / ((k : ℝ) + u) + 1 := by
      field_simp [hden_pos.ne']
      ring
    rw [heq]
    exact add_one_le_exp (-1 / ((k : ℝ) + u))
  have h1 : -1 / ((k : ℝ) + 1) < -1 / (8 * ((k : ℝ) - 1)) := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : 1 / (48 * (k : ℝ)) < 1 / (12 * ((k : ℝ) - 1) + 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h3 : -1 / ((k : ℝ) + u) ≤ -1 / ((k : ℝ) + 1) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  have hexp_lt : exp (-1 / ((k : ℝ) + u) + 1 / (48 * (k : ℝ))) <
      exp (1 / (12 * ((k : ℝ) - 1) + 1) - 1 / (8 * ((k : ℝ) - 1))) := by
    refine exp_lt_exp.mpr ?_
    calc
      -1 / ((k : ℝ) + u) + 1 / (48 * (k : ℝ))
        ≤ -1 / ((k : ℝ) + 1) + 1 / (48 * (k : ℝ)) := by gcongr
      _ < -1 / (8 * ((k : ℝ) - 1)) + 1 / (12 * ((k : ℝ) - 1) + 1) := add_lt_add h1 h2
      _ = 1 / (12 * ((k : ℝ) - 1) + 1) - 1 / (8 * ((k : ℝ) - 1)) := by ring
  have hrpow_split : (((k : ℝ) - 1 + u) / ((k : ℝ) + u)) ^ ((3 : ℝ) / 2) =
      ((k : ℝ) - 1 + u) ^ ((3 : ℝ) / 2) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) :=
    div_rpow hnum_pos.le hden_pos.le _
  have hden_rpow_pos : 0 < ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hden_pos _
  have hnum_rpow_pos : 0 < ((k : ℝ) - 1 + u) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hnum_pos _
  rw [div_lt_div_iff₀ hden_rpow_pos hnum_rpow_pos]
  calc
    exp (1 / (48 * (k : ℝ))) * ((k : ℝ) - 1 + u) ^ ((3 : ℝ) / 2)
      = ((((k : ℝ) - 1 + u) / ((k : ℝ) + u)) ^ ((3 : ℝ) / 2) * exp (1 / (48 * (k : ℝ)))) *
          ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by
        rw [hrpow_split]
        field_simp [hden_rpow_pos.ne']
    _ ≤ (exp (-1 / ((k : ℝ) + u)) * exp (1 / (48 * (k : ℝ)))) *
          ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by
        gcongr
        exact hrpow_le.trans hsub_exp
    _ = exp (-1 / ((k : ℝ) + u) + 1 / (48 * (k : ℝ))) * ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by
        rw [← exp_add]
    _ < exp (1 / (12 * ((k : ℝ) - 1) + 1) - 1 / (8 * ((k : ℝ) - 1))) *
          ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by
        gcongr

/-- Strict decreasingness $\Delta_{k+1} < \Delta_k$ for all $k \ge 2$. -/
theorem stieltjesPartialSeqError_succ_lt {k : ℕ} (hk : 2 ≤ k) :
    stieltjesPartialSeqError (k + 1) < stieltjesPartialSeqError k := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have hupper := (stieltjesPartialSeqError_succ_aux_bounds hk1).2
  have hlower := (stieltjesPartialSeqError_aux_bounds hk).1
  have hsqrt_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint_l : IntervalIntegrable
      (fun u : ℝ ↦ exp (1 / (48 * (k : ℝ))) * stieltjesAuxIntegrand k u) volume 0 1 :=
    (uIcc_of_le h01 ▸ continuousOn_stieltjesAuxIntegrand hk1).intervalIntegrable.const_mul _
  have hint_r : IntervalIntegrable
      (fun u : ℝ ↦ exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
        stieltjesAuxIntegrand (k - 1) u) volume 0 1 :=
    (uIcc_of_le h01 ▸ continuousOn_stieltjesAuxIntegrand hkm1).intervalIntegrable.const_mul _
  have hdiff_cont : ContinuousOn
      (fun u : ℝ ↦
        exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
          stieltjesAuxIntegrand (k - 1) u -
        exp (1 / (48 * (k : ℝ))) * stieltjesAuxIntegrand k u) (Set.Icc 0 1) :=
    (ContinuousOn.const_mul (continuousOn_stieltjesAuxIntegrand hkm1) _).sub
      (ContinuousOn.const_mul (continuousOn_stieltjesAuxIntegrand hk1) _)
  have hint_pos :
      0 < ∫ u in (0 : ℝ)..1,
        (exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
          stieltjesAuxIntegrand (k - 1) u -
        exp (1 / (48 * (k : ℝ))) * stieltjesAuxIntegrand k u) := by
    refine intervalIntegral.integral_pos zero_lt_one hdiff_cont ?_ ?_
    · intro u hu
      unfold stieltjesAuxIntegrand
      have hexp_u : exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) ≤
          exp ((u - 1 / 2) ^ 2 / (4 * ((k - 1 : ℕ) : ℝ))) := by
        apply exp_le_exp.mpr
        rw [hkm1_eq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      have hrat := (exp_ratio_rpow_lt hk hu.1.le hu.2).le
      have hu_nn : 0 ≤ u * (1 - u) := mul_nonneg hu.1.le (sub_nonneg.mpr hu.2)
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by rw [hkm1_eq]; linarith
      have hle :
          exp (1 / (48 * (k : ℝ))) *
              (exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) /
                ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) ≤
            exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
              (exp ((u - 1 / 2) ^ 2 / (4 * ((k - 1 : ℕ) : ℝ))) * u * (1 - u) /
                (((k - 1 : ℕ) : ℝ) + u) ^ ((3 : ℝ) / 2)) := by
        calc
          exp (1 / (48 * (k : ℝ))) *
              (exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) /
                ((k : ℝ) + u) ^ ((3 : ℝ) / 2))
            = (exp (1 / (48 * (k : ℝ))) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) *
                (exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * (u * (1 - u))) := by ring
          _ ≤ (exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) /
                (((k - 1 : ℕ) : ℝ) + u) ^ ((3 : ℝ) / 2)) *
                (exp ((u - 1 / 2) ^ 2 / (4 * ((k - 1 : ℕ) : ℝ))) * (u * (1 - u))) :=
              mul_le_mul hrat (mul_le_mul_of_nonneg_right hexp_u hu_nn) (by positivity)
                (div_nonneg (exp_pos _).le (rpow_nonneg (by linarith [hu.1]) _))
          _ = exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
                (exp ((u - 1 / 2) ^ 2 / (4 * ((k - 1 : ℕ) : ℝ))) * u * (1 - u) /
                  (((k - 1 : ℕ) : ℝ) + u) ^ ((3 : ℝ) / 2)) := by ring
      exact sub_nonneg.mpr hle
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold stieltjesAuxIntegrand
      have hrat := exp_ratio_rpow_lt hk (u := 1 / 2) (by norm_num) (by norm_num)
      have hmid_val :
          exp (1 / (48 * (k : ℝ))) *
              (exp (((1 / 2 : ℝ) - 1 / 2) ^ 2 / (4 * (k : ℝ))) * (1 / 2) * (1 - 1 / 2) /
                ((k : ℝ) + 1 / 2) ^ ((3 : ℝ) / 2)) =
            (exp (1 / (48 * (k : ℝ))) / ((k : ℝ) + 1 / 2) ^ ((3 : ℝ) / 2)) * (1 / 4) := by
        norm_num
        ring
      have hmid_val' :
          exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
              (exp (((1 / 2 : ℝ) - 1 / 2) ^ 2 / (4 * ((k - 1 : ℕ) : ℝ))) * (1 / 2) *
                (1 - 1 / 2) / (((k - 1 : ℕ) : ℝ) + 1 / 2) ^ ((3 : ℝ) / 2)) =
            (exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) /
              (((k - 1 : ℕ) : ℝ) + 1 / 2) ^ ((3 : ℝ) / 2)) * (1 / 4) := by
        norm_num
        ring
      rw [hmid_val, hmid_val']
      linarith
  rw [intervalIntegral.integral_sub hint_r hint_l] at hint_pos
  have hint_lt :
      (∫ u in (0 : ℝ)..1, exp (1 / (48 * (k : ℝ))) * stieltjesAuxIntegrand k u) <
        ∫ u in (0 : ℝ)..1,
          exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) *
            stieltjesAuxIntegrand (k - 1) u := sub_pos.mp hint_pos
  rw [stieltjesAuxIntegral_def] at hupper hlower
  rw [mul_assoc, ← intervalIntegral.integral_const_mul] at hupper hlower
  have hmul_lt := mul_lt_mul_of_pos_left hint_lt hsqrt_pos
  unfold stieltjesAuxIntegrand at hmul_lt
  linarith

/-- The sequence $k \mapsto \Delta_k$ is strictly antitone on $\{k \in \mathbb{N} \mid 2 \le k\}$.
-/
theorem strictAntiOn_stieltjesPartialSeqError :
    StrictAntiOn stieltjesPartialSeqError (Set.Ici 2) := by
  intro m hm n hn hmn
  revert hn
  induction hmn with
  | refl =>
    intro _
    exact stieltjesPartialSeqError_succ_lt hm
  | step hle ih =>
    intro _
    exact (stieltjesPartialSeqError_succ_lt (hm.trans (Nat.le_of_succ_le hle))).trans
      (ih (hm.trans (Nat.le_of_succ_le hle)))

/-! ### 3. Asymptotic behavior of $\Delta_k$ as $k \to \infty$ -/

/-- Shifted-index asymptotic equivalence
$\Delta_{k+1} \sim \sqrt{2\pi}\,F(k)$ as $k \to \infty$. -/
theorem isEquivalent_stieltjesPartialSeqError_succ_aux :
    (fun k : ℕ ↦ stieltjesPartialSeqError (k + 1)) ~[atTop]
      (fun k : ℕ ↦ √(2 * π) * stieltjesAuxIntegral k) := by
  rw [isEquivalent_iff_tendsto_one]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun k : ℕ ↦ exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))))
      (h := fun k : ℕ ↦ exp (1 / (48 * (k : ℝ)))) ?_ ?_ ?_ ?_
    · have h1 : Tendsto (fun k : ℕ ↦ 1 / (12 * (k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add
            tendsto_const_nhds)
      have h2 : Tendsto (fun k : ℕ ↦ 1 / (8 * (k : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      have hsub : Tendsto (fun k : ℕ ↦ 1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) atTop (𝓝 0) := by
        simpa using h1.sub h2
      have hexp := (Real.continuous_exp.tendsto 0).comp hsub
      rw [Real.exp_zero] at hexp
      exact hexp
    · have h3 : Tendsto (fun k : ℕ ↦ 1 / (48 * (k : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      have hexp := (Real.continuous_exp.tendsto 0).comp h3
      rw [Real.exp_zero] at hexp
      exact hexp
    · filter_upwards [eventually_ge_atTop 1] with k hk
      dsimp only [Pi.div_apply]
      have hden_pos : 0 < √(2 * π) * stieltjesAuxIntegral k :=
        mul_pos (sqrt_pos.mpr (by positivity)) (stieltjesAuxIntegral_pos hk)
      rw [le_div_iff₀ hden_pos]
      have hlo := (stieltjesPartialSeqError_succ_aux_bounds hk).1
      linarith
    · filter_upwards [eventually_ge_atTop 1] with k hk
      dsimp only [Pi.div_apply]
      have hden_pos : 0 < √(2 * π) * stieltjesAuxIntegral k :=
        mul_pos (sqrt_pos.mpr (by positivity)) (stieltjesAuxIntegral_pos hk)
      rw [div_le_iff₀ hden_pos]
      have hhi := (stieltjesPartialSeqError_succ_aux_bounds hk).2
      linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk hzero
    have hpos : 0 < √(2 * π) * stieltjesAuxIntegral k :=
      mul_pos (sqrt_pos.mpr (by positivity)) (stieltjesAuxIntegral_pos hk)
    exact hpos.ne' hzero

/-- Asymptotic equivalence
$\Delta_k \sim \sqrt{2\pi}\,F(k - 1)$ as $k \to \infty$. -/
theorem isEquivalent_stieltjesPartialSeqError_aux :
    stieltjesPartialSeqError ~[atTop]
      (fun k : ℕ ↦ √(2 * π) * stieltjesAuxIntegral (k - 1)) := by
  rw [isEquivalent_iff_tendsto_one]
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h := (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop 1] with k hk hzero
      have hpos : 0 < √(2 * π) * stieltjesAuxIntegral k :=
        mul_pos (sqrt_pos.mpr (by positivity)) (stieltjesAuxIntegral_pos hk)
      exact hpos.ne' hzero)).mp isEquivalent_stieltjesPartialSeqError_succ_aux
    convert h using 1
    ext n
    simp
  · filter_upwards [eventually_ge_atTop 2] with k hk hzero
    have hpos : 0 < √(2 * π) * stieltjesAuxIntegral (k - 1) :=
      mul_pos (sqrt_pos.mpr (by positivity)) (stieltjesAuxIntegral_pos (by omega))
    exact hpos.ne' hzero

/-! ### 4. Simple closed-form bounds for $\Delta_{k+1}$ and $\Delta_k$ -/

private lemma integral_id_mul_one_sub : ∫ u in (0 : ℝ)..1, u * (1 - u) = 1 / 6 := by
  have hfun : (fun u : ℝ ↦ u * (1 - u)) = fun u : ℝ ↦ u - u ^ 2 := by
    ext u; ring
  rw [hfun, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
    ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
  norm_num

/-- Two-sided closed-form bounds on the auxiliary integral $F(k)$ (`stieltjesAuxIntegral k`)
for all $k \ge 1$:
$$\frac{1}{6(k + 1)^{3/2}} \le F(k) \le \frac{e^{1/(16k)}}{6 k^{3/2}}.$$ -/
theorem stieltjesAuxIntegral_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (6 * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ stieltjesAuxIntegral k ∧
      stieltjesAuxIntegral k ≤ exp (1 / (16 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u * (1 - u)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_aux : IntervalIntegrable (stieltjesAuxIntegrand k) volume 0 1 :=
    (uIcc_of_le h01 ▸ continuousOn_stieltjesAuxIntegrand hk).intervalIntegrable
  rw [stieltjesAuxIntegral_def]
  refine ⟨?_, ?_⟩
  · have hconst :
        (∫ u in (0 : ℝ)..1, (1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * (u * (1 - u))) =
          1 / (6 * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
      rw [intervalIntegral.integral_const_mul, integral_id_mul_one_sub]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on h01 (hint_u.const_mul _) hint_aux ?_
    intro u hu
    have hu_nn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
    have hku_pos : 0 < (k : ℝ) + u := add_pos_of_pos_of_nonneg hk_pos hu.1
    have hexp_ge : 1 ≤ exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) :=
      one_le_exp (div_nonneg (sq_nonneg _) (by positivity))
    have hden_le : ((k : ℝ) + u) ^ ((3 : ℝ) / 2) ≤ ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
      rpow_le_rpow hku_pos.le (by linarith [hu.2]) (by norm_num)
    have hden_pos : 0 < ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hku_pos _
    calc
      1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) * (u * (1 - u))
        ≤ 1 / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) * (u * (1 - u)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hden_pos hden_le) hu_nn
      _ ≤ exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) *
            (u * (1 - u)) := by
          gcongr
      _ = exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) /
            ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by ring
  · have hconst :
        (∫ u in (0 : ℝ)..1,
            (exp (1 / (16 * (k : ℝ))) / (k : ℝ) ^ ((3 : ℝ) / 2)) * (u * (1 - u))) =
          exp (1 / (16 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [intervalIntegral.integral_const_mul, integral_id_mul_one_sub]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on h01 hint_aux (hint_u.const_mul _) ?_
    intro u hu
    have hu_nn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
    have hsq_le : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
    have hexp_le : exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) ≤ exp (1 / (16 * (k : ℝ))) := by
      apply exp_le_exp.mpr
      calc
        (u - 1 / 2) ^ 2 / (4 * (k : ℝ))
          ≤ (1 / 4) / (4 * (k : ℝ)) := div_le_div_of_nonneg_right hsq_le (by positivity)
        _ = 1 / (16 * (k : ℝ)) := by ring
    have hden_ge : (k : ℝ) ^ ((3 : ℝ) / 2) ≤ ((k : ℝ) + u) ^ ((3 : ℝ) / 2) :=
      rpow_le_rpow hk_pos.le (by linarith [hu.1]) (by norm_num)
    have hden_pos : 0 < (k : ℝ) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hk_pos _
    calc
      exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)
        = (exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) *
            (u * (1 - u)) := by ring
      _ ≤ (exp (1 / (16 * (k : ℝ))) / (k : ℝ) ^ ((3 : ℝ) / 2)) * (u * (1 - u)) := by
          gcongr

/-- Shifted-index simple closed-form bounds for $\Delta_{k+1}$ ($k \ge 1$):
$$\frac{\sqrt{2\pi}\,e^{\frac{1}{12k+1} - \frac{1}{8k}}}{6(k + 1)^{3/2}} \le \Delta_{k+1} \le
  \frac{\sqrt{2\pi}\,e^{\frac{1}{12k}}}{6 k^{3/2}}.$$ -/
theorem stieltjesPartialSeqError_succ_simple_bounds {k : ℕ} (hk : 1 ≤ k) :
    √(2 * π) * exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) /
        (6 * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ stieltjesPartialSeqError (k + 1) ∧
      stieltjesPartialSeqError (k + 1) ≤
        √(2 * π) * exp (1 / (12 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have haux := stieltjesPartialSeqError_succ_aux_bounds hk
  have hF := stieltjesAuxIntegral_bounds hk
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hF.1
      (by positivity : 0 ≤ √(2 * π) * exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))))
    refine le_trans ?_ (hmul.trans haux.1)
    have heq :
        √(2 * π) * exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) *
            (1 / (6 * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) =
          √(2 * π) * exp (1 / (12 * (k : ℝ) + 1) - 1 / (8 * (k : ℝ))) /
            (6 * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by ring
    exact le_of_eq heq.symm
  · have hmul := mul_le_mul_of_nonneg_left hF.2
      (by positivity : 0 ≤ √(2 * π) * exp (1 / (48 * (k : ℝ))))
    refine (haux.2.trans hmul).trans ?_
    have hexp_sum : exp (1 / (48 * (k : ℝ))) * exp (1 / (16 * (k : ℝ))) =
        exp (1 / (12 * (k : ℝ))) := by
      rw [← exp_add]
      congr 1
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp [hk_ne]
      ring
    have heq :
        √(2 * π) * exp (1 / (48 * (k : ℝ))) *
            (exp (1 / (16 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2))) =
          √(2 * π) * exp (1 / (12 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
      calc
        √(2 * π) * exp (1 / (48 * (k : ℝ))) *
            (exp (1 / (16 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)))
          = √(2 * π) * (exp (1 / (48 * (k : ℝ))) * exp (1 / (16 * (k : ℝ)))) /
              (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ = √(2 * π) * exp (1 / (12 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
              rw [hexp_sum]
    exact le_of_eq heq

/-- Simple closed-form bounds $\underline{\Delta_k} \le \Delta_k \le \overline{\Delta_k}$ for all
$k \ge 2$. -/
theorem stieltjesPartialSeqError_simple_bounds {k : ℕ} (hk : 2 ≤ k) :
    stieltjesSimpleLower k ≤ stieltjesPartialSeqError k ∧
      stieltjesPartialSeqError k ≤ stieltjesSimpleUpper k := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]
  have h := stieltjesPartialSeqError_succ_simple_bounds hk1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hcast] at h
  rw [stieltjesSimpleLower_def, stieltjesSimpleUpper_def]
  exact h

end Papers.arxiv_2406_12152
end
