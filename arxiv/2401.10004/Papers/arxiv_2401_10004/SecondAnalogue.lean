module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2401_10004.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Papers.arxiv_2401_10004.FirstAnalogueAlgebra

/-!
# Section 4: Second Continuous Analogue, Integral Representations, and Comparison Bounds

Formalizes the integral representations, minimum of `Γ(t + 1)`, and comparison and asymptotic
bounds from Section 4 (`\label{2012b}`, `\label{20124}`, `\label{40124b}`, `\label{50124a}`,
lines 453–491 and 604–726) of Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol*
(`arXiv:2401.10004`):

* **Integral representations (lines 459–491)**: `Papers.«arxiv-2401.10004».rho_one`,
  `Papers.«arxiv-2401.10004».rho_eq_rpow_mul_incompleteNu` (`\label{2012b}`),
  `Papers.«arxiv-2401.10004».incompleteNu_eq_nu_sub_upperNu`,
  `Papers.«arxiv-2401.10004».nu_eq_muThreeVar`, `Papers.«arxiv-2401.10004».upperNu_eq_muThreeVar`,
  `Papers.«arxiv-2401.10004».integral_rpow_const_left`,
  `Papers.«arxiv-2401.10004».tendsto_geometric_integral_div_sum`,
  `Papers.«arxiv-2401.10004».truncExp_eq_sum_inv_Gamma`,
  `Papers.«arxiv-2401.10004».tendsto_incompleteNu_atTop`.
* **Minimum of `Γ(t + 1)` on `[0, ∞)` (lines 604–605)**:
  `Papers.«arxiv-2401.10004».exists_gammaMinPoint`, `Papers.«arxiv-2401.10004».gammaMinVal_pos`,
  `Papers.«arxiv-2401.10004».half_le_gammaMinVal`, `Papers.«arxiv-2401.10004».gammaMinVal_lt_one`,
  `Papers.«arxiv-2401.10004».gammaMinVal_le_one`,
  `Papers.«arxiv-2401.10004».gammaMinVal_le_Gamma_add_one`.
* **Bounds (Proposition 20, Theorem 21, Theorem 22)**:
  `Papers.«arxiv-2401.10004».prop_20124_a`, `Papers.«arxiv-2401.10004».prop_20124_b`,
  `Papers.«arxiv-2401.10004».prop_20124_c`, `Papers.«arxiv-2401.10004».prop_20124_d`,
  `Papers.«arxiv-2401.10004».thm_40124b_a`, `Papers.«arxiv-2401.10004».thm_40124b_b`,
  `Papers.«arxiv-2401.10004».thm_40124b_c`, `Papers.«arxiv-2401.10004».thm_40124b_d`,
  `Papers.«arxiv-2401.10004».thm_50124a_a`, `Papers.«arxiv-2401.10004».thm_50124a_b`,
  `Papers.«arxiv-2401.10004».thm_50124a_c`, `Papers.«arxiv-2401.10004».thm_50124a_d`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Interval Nat Topology

/-! ### Change of Variables and Basic Identities (Lines 459–491) -/

/-- Boundary vanishing `ρ(x, y, 1) = 0`. -/
@[simp, grind =]
theorem rho_one (x y : ℝ) : rho x y 1 = 0 := by simp [rho_def]

/-- Equation (4) (`\label{2012b}`):
`ρ(x, y, z) = x^z E(y (z - 1)^2 / (2x), z - 1)` for `0 < x`, `0 ≤ y`, and `1 ≤ z`. -/
theorem rho_eq_rpow_mul_incompleteNu {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 1 ≤ z) :
    rho x y z = x ^ z * incompleteNu (y * (z - 1) ^ 2 / (2 * x)) (z - 1) := by
  rw [rho_def, incompleteNu_def, ← intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ ((z - 1) ^ (2 * t) / (2 ^ t * Real.Gamma (t + 1))) * x ^ (z - t) * y ^ t) z
    (a := 1) (b := z)
  simp only [sub_self, sub_sub_cancel] at hsub
  rw [hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (sub_nonneg.mpr hz)] at ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hz1 : 0 < z - 1 := ht_pos.trans_le ht.2
    rcases hy.eq_or_lt with rfl | hy_pos
    · simp [Real.zero_rpow ht_pos.ne']
    · rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hy_pos.le (sq_nonneg _), Real.mul_rpow zero_le_two hx.le,
        ← Real.rpow_natCast (z - 1) 2, ← Real.rpow_mul hz1.le,
        show (2 : ℕ) * t = 2 * t by norm_cast, Real.rpow_sub hx]
      field_simp [(Real.Gamma_pos_of_pos (by linarith)).ne',
        (Real.rpow_pos_of_pos zero_lt_two t).ne', (Real.rpow_pos_of_pos hx t).ne']

private lemma gamma_add_one_ge_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    (1 : ℝ) ≤ Real.Gamma (t + 1) := by
  rcases ht.eq_or_lt with rfl | ht1
  · norm_num
  · have hs := Real.convexOn_Gamma.slope_mono_adjacent (show (0 : ℝ) < 1 by norm_num)
      (by linarith : (0 : ℝ) < t + 1) (show (1 : ℝ) < 2 by norm_num) (by linarith : (2 : ℝ) < t + 1)
    rw [Real.Gamma_one, show Real.Gamma 2 = 1 by simp, sub_self, zero_div,
      le_div_iff₀ (by linarith)] at hs; linarith

private lemma gamma_add_one_monoOn_Ici_one :
    MonotoneOn (fun t : ℝ ↦ Real.Gamma (t + 1)) (Ici (1 : ℝ)) := by
  intro a (ha : 1 ≤ a) b (hb : 1 ≤ b) hab
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  · have hs := Real.convexOn_Gamma.slope_mono_adjacent (show (0 : ℝ) < 1 by norm_num)
      (by linarith : (0 : ℝ) < b + 1) (by linarith : (1 : ℝ) < a + 1)
      (by linarith : a + 1 < b + 1)
    rw [Real.Gamma_one] at hs
    have := (div_nonneg (by linarith [gamma_add_one_ge_one_of_one_le ha]) (by linarith)).trans hs
    rw [le_div_iff₀ (by linarith)] at this; linarith

private lemma factorial_le_gamma_add_one {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : (i : ℝ) ≤ t) :
    (i.factorial : ℝ) ≤ Real.Gamma (t + 1) := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  rw [← (by exact_mod_cast Real.Gamma_nat_eq_factorial i :
    Real.Gamma ((i : ℝ) + 1) = (i.factorial : ℝ))]
  exact gamma_add_one_monoOn_Ici_one hi1 (hi1.trans ht) ht

private lemma continuousOn_rpow_div_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) (Ici (0 : ℝ)) := by
  intro t (ht : 0 ≤ t)
  have hG := (Real.differentiableAt_Gamma (s := t + 1)
    fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  exact ((Real.continuousAt_const_rpow hx.ne').div
    (hG.comp (g := Real.Gamma) (f := fun u : ℝ ↦ u + 1) (x := t)
      (by fun_prop : ContinuousAt (fun u : ℝ ↦ u + 1) t))
    (Real.Gamma_pos_of_pos (by linarith)).ne').continuousWithinAt

private lemma integrableOn_rpow_div_Gamma_Ioc {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) (Ioc 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (((continuousOn_rpow_div_Gamma_add_one hx).mono
      fun _ (ht : _ ∈ Icc 0 b) ↦ ht.1).intervalIntegrable_of_Icc hb)

private lemma integrableOn_rpow_div_Gamma_add_one_Ioi {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) (Ioi (0 : ℝ)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun
      (fun t (ht : 0 < t) ↦ by simp [Real.zero_rpow ht.ne']) measurableSet_Ioi
  · generalize hB_def : ⌈max x 1⌉₊ + 1 = B
    let N : ℕ := 3 * B
    let C : ℝ := ((B : ℝ) ^ (N + 1) / (N.factorial : ℝ)) * Real.exp ((N + 1 : ℕ) : ℝ)
    have hexp : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Ioi (N : ℝ)) :=
      ((integrableOn_exp_neg_Ioi (0 : ℝ)).mono_set (Ioi_subset_Ioi (Nat.cast_nonneg N))).const_mul C
    have htail : IntegrableOn (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) (Ioi (N : ℝ)) := by
      refine hexp.mono' (((continuousOn_rpow_div_Gamma_add_one hx_pos).mono
        (Ioi_subset_Ici (Nat.cast_nonneg N))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (N : ℝ) < t)
      have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg N) ht
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _)
        (Real.Gamma_pos_of_pos (by linarith)).le)]
      let k : ℕ := ⌊t⌋₊
      have hk_ge : N ≤ k := Nat.le_floor ht.le
      have hG_ge := factorial_le_gamma_add_one (show 1 ≤ k by omega) (Nat.floor_le ht_pos.le)
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have hxB : x ≤ (B : ℝ) := (le_max_left x 1).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈max x 1⌉₊ ≤ B by omega)))
      have hpow_le : x ^ t ≤ (B : ℝ) ^ (k + 1) := by
        simpa [← Real.rpow_natCast] using (Real.rpow_le_rpow hx_pos.le hxB ht_pos.le).trans
          (Real.rpow_le_rpow_of_exponent_le hB1 (Nat.lt_floor_add_one t).le)
      have hstep : ∀ m : ℕ, N ≤ m → (B : ℝ) ^ (m + 1) / (m.factorial : ℝ) ≤
          ((B : ℝ) ^ (N + 1) / (N.factorial : ℝ)) * (1 / 3 : ℝ) ^ (m - N) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hm_ge : (3 * (B : ℝ)) ≤ (m : ℝ) + 1 := by
            have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
            dsimp only [N] at this; push_cast at this; linarith
          have hratio : (B : ℝ) / ((m : ℝ) + 1) ≤ 1 / 3 :=
            (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
          rw [show m + 1 - N = (m - N) + 1 by omega, pow_succ (B : ℝ) (m + 1),
            pow_succ (1 / 3 : ℝ), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          calc (B : ℝ) ^ (m + 1) * (B : ℝ) / (((m : ℝ) + 1) * (m.factorial : ℝ))
              = ((B : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * ((B : ℝ) / ((m : ℝ) + 1)) := by
                  simp only [div_eq_mul_inv, mul_inv]; ring
            _ ≤ (((B : ℝ) ^ (N + 1) / (N.factorial : ℝ)) * (1 / 3 : ℝ) ^ (m - N)) * (1 / 3) :=
                  mul_le_mul ih hratio (by positivity) (by positivity)
            _ = _ := by ring
      have h13 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      have hthird : (1 / 3 : ℝ) ^ (k - N) ≤ Real.exp ((N + 1 : ℕ) : ℝ) * Real.exp (-t) := by
        calc (1 / 3 : ℝ) ^ (k - N) ≤ (Real.exp (-1)) ^ (k - N) :=
              pow_le_pow_left₀ (by norm_num) h13 _
          _ = Real.exp (-((k - N : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp ((N + 1 : ℕ) : ℝ) * Real.exp (-t) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              rw [Nat.cast_sub hk_ge]; push_cast; linarith [Nat.lt_floor_add_one t]
      calc x ^ t / Real.Gamma (t + 1)
          ≤ (B : ℝ) ^ (k + 1) / (k.factorial : ℝ) :=
            div_le_div₀ (by positivity) hpow_le (by positivity) hG_ge
        _ ≤ ((B : ℝ) ^ (N + 1) / (N.factorial : ℝ)) * (1 / 3 : ℝ) ^ (k - N) := hstep k hk_ge
        _ ≤ C * Real.exp (-t) := by
            dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hthird (by positivity)
    simpa [Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg N)] using
      (integrableOn_rpow_div_Gamma_Ioc hx_pos (Nat.cast_nonneg N)).union htail

/-- Identity `E(x, z) = ν(x) - ν(x, z)` for `0 ≤ x` and `0 ≤ z` (lines 486–487). -/
theorem incompleteNu_eq_nu_sub_upperNu {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    incompleteNu x z = nu x - upperNu x z := by
  have hint := integrableOn_rpow_div_Gamma_add_one_Ioi hx
  rw [incompleteNu_def, nu_def, upperNu_def, intervalIntegral.integral_of_le hz,
    ← Ioc_union_Ioi_eq_Ioi hz, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hz))]
  ring

/-- Identity `ν(x) = μ(x, 0, 0)` (line 490). -/
theorem nu_eq_muThreeVar (x : ℝ) : nu x = muThreeVar x 0 0 := by
  rw [nu_def, muThreeVar_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Real.rpow_zero]

/-- Identity `ν(x, z) = μ(x, 0, z)` (line 490). -/
theorem upperNu_eq_muThreeVar (x z : ℝ) : upperNu x z = muThreeVar x 0 z := by
  rw [upperNu_def, muThreeVar_def]
  have hshift : ∫ t in Ioi z, x ^ t / Real.Gamma (t + 1) =
      ∫ t in Ioi (0 : ℝ), x ^ (z + t) / Real.Gamma (z + t + 1) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self ((Ioi z).indicator fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; by_cases ht : 0 < t
    · rw [indicator_of_mem (by simp [mem_Ioi]; linarith : t + z ∈ Ioi z),
        indicator_of_mem (mem_Ioi.mpr ht)]; ring_nf
    · rw [indicator_of_notMem (by simp [mem_Ioi]; linarith : t + z ∉ Ioi z),
        indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
  rw [hshift]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Real.rpow_zero]

/-- Continuous geometric integral `G(x, y) = ∫_0^y x^t dt = (x^y - 1) / log x` for `1 < x`
(Remark, line 476). -/
theorem integral_rpow_const_left {x : ℝ} (hx : 1 < x) (y : ℝ) :
    ∫ t in (0 : ℝ)..y, x ^ t = (x ^ y - 1) / Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt (fun u : ℝ ↦ x ^ u / Real.log x) (x ^ t) t :=
    fun t _ ↦ ((hasDerivAt_id t).const_rpow hx0).div_const (Real.log x) |>.congr_deriv
      (by simp [mul_div_cancel_left₀ _ (Real.log_pos hx).ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hx0.ne').intervalIntegrable 0 y)]
  simp [Real.rpow_zero, sub_div]

/-- Asymptotic negligibility `lim_{x → ∞} ((x^y - 1) / log x) / ((x^{y+1} - 1) / (x - 1)) = 0`
for `0 < y` (Remark, lines 478–480). -/
theorem tendsto_geometric_integral_div_sum {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ ((x ^ y - 1) / Real.log x) / ((x ^ (y + 1) - 1) / (x - 1)))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := Real.one_le_rpow hx.le hy.le
    have := Real.one_le_rpow hx.le (by linarith : 0 ≤ y + 1)
    have := Real.log_pos hx; positivity
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx1 : 1 < x := by linarith
    have hxy : 1 ≤ x ^ y := Real.one_le_rpow hx1.le hy.le
    have hxy1 : 1 < x ^ (y + 1) := Real.one_lt_rpow hx1 (by linarith)
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hpow : x ^ (y + 1) = x ^ y * x := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hfrac : (x ^ y - 1) * (x - 1) / (x ^ (y + 1) - 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by nlinarith)
    calc ((x ^ y - 1) / Real.log x) / ((x ^ (y + 1) - 1) / (x - 1))
        = ((x ^ y - 1) * (x - 1) / (x ^ (y + 1) - 1)) * (Real.log x)⁻¹ := by
          field_simp [hlog.ne', (show x - 1 ≠ 0 by linarith),
            (show x ^ (y + 1) - 1 ≠ 0 by linarith)]
      _ ≤ (Real.log x)⁻¹ := by nlinarith [inv_nonneg.mpr hlog.le]

/-- Gamma-function form `e_n(x) = ∑_{k=0}^n x^k / Γ(k + 1)` of the truncated exponential
(Remark, line 471). -/
theorem truncExp_eq_sum_inv_Gamma (n : ℕ) (x : ℝ) :
    truncExp n x = ∑ k ∈ Finset.range (n + 1), x ^ k / Real.Gamma ((k : ℝ) + 1) := by
  rw [truncExp_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← (by exact_mod_cast Real.Gamma_nat_eq_factorial k :
      Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ))]

/-- Convergence `\lim_{z \to \infty} E(x, z) = \nu(x)` for `0 ≤ x` (Remark, line 472). -/
theorem tendsto_incompleteNu_atTop {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (incompleteNu x) atTop (𝓝 (nu x)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_rpow_div_Gamma_add_one_Ioi hx) tendsto_id

/-! ### Minimum of `Γ(t + 1)` on `[0, ∞)` (Lines 604–605) -/

/-- Existence of a global minimizer `a ∈ (0, 1)` of `t ↦ Γ(t + 1)` on `[0, ∞)` (line 604). -/
theorem exists_gammaMinPoint :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      IsMinOn (fun t : ℝ ↦ Real.Gamma (t + 1)) (Set.Ici (0 : ℝ)) a := by
  obtain ⟨x, hx, hmin⟩ := Real.exists_isMinOn_Gamma_Ioi
  refine ⟨x - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun t (ht : 0 ≤ t) ↦ ?_⟩
  dsimp only; rw [sub_add_cancel]; exact hmin (show 0 < t + 1 by linarith)

private lemma gammaMinVal_eq_Gamma_add_one {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (fun t : ℝ ↦ Real.Gamma (t + 1)) (Set.Ici (0 : ℝ)) a) :
    gammaMinVal = Real.Gamma (a + 1) := by
  have hlow : ∀ y ∈ (fun t : ℝ ↦ Real.Gamma (t + 1)) '' Set.Ici (0 : ℝ),
      Real.Gamma (a + 1) ≤ y := by rintro _ ⟨t, ht, rfl⟩; exact hmin ht
  exact le_antisymm (csInf_le ⟨_, hlow⟩ ⟨a, ha.1.le, rfl⟩) (le_csInf ⟨_, ⟨a, ha.1.le, rfl⟩⟩ hlow)

/-- Global lower bound `m ≤ Γ(t + 1)` for all `0 ≤ t`. -/
theorem gammaMinVal_le_Gamma_add_one {t : ℝ} (ht : 0 ≤ t) :
    gammaMinVal ≤ Real.Gamma (t + 1) := by
  obtain ⟨a, ha, hmin⟩ := exists_gammaMinPoint
  rw [gammaMinVal_eq_Gamma_add_one ha hmin]; exact hmin ht

/-- Elementary lower bound `1 / 2 ≤ m = \inf_{t ≥ 0} Γ(t + 1)` (used in Theorem `\label{50124a}`).
-/
theorem half_le_gammaMinVal : (1 / 2 : ℝ) ≤ gammaMinVal := by
  obtain ⟨a, ha, hmin⟩ := exists_gammaMinPoint
  rw [gammaMinVal_eq_Gamma_add_one ha hmin]
  have ha1 : 0 < a + 1 := by linarith [ha.1]
  have hG : Real.Gamma (a + 1) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ a := by
    simpa [add_sub_cancel_right] using Real.Gamma_eq_integral ha1
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ a) (Ioi (0 : ℝ)) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent ha1
  have hcont_ue : Continuous (fun u : ℝ ↦ u * Real.exp (-u)) :=
    continuous_id.mul (Real.continuous_exp.comp continuous_neg)
  rw [hG, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h1 : 1 - 2 * Real.exp (-1) ≤ ∫ u in Ioc (0 : ℝ) 1, Real.exp (-u) * u ^ a := by
    have hanti : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun v : ℝ ↦ -(v + 1) * Real.exp (-v)) (u * Real.exp (-u)) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun v : ℝ ↦ -(v + 1)) (-1) u := by
        simpa using ((hasDerivAt_id u).add_const (1 : ℝ)).const_mul (-1 : ℝ)
      have hd2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      convert hd1.mul hd2 using 1; ring
    have heval : ∫ u in Ioc (0 : ℝ) 1, u * Real.exp (-u) = 1 - 2 * Real.exp (-1) := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont_ue.intervalIntegrable 0 1)]
      simp; ring
    rw [← heval]
    refine setIntegral_mono_on hcont_ue.integrableOn_Ioc
      (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u (hu : u ∈ Ioc 0 1) ↦ ?_
    have hpow := Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 ha.2.le
    rw [Real.rpow_one] at hpow
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-u)).le
  have h2 : Real.exp (-1) ≤ ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ a := by
    rw [← integral_exp_neg_Ioi (1 : ℝ)]
    exact setIntegral_mono_on
      ((integrableOn_exp_neg_Ioi (0 : ℝ)).mono_set (Ioi_subset_Ioi zero_le_one))
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun u (hu : 1 < u) ↦ by
        simpa using
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hu.le ha.1.le) (Real.exp_pos (-u)).le
  have : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  linarith

/-- Positivity `0 < m` of the minimum value of `Γ(t + 1)` on `[0, ∞)`. -/
theorem gammaMinVal_pos : 0 < gammaMinVal :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le half_le_gammaMinVal

/-- Strict upper bound `m < 1` since `Γ(3/2) < 1`. -/
theorem gammaMinVal_lt_one : gammaMinVal < 1 := by
  have h : Real.Gamma ((1 / 2 : ℝ) + 1) < 1 := by
    convert Real.Gamma_three_div_two_lt_one using 2; norm_num
  exact (gammaMinVal_le_Gamma_add_one (by norm_num)).trans_lt h

/-- Upper bound `m ≤ 1` since `Γ(1) = 1`. -/
theorem gammaMinVal_le_one : gammaMinVal ≤ 1 := gammaMinVal_lt_one.le

/-! ### Comparison Bounds for `E(x, z)`, `ν(x)`, and `ρ(x, y, n)` (Lines 608–686) -/

private lemma unit_intervalIntegrable_rpow_div_Gamma {x : ℝ} (hx : 0 < x) (i : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) volume (i : ℝ) ((i : ℝ) + 1) := by
  refine ((continuousOn_rpow_div_Gamma_add_one hx).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)]
  exact fun t ht ↦ (Nat.cast_nonneg (α := ℝ) i).trans ht.1

private lemma integral_zero_nat_split_one (f : ℝ → ℝ)
    (hf : ∀ i : ℕ, IntervalIntegrable f volume (i : ℝ) ((i : ℝ) + 1)) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..(N : ℝ), f t =
      (∫ t in (0 : ℝ)..1, f t) + ∑ i ∈ Finset.Ico 1 N, ∫ t in (i : ℝ)..((i : ℝ) + 1), f t := by
  have hboth : ∀ M : ℕ, IntervalIntegrable f volume (0 : ℝ) (M : ℝ) ∧
      ∫ t in (0 : ℝ)..(M : ℝ), f t = ∑ i ∈ Finset.range M, ∫ t in (i : ℝ)..((i : ℝ) + 1), f t := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.cast_add, Nat.cast_one, Finset.sum_range_succ, ← ih.2]
      exact ⟨ih.1.trans (hf M),
        (intervalIntegral.integral_add_adjacent_intervals ih.1 (hf M)).symm⟩
  rw [(hboth N).2, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN]; simp

private lemma const_le_unit_integral {f : ℝ → ℝ} {i : ℕ} {c : ℝ}
    (hf : IntervalIntegrable f volume (i : ℝ) ((i : ℝ) + 1))
    (h : ∀ t ∈ Icc (i : ℝ) ((i : ℝ) + 1), c ≤ f t) : c ≤ ∫ t in (i : ℝ)..((i : ℝ) + 1), f t := by
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hf h

private lemma unit_integral_le_const {f : ℝ → ℝ} {i : ℕ} {c : ℝ}
    (hf : IntervalIntegrable f volume (i : ℝ) ((i : ℝ) + 1))
    (h : ∀ t ∈ Icc (i : ℝ) ((i : ℝ) + 1), f t ≤ c) : ∫ t in (i : ℝ)..((i : ℝ) + 1), f t ≤ c := by
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using
    intervalIntegral.integral_mono_on (by linarith) hf intervalIntegrable_const h

private lemma gamma_add_one_le_one_of_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.Gamma (t + 1) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 2 by norm_num) (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  rw [show (1 - t) • (1 : ℝ) + t • (2 : ℝ) = t + 1 by simp; ring,
    Real.Gamma_one, show Real.Gamma 2 = 1 by simp] at hconv; simpa using hconv

private lemma gamma_add_one_le_succ_factorial {i : ℕ} (_hi : 1 ≤ i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (i : ℝ) + 1) : Real.Gamma (t + 1) ≤ ((i + 1).factorial : ℝ) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (gamma_add_one_le_one_of_Icc ht0 ht1).trans
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (i + 1)))
  · have hG : Real.Gamma (((i : ℝ) + 1) + 1) = ((i + 1).factorial : ℝ) := by
      have := Real.Gamma_nat_eq_factorial (i + 1); push_cast at this; exact this
    rw [← hG]
    exact gamma_add_one_monoOn_Ici_one ht1.le
      (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])) ht

private lemma incompleteNu_mono {x a b : ℝ} (hx0 : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    incompleteNu x a ≤ incompleteNu x b := by
  have hf0a : IntervalIntegrable (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) volume 0 a :=
    ((continuousOn_rpow_div_Gamma_add_one hx0).mono
      fun _ (ht : _ ∈ Icc 0 a) ↦ ht.1).intervalIntegrable_of_Icc ha
  have hfab : IntervalIntegrable (fun t : ℝ ↦ x ^ t / Real.Gamma (t + 1)) volume a b :=
    ((continuousOn_rpow_div_Gamma_add_one hx0).mono
      fun _ (ht : _ ∈ Icc a b) ↦ ha.trans ht.1).intervalIntegrable_of_Icc hab
  rw [incompleteNu_def, incompleteNu_def,
    ← intervalIntegral.integral_add_adjacent_intervals hf0a hfab]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun t ht ↦
    div_nonneg (Real.rpow_nonneg hx0.le t) (Real.Gamma_pos_of_pos (by linarith [ha.trans ht.1])).le)

private lemma ceil_ge_two_of_two_le_floor {z : ℝ} (hz : 2 ≤ ⌊z⌋₊) : 2 ≤ ⌈z⌉₊ := by
  have hz0 : 0 ≤ z := zero_le_one.trans (Nat.floor_pos.mp (by omega))
  exact Nat.cast_le.mp ((Nat.cast_le.mpr hz : (2 : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans
    ((Nat.floor_le hz0).trans (Nat.le_ceil z)))

private lemma incompleteNu_nat_eq_sum {x : ℝ} (hx0 : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    incompleteNu x (N : ℝ) = (∫ t in (0 : ℝ)..1, x ^ t / Real.Gamma (t + 1)) +
      ∑ i ∈ Finset.Ico 1 N, ∫ t in (i : ℝ)..((i : ℝ) + 1), x ^ t / Real.Gamma (t + 1) := by
  rw [incompleteNu_def,
    integral_zero_nat_split_one _ (unit_intervalIntegrable_rpow_div_Gamma hx0) hN]

private lemma le_incompleteNu_of_unit_bounds {x z c0 : ℝ} {c : ℕ → ℝ} (hx0 : 0 < x)
    (hz : 2 ≤ ⌊z⌋₊) (h0 : c0 ≤ ∫ t in (0 : ℝ)..1, x ^ t / Real.Gamma (t + 1))
    (hi : ∀ i ∈ Finset.Ico 1 ⌊z⌋₊,
      c i ≤ ∫ t in (i : ℝ)..((i : ℝ) + 1), x ^ t / Real.Gamma (t + 1)) :
    c0 + ∑ i ∈ Finset.Ico 1 ⌊z⌋₊, c i ≤ incompleteNu x z := by
  have hz0 : 0 ≤ z := zero_le_one.trans (Nat.floor_pos.mp (by omega))
  have hsplit := (incompleteNu_nat_eq_sum hx0 (by omega : 1 ≤ ⌊z⌋₊)).symm.trans_le
    (incompleteNu_mono hx0 (Nat.cast_nonneg _) (Nat.floor_le hz0))
  linarith [add_le_add h0 (Finset.sum_le_sum hi)]

private lemma incompleteNu_le_of_unit_bounds {x z c0 : ℝ} {c : ℕ → ℝ} (hx0 : 0 < x)
    (hz : 2 ≤ ⌊z⌋₊) (h0 : ∫ t in (0 : ℝ)..1, x ^ t / Real.Gamma (t + 1) ≤ c0)
    (hi : ∀ i ∈ Finset.Ico 1 ⌈z⌉₊,
      ∫ t in (i : ℝ)..((i : ℝ) + 1), x ^ t / Real.Gamma (t + 1) ≤ c i) :
    incompleteNu x z ≤ c0 + ∑ i ∈ Finset.Ico 1 ⌈z⌉₊, c i := by
  have hz0 : 0 ≤ z := zero_le_one.trans (Nat.floor_pos.mp (by omega))
  have hM2 := ceil_ge_two_of_two_le_floor hz
  have hsplit := (incompleteNu_mono hx0 hz0 (Nat.le_ceil z)).trans_eq
    (incompleteNu_nat_eq_sum hx0 (by omega : 1 ≤ ⌈z⌉₊))
  linarith [add_le_add h0 (Finset.sum_le_sum hi)]

private lemma truncExp_sub_one_eq_add_sum (x : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    truncExp m x - 1 = x + ∑ i ∈ Finset.Ico 1 m, x ^ (i + 1) / ((i + 1).factorial : ℝ) := by
  rw [truncExp_def, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
    Finset.sum_eq_sum_Ico_succ_bot (show 1 < m + 1 by omega),
    ← Finset.sum_Ico_add' (fun k ↦ x ^ k / (k.factorial : ℝ)) 1 m 1]
  simp

private lemma one_div_gm_add_sum_eq (x : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    1 / gammaMinVal + ∑ i ∈ Finset.Ico 1 M, x ^ i / (i.factorial : ℝ) =
      truncExp (M - 1) x + (1 - gammaMinVal) / gammaMinVal := by
  rw [truncExp_def, show (M - 1) + 1 = M by omega, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  field_simp [gammaMinVal_pos.ne']; ring

private lemma tendsto_add_nat (c : ℕ) : Tendsto (fun k : ℕ ↦ k + c) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ hn ↦ by omega⟩

private lemma tendsto_sub_one_nat : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b + 1, fun _ hn ↦ by omega⟩

private lemma tendsto_truncExp_comp {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ truncExp (f n) x) atTop (𝓝 (Real.exp x)) := by
  have hsum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, x ^ k / (k.factorial : ℝ)) atTop
      (𝓝 (Real.exp x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  simpa only [Function.comp_def, truncExp_def] using hsum.comp ((tendsto_add_nat 1).comp hf)

private lemma truncExp_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : truncExp m x ≤ Real.exp x := by
  rw [truncExp_def, Real.exp_eq_exp_ℝ]
  exact sum_le_hasSum (Finset.range (m + 1)) (fun k _ ↦ by positivity)
    (NormedSpace.expSeries_div_hasSum_exp x)

private lemma truncExp_mono_nat {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    truncExp a x ≤ truncExp b x := by
  rw [truncExp_def, truncExp_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hab)) (fun k _ _ ↦ by positivity)

private lemma one_le_truncExp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 1 ≤ truncExp m x := by
  simpa [truncExp_def] using truncExp_mono_nat hx (Nat.zero_le m)

private lemma nu_bounds_of_nat_bounds {x A B : ℝ} (hx : 0 ≤ x)
    (hlo : ∀ n : ℕ, 2 ≤ n → A * (truncExp n x - 1) ≤ incompleteNu x (n : ℝ))
    (hhi : ∀ n : ℕ, 2 ≤ n →
      incompleteNu x (n : ℝ) ≤ B * (truncExp (n - 1) x + (1 - gammaMinVal) / gammaMinVal)) :
    A * (Real.exp x - 1) ≤ nu x ∧
      nu x ≤ B * (Real.exp x + (1 - gammaMinVal) / gammaMinVal) := by
  have hnu : Tendsto (fun k : ℕ ↦ incompleteNu x ((k + 2 : ℕ) : ℝ)) atTop (𝓝 (nu x)) :=
    (tendsto_incompleteNu_atTop hx).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_nat 2))
  exact ⟨le_of_tendsto_of_tendsto'
      (((tendsto_truncExp_comp (tendsto_add_nat 2) x).sub_const 1).const_mul A) hnu
      (fun k ↦ hlo (k + 2) (by omega)),
    le_of_tendsto_of_tendsto' hnu
      (((tendsto_truncExp_comp (tendsto_add_nat 1) x).add_const
        ((1 - gammaMinVal) / gammaMinVal)).const_mul B)
      (fun k ↦ by have h := hhi (k + 2) (by omega); rwa [show k + 2 - 1 = k + 1 by omega] at h)⟩

private lemma incompleteNu_upper_of_Icc_bounds {x z : ℝ} (hx0 : 0 < x) (hz : 2 ≤ ⌊z⌋₊)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, x ^ t ≤ max 1 x)
    (hi : ∀ i ∈ Finset.Ico 1 ⌈z⌉₊, ∀ t ∈ Icc (i : ℝ) ((i : ℝ) + 1),
      x ^ t ≤ max (x ^ i) (x ^ (i + 1))) :
    incompleteNu x z ≤ max 1 x / gammaMinVal +
      ∑ i ∈ Finset.Ico 1 ⌈z⌉₊, max (x ^ i) (x ^ (i + 1)) / (i.factorial : ℝ) := by
  have hf_int := unit_intervalIntegrable_rpow_div_Gamma hx0
  refine incompleteNu_le_of_unit_bounds hx0 hz ?_ fun i hi' ↦ unit_integral_le_const (hf_int i)
    fun t ht ↦ div_le_div₀ (by positivity) (hi i hi' t ht) (by positivity)
      (factorial_le_gamma_add_one (Finset.mem_Ico.mp hi').1 ht.1)
  simpa only [Nat.cast_zero, zero_add] using unit_integral_le_const (hf_int 0) fun t ht ↦ by
    simp only [Nat.cast_zero, zero_add] at ht
    exact div_le_div₀ (by positivity) (h0 t ht) gammaMinVal_pos (gammaMinVal_le_Gamma_add_one ht.1)

private lemma lower_incompleteNu_of_Icc_bounds {x z : ℝ} (hx0 : 0 < x) (hz : 2 ≤ ⌊z⌋₊)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, min 1 x ≤ x ^ t)
    (hi : ∀ i ∈ Finset.Ico 1 ⌊z⌋₊, ∀ t ∈ Icc (i : ℝ) ((i : ℝ) + 1),
      min (x ^ i) (x ^ (i + 1)) ≤ x ^ t) :
    min 1 x + ∑ i ∈ Finset.Ico 1 ⌊z⌋₊, min (x ^ i) (x ^ (i + 1)) / ((i + 1).factorial : ℝ) ≤
      incompleteNu x z := by
  have hf_int := unit_intervalIntegrable_rpow_div_Gamma hx0
  refine le_incompleteNu_of_unit_bounds hx0 hz ?_ fun i hi' ↦ const_le_unit_integral (hf_int i)
    fun t ht ↦ div_le_div₀ (by positivity) (hi i hi' t ht)
      (Real.Gamma_pos_of_pos (by linarith [ht.1]))
      (gamma_add_one_le_succ_factorial (Finset.mem_Ico.mp hi').1
        ((Nat.cast_nonneg (α := ℝ) i).trans ht.1) ht.2)
  simpa only [Nat.cast_zero, zero_add] using const_le_unit_integral (hf_int 0) fun t ht ↦ by
    simp only [Nat.cast_zero, zero_add] at ht
    have hGt := gamma_add_one_le_one_of_Icc ht.1 ht.2
    have hmin := h0 t ht
    rw [le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith [ht.1]))]
    nlinarith [show (0 : ℝ) ≤ min 1 x from le_min zero_le_one hx0.le]

/-- Proposition `\label{20124}`(a): upper and lower truncated-exponential bounds on `E(x, z)`
for `1 ≤ x` and `2 ≤ ⌊z⌋₊`. -/
theorem prop_20124_a {x z : ℝ} (hx : 1 ≤ x) (hz : 2 ≤ ⌊z⌋₊) :
    (1 / x) * (truncExp ⌊z⌋₊ x - 1) ≤ incompleteNu x z ∧
      incompleteNu x z ≤ x * (truncExp (⌈z⌉₊ - 1) x + (1 - gammaMinVal) / gammaMinVal) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  refine ⟨?_, ?_⟩
  · have hlo := lower_incompleteNu_of_Icc_bounds hx0 hz
      (fun t ht ↦ (min_le_left 1 x).trans (Real.one_le_rpow hx ht.1))
      (fun i _ t ht ↦ (min_le_left _ _).trans (show x ^ i ≤ x ^ t by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx ht.1))
    rw [min_eq_left hx, Finset.sum_congr rfl fun i _ ↦
      by rw [min_eq_left (pow_le_pow_right₀ hx (Nat.le_succ i))] ] at hlo
    rwa [show (1 / x) * (truncExp ⌊z⌋₊ x - 1) =
        1 + ∑ i ∈ Finset.Ico 1 ⌊z⌋₊, x ^ i / ((i + 1).factorial : ℝ) by
      rw [truncExp_sub_one_eq_add_sum x hz, mul_add, one_div_mul_cancel hx0.ne', Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; field_simp [hx0.ne'] ]
  · have hup := incompleteNu_upper_of_Icc_bounds hx0 hz
      (fun t ht ↦ (by simpa using Real.rpow_le_rpow_of_exponent_le hx ht.2 : x ^ t ≤ x).trans
        (le_max_right 1 x))
      (fun i _ t ht ↦ (by simpa [← Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hx ht.2 : x ^ t ≤ x ^ (i + 1)).trans (le_max_right _ _))
    rw [max_eq_right hx, Finset.sum_congr rfl fun i _ ↦
      by rw [max_eq_right (pow_le_pow_right₀ hx (Nat.le_succ i))] ] at hup
    rwa [show x * (truncExp (⌈z⌉₊ - 1) x + (1 - gammaMinVal) / gammaMinVal) =
        x / gammaMinVal + ∑ i ∈ Finset.Ico 1 ⌈z⌉₊, x ^ (i + 1) / (i.factorial : ℝ) by
      rw [← one_div_gm_add_sum_eq x (ceil_ge_two_of_two_le_floor hz), mul_add, Finset.mul_sum,
        show x * (1 / gammaMinVal) = x / gammaMinVal by ring]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring]

/-- Proposition `\label{20124}`(b): upper and lower exponential bounds on `ν(x)` for `1 ≤ x`. -/
theorem prop_20124_b {x : ℝ} (hx : 1 ≤ x) :
    (1 / x) * (Real.exp x - 1) ≤ nu x ∧
      nu x ≤ x * (Real.exp x + (1 - gammaMinVal) / gammaMinVal) :=
  nu_bounds_of_nat_bounds (zero_le_one.trans hx)
    (fun n hn ↦ by simpa using (prop_20124_a (z := (n : ℝ)) hx (by simpa using hn)).1)
    (fun n hn ↦ by simpa using (prop_20124_a (z := (n : ℝ)) hx (by simpa using hn)).2)

/-- Proposition `\label{20124}`(c): upper and lower truncated-exponential bounds on `E(x, z)`
for `0 < x < 1` and `2 ≤ ⌊z⌋₊`. -/
theorem prop_20124_c {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hz : 2 ≤ ⌊z⌋₊) :
    truncExp ⌊z⌋₊ x - 1 ≤ incompleteNu x z ∧
      incompleteNu x z ≤ truncExp (⌈z⌉₊ - 1) x + (1 - gammaMinVal) / gammaMinVal := by
  refine ⟨?_, ?_⟩
  · have hlo := lower_incompleteNu_of_Icc_bounds hx0 hz
      (fun t ht ↦ (min_le_right 1 x).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le ht.2 : x ≤ x ^ t))
      (fun i _ t ht ↦ (min_le_right _ _).trans (show x ^ (i + 1) ≤ x ^ t by
        simpa [← Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le ht.2))
    rwa [min_eq_right hx1.le, Finset.sum_congr rfl fun i _ ↦
      by rw [min_eq_right (pow_le_pow_of_le_one hx0.le hx1.le (Nat.le_succ i))],
      ← truncExp_sub_one_eq_add_sum x hz] at hlo
  · have hup := incompleteNu_upper_of_Icc_bounds hx0 hz
      (fun t ht ↦ (Real.rpow_le_one hx0.le hx1.le ht.1).trans (le_max_left 1 x))
      (fun i _ t ht ↦ (by simpa [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le ht.1 : x ^ t ≤ x ^ i).trans (le_max_left _ _))
    rwa [max_eq_left hx1.le, Finset.sum_congr rfl fun i _ ↦
      by rw [max_eq_left (pow_le_pow_of_le_one hx0.le hx1.le (Nat.le_succ i))],
      one_div_gm_add_sum_eq x (ceil_ge_two_of_two_le_floor hz)] at hup

/-- Proposition `\label{20124}`(d): upper and lower exponential bounds on `ν(x)` for
`0 < x < 1`. -/
theorem prop_20124_d {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp x - 1 ≤ nu x ∧ nu x ≤ Real.exp x + (1 - gammaMinVal) / gammaMinVal := by
  simpa only [one_mul] using nu_bounds_of_nat_bounds (A := 1) (B := 1) hx0.le
    (fun n hn ↦ by simpa using (prop_20124_c (z := (n : ℝ)) hx0 hx1 (by simpa using hn)).1)
    (fun n hn ↦ by simpa using (prop_20124_c (z := (n : ℝ)) hx0 hx1 (by simpa using hn)).2)

private lemma rho_and_rTilde_eq {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    rho x y n = x ^ n * incompleteNu (y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) ((n - 1 : ℕ) : ℝ) ∧
      rTilde x y n = x ^ n * truncExp (n - 1) (y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) := by
  refine ⟨?_, rTilde_eq_mul_truncExp x y hn hx.ne'⟩
  simpa [Nat.cast_sub hn, Real.rpow_natCast] using
    rho_eq_rpow_mul_incompleteNu hx hy (Nat.one_le_cast.mpr hn)

/-- Theorem `\label{40124b}`(a): comparison bounds between `ρ(x, y, n)` and `\widetilde{r}(x, y, n)`
when `2x ≤ y(n - 1)^2` and `3 ≤ n`. -/
theorem thm_40124b_a {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {n : ℕ} (hn : 3 ≤ n)
    (hxy : 2 * x ≤ y * ((n - 1 : ℕ) : ℝ) ^ 2) :
    (2 * x / (y * ((n - 1 : ℕ) : ℝ) ^ 2)) * (rTilde x y n - x ^ n) ≤ rho x y n ∧
      rho x y n ≤ (y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) *
        (rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * x ^ n) := by
  set w : ℝ := y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)
  have hw1 : 1 ≤ w := (one_le_div (by positivity)).mpr hxy
  obtain ⟨hrho, hrt⟩ := rho_and_rTilde_eq hx hy (by omega : 1 ≤ n)
  have hprop := prop_20124_a hw1 (by simp; omega : 2 ≤ ⌊((n - 1 : ℕ) : ℝ)⌋₊)
  simp only [Nat.floor_natCast, Nat.ceil_natCast] at hprop
  have hy_pos : 0 < y * ((n - 1 : ℕ) : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hxy
  have hup := hprop.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (truncExp_mono_nat (zero_le_one.trans hw1) (Nat.sub_le _ _)) _) (zero_le_one.trans hw1))
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hprop.1 (pow_nonneg hx.le n)
    rwa [← hrho, show x ^ n * ((1 / w) * (truncExp (n - 1) w - 1)) =
      (2 * x / (y * ((n - 1 : ℕ) : ℝ) ^ 2)) * (rTilde x y n - x ^ n) by
        rw [hrt]; dsimp only [w]; field_simp [hy_pos.ne', hx.ne'] ] at h1
  · have h2 := mul_le_mul_of_nonneg_left hup (pow_nonneg hx.le n)
    rwa [← hrho, show x ^ n * (w * (truncExp (n - 1) w + (1 - gammaMinVal) / gammaMinVal)) =
      (y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) *
        (rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * x ^ n) by
          rw [hrt]; dsimp only [w]; ring] at h2

private lemma tendsto_rho_sq_two_mul_div_pow {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ rho (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n / ((n - 1 : ℕ) : ℝ) ^ (2 * n))
      atTop (𝓝 (nu y)) := by
  refine ((tendsto_incompleteNu_atTop hy).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_sub_one_nat)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have hpos1 : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [hk1, Function.comp_apply]
  rw [(rho_and_rTilde_eq (sq_pos_of_pos hpos1) (by positivity) (by omega : 1 ≤ k + 2)).1,
    hk1, ← pow_mul, show 2 * y * ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) = y by
      field_simp [hpos1.ne'], mul_div_cancel_left₀ _ (pow_ne_zero _ hpos1.ne')]

/-- Theorem `\label{40124b}`(b): limit and exponential bounds for `1 ≤ y`. -/
theorem thm_40124b_b {y : ℝ} (hy : 1 ≤ y) :
    Tendsto (fun n : ℕ ↦ rho (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n / ((n - 1 : ℕ) : ℝ) ^ (2 * n))
      atTop (𝓝 (nu y)) ∧ (1 / y) * (Real.exp y - 1) ≤ nu y ∧
      nu y ≤ y * (Real.exp y + (1 - gammaMinVal) / gammaMinVal) :=
  ⟨tendsto_rho_sq_two_mul_div_pow (zero_le_one.trans hy), prop_20124_b hy⟩

/-- Theorem `\label{40124b}`(c): comparison bounds between `ρ(x, y, n)` and `\widetilde{r}(x, y, n)`
when `y(n - 1)^2 < 2x` and `3 ≤ n`. -/
theorem thm_40124b_c {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {n : ℕ} (hn : 3 ≤ n)
    (hxy : y * ((n - 1 : ℕ) : ℝ) ^ 2 < 2 * x) :
    rTilde x y n - x ^ n ≤ rho x y n ∧
      rho x y n ≤ rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * x ^ n := by
  set w : ℝ := y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)
  have hpos1 : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw0 : 0 < w := by dsimp only [w]; positivity
  obtain ⟨hrho, hrt⟩ := rho_and_rTilde_eq hx hy.le (by omega : 1 ≤ n)
  have hprop := prop_20124_c hw0 ((div_lt_one (by positivity)).mpr hxy)
    (by simp; omega : 2 ≤ ⌊((n - 1 : ℕ) : ℝ)⌋₊)
  simp only [Nat.floor_natCast, Nat.ceil_natCast] at hprop
  have hup := hprop.2.trans (add_le_add_left (truncExp_mono_nat hw0.le (Nat.sub_le _ _)) _)
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hprop.1 (pow_nonneg hx.le n)
    rwa [← hrho, show x ^ n * (truncExp (n - 1) w - 1) = rTilde x y n - x ^ n by rw [hrt]; ring]
      at h1
  · have h2 := mul_le_mul_of_nonneg_left hup (pow_nonneg hx.le n)
    rwa [← hrho, show x ^ n * (truncExp (n - 1) w + (1 - gammaMinVal) / gammaMinVal) =
      rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * x ^ n by rw [hrt]; ring] at h2

/-- Theorem `\label{40124b}`(d): limit and exponential bounds for `0 < y < 1`. -/
theorem thm_40124b_d {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun n : ℕ ↦ rho (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n / ((n - 1 : ℕ) : ℝ) ^ (2 * n))
      atTop (𝓝 (nu y)) ∧ Real.exp y - 1 ≤ nu y ∧
      nu y ≤ Real.exp y + (1 - gammaMinVal) / gammaMinVal :=
  ⟨tendsto_rho_sq_two_mul_div_pow hy0.le, prop_20124_d hy0 hy1⟩

/-! ### Asymptotic Bounds and Limits for `ρ(x, y, n)` (Lines 688–726) -/

private lemma rho_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ rho x y n := by
  rw [(rho_and_rTilde_eq hx hy hn).1, incompleteNu_def]
  exact mul_nonneg (pow_nonneg hx.le n) (intervalIntegral.integral_nonneg (Nat.cast_nonneg _)
    fun t ht ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_pos_of_pos (by linarith [ht.1])).le)

private lemma nat_sq_le_four_mul_pred_sq {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 2 ≤ 4 * ((n - 1 : ℕ) : ℝ) ^ 2 := by
  have hle : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Theorem `\label{50124a}`(a): upper bound `x ρ(x, y, n) ≤ n^2 y \widetilde{r}(x, y, n)` for
`3 ≤ n`, `1 ≤ x`, and `2x ≤ (n - 1)^2 y`. -/
theorem thm_50124a_a {x y : ℝ} {n : ℕ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    (hxy : 2 * x ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * y) :
    x * rho x y n ≤ (n : ℝ) ^ 2 * y * rTilde x y n := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpos1 : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy0 : 0 ≤ y := by
    by_contra hy_neg; push Not at hy_neg
    have := mul_neg_of_pos_of_neg (sq_pos_of_pos hpos1) hy_neg; linarith
  have hrt_ge : x ^ n ≤ rTilde x y n := by
    rw [rTilde_eq_mul_truncExp x y (by omega) hx0.ne']
    have := one_le_truncExp (by positivity : 0 ≤ y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) (n - 1)
    nlinarith [pow_nonneg hx0.le n]
  have hrt_nonneg : 0 ≤ rTilde x y n := (pow_nonneg hx0.le n).trans hrt_ge
  have hgm := gammaMinVal_pos
  have hbracket : rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * x ^ n ≤ 2 * rTilde x y n := by
    have h1 : ((1 - gammaMinVal) / gammaMinVal) * x ^ n ≤
        ((1 - gammaMinVal) / gammaMinVal) * rTilde x y n :=
      mul_le_mul_of_nonneg_left hrt_ge (div_nonneg (by linarith [gammaMinVal_le_one]) hgm.le)
    have h2 : (1 / gammaMinVal) * rTilde x y n ≤ 2 * rTilde x y n :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hgm).mpr (by linarith [half_le_gammaMinVal]))
        hrt_nonneg
    have : rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * rTilde x y n =
        (1 / gammaMinVal) * rTilde x y n := by field_simp [hgm.ne']; ring
    linarith
  have hmul_x : x * rho x y n ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * y * rTilde x y n := by
    calc x * rho x y n
        ≤ x * ((y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) *
            (rTilde x y n + ((1 - gammaMinVal) / gammaMinVal) * x ^ n)) :=
          mul_le_mul_of_nonneg_left (thm_40124b_a hx0 hy0 hn (by linarith)).2 hx0.le
      _ ≤ x * ((y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) * (2 * rTilde x y n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbracket (by positivity)) hx0.le
      _ = ((n - 1 : ℕ) : ℝ) ^ 2 * y * rTilde x y n := by field_simp [hx0.ne']
  have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  exact hmul_x.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith [hpos1.le]) hy0) hrt_nonneg)

/-- Theorem `\label{50124a}`(b): asymptotic bound `ρ((n - 1)^2, 2y, n) = O(n^{2n})` as
`n → ∞` for `1 ≤ y`. -/
theorem thm_50124a_b {y : ℝ} (hy : 1 ≤ y) :
    (fun n : ℕ ↦ rho (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (2 * n))) := by
  refine Asymptotics.IsBigO.of_bound (8 * y * Real.exp y) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos1 : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
  have h501 := thm_50124a_a hn (by nlinarith : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2)
    (by nlinarith [hy] : 2 * ((n - 1 : ℕ) : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * (2 * y))
  rw [rTilde_sq_two_mul y n] at h501
  have htr := truncExp_le_exp (zero_le_one.trans hy) (n - 1)
  have htr0 : 0 ≤ truncExp (n - 1) y := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hn_sq := nat_sq_le_four_mul_pred_sq hn
  have hpow_le : ((n - 1 : ℕ) : ℝ) ^ (2 * n) ≤ (n : ℝ) ^ (2 * n) :=
    pow_le_pow_left₀ hpos1.le (Nat.cast_le.mpr (by omega)) _
  rw [Real.norm_of_nonneg (rho_nonneg (sq_pos_of_pos hpos1) (by positivity) (by omega)),
    Real.norm_of_nonneg (by positivity)]
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hpos1)
  calc ((n - 1 : ℕ) : ℝ) ^ 2 * rho (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n
      ≤ (n : ℝ) ^ 2 * (2 * y) * (((n - 1 : ℕ) : ℝ) ^ (2 * n) * truncExp (n - 1) y) := h501
    _ ≤ (4 * ((n - 1 : ℕ) : ℝ) ^ 2) * (2 * y) * ((n : ℝ) ^ (2 * n) * Real.exp y) := by gcongr
    _ = ((n - 1 : ℕ) : ℝ) ^ 2 * ((8 * y * Real.exp y) * (n : ℝ) ^ (2 * n)) := by ring

/-- Theorem `\label{50124a}`(c): asymptotic bound `ρ(1, 2n / (n - 1)^2, n) = O(n e^n)` as
`n → ∞`. -/
theorem thm_50124a_c :
    (fun n : ℕ ↦ rho 1 (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.exp (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos1 : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxy : 2 * (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) := by
    rw [show ((n - 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) = 2 * (n : ℝ) by
      field_simp [hpos1.ne'] ]
    linarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr (by omega)]
  have h501 := thm_50124a_a hn le_rfl hxy
  rw [one_mul, rTilde_eq_mul_truncExp 1 _ (by omega) one_ne_zero, one_pow, one_mul,
    show 2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * 1) = (n : ℝ) by
      field_simp [hpos1.ne'] ] at h501
  have htr := truncExp_le_exp (Nat.cast_nonneg n) (n - 1)
  have htr0 : 0 ≤ truncExp (n - 1) (n : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hdiv : (n : ℝ) ^ 2 / ((n - 1 : ℕ) : ℝ) ^ 2 ≤ 4 :=
    (div_le_iff₀ (sq_pos_of_pos hpos1)).mpr (nat_sq_le_four_mul_pred_sq hn)
  have hcoeff : (n : ℝ) ^ 2 * (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) ≤ 8 * (n : ℝ) := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((n : ℝ) ^ 2), mul_assoc (2 * (n : ℝ)),
      ← div_eq_mul_inv]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_of_nonneg (rho_nonneg zero_lt_one (by positivity) (by omega)),
    Real.norm_of_nonneg (by positivity)]
  calc rho 1 (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) n
      ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) * truncExp (n - 1) (n : ℝ) := h501
    _ ≤ 8 * ((n : ℝ) * Real.exp (n : ℝ)) := by
      have := mul_le_mul hcoeff htr htr0 (by positivity); linarith

/-- Theorem `\label{50124a}`(d): limit `\lim_{n \to \infty} \rho(1, 2 / (n - 1)^2, n) = \nu(1)`. -/
theorem thm_50124a_d :
    Tendsto (fun n : ℕ ↦ rho 1 (2 / ((n - 1 : ℕ) : ℝ) ^ 2) n) atTop (𝓝 (nu 1)) := by
  refine ((tendsto_incompleteNu_atTop zero_le_one).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_sub_one_nat)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have hpos1 : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [hk1, Function.comp_apply]
  rw [(rho_and_rTilde_eq zero_lt_one (by positivity) (by omega : 1 ≤ k + 2)).1,
    hk1, one_pow, one_mul]
  congr 1; field_simp [hpos1.ne']

end Papers.arxiv_2401_10004

end
