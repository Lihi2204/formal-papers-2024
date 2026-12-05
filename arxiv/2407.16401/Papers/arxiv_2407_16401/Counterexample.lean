module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.BandLimitedSinc

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexample to the Unrepaired Section 2 Bound (`Theorem:approxerror`)

Formalizes the Case-1 disproof of the literal `E_1 + E_2` bound in `Theorem:approxerror` of
Kircheis, Potts, and Tasche (*Some remarks on regularized Shannon sampling formulas*,
`arXiv:2407.16401`):

* `tentWindow`: the admissible compactly supported tent window $t \mapsto \max(0, 1 - 2|t|)$
  with explicit Bochner–Fourier transform `bochnerFourier_tentWindow` and `E_1` bound
  `errorConstE1_tentWindow_le`.
* `not_theorem_approxerror` and `not_theorem_approxerror_L2`: refutations of the literal bound
  at $\delta = 3\pi / 4$, $m = 2$, $\varphi = \mathrm{tentWindow}$, and $f = \mathrm{sincShift}\,
  (3\pi / 4)\, (1 / 2)$.

## Source correspondence

* `arxiv.tex`: Section 2 (`Theorem:approxerror`, lines
  230–350, `eq:hatf` at line 318).

## Formalization Notes

The literal statement of `Theorem:approxerror` omits the $2\pi$-periodic aliasing term
`errorConstE1Alias` caused by truncating $\hat f$ outside $[-\pi, \pi]$ in `eq:hatf`; this
module establishes the explicit counterexample (`not_theorem_approxerror`), while
`ApproxError.lean` proves the repaired bound (`approxerror_repaired`) and shows that all
subsequent Sections 3–5 hold.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16401

open Filter MeasureTheory Set
open scoped Topology FourierTransform InnerProductSpace

/-! ### Tent window and refutation of the literal bound in `Theorem:approxerror` -/

/-- The compactly supported tent window `t ↦ max 0 (1 - 2 * |t|)` on `[-1/2, 1/2]`. -/
def tentWindow (t : ℝ) : ℝ :=
  max 0 (1 - 2 * |t|)

/-- Definitional unfolding of `tentWindow`. -/
theorem tentWindow_def (t : ℝ) : tentWindow t = max 0 (1 - 2 * |t|) := by
  unfold tentWindow; rfl

/-- Evaluation formula for `tentWindow`. -/
@[simp, grind =]
theorem tentWindow_apply (t : ℝ) : tentWindow t = max 0 (1 - 2 * |t|) := by
  unfold tentWindow; rfl

/-- Continuity of `tentWindow`. -/
@[fun_prop]
theorem continuous_tentWindow : Continuous tentWindow := by
  rw [funext tentWindow_apply]; fun_prop

private lemma hasCompactSupport_tentWindow : HasCompactSupport tentWindow := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun t ht ↦ ?_
  have hgt : 1 / 2 < |t| := lt_of_not_ge (mt abs_le.mp ht)
  rw [tentWindow_apply, max_eq_left (by linarith)]

/-- `tentWindow` is an admissible `IsWindowFunction`. -/
theorem isWindowFunction_tentWindow : IsWindowFunction tentWindow where
  nonneg t := le_max_left 0 _
  le_one t := max_le zero_le_one (by linarith [abs_nonneg t])
  even t := by simp [tentWindow_apply]
  memLp_two := continuous_tentWindow.memLp_of_hasCompactSupport hasCompactSupport_tentWindow
  continuous := continuous_tentWindow
  antitoneOn_nonneg x hx y hy hxy := by
    simp only [tentWindow_apply, abs_of_nonneg (hx : 0 ≤ x), abs_of_nonneg (hy : 0 ≤ y)]
    exact max_le_max le_rfl (by linarith)
  map_zero := by simp [tentWindow_apply]

private lemma integrable_tentWindow_complex :
    Integrable (fun t : ℝ ↦ (tentWindow t : ℂ)) volume :=
  (Complex.continuous_ofReal.comp continuous_tentWindow).integrable_of_hasCompactSupport
    (hasCompactSupport_tentWindow.comp_left Complex.ofReal_zero)

private lemma integral_cos_mul_one_sub_two (τ : ℝ) :
    (∫ u in (0 : ℝ)..(1 / 2 : ℝ), 2 * Real.cos (τ * u) * (1 - 2 * u)) =
      (1 / 2 : ℝ) * Real.sinc (τ / 4) ^ 2 := by
  by_cases hτ : τ = 0
  · subst hτ
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ ↦ 2 * x - 2 * x ^ 2) (2 * Real.cos (0 * u) * (1 - 2 * u)) u :=
      fun u _ ↦ by
        convert ((hasDerivAt_id' u).const_mul 2).sub (((hasDerivAt_pow 2 u)).const_mul 2) using 1
        simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  · let F : ℝ → ℝ := fun u ↦ 2 * (1 - 2 * u) * Real.sin (τ * u) / τ - 4 * Real.cos (τ * u) / τ ^ 2
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (2 * Real.cos (τ * u) * (1 - 2 * u)) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ τ * x) τ u := by
        simpa using (hasDerivAt_id' u).const_mul τ
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - 2 * x)) (-4) u := by
        convert ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul 2)).const_mul 2
          using 1; ring
      convert ((h1.mul hlin.sin).div_const τ).sub ((hlin.cos.const_mul 4).div_const (τ ^ 2))
        using 1
      field_simp [hτ]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hval : F (1 / 2) - F 0 = 4 * (1 - Real.cos (τ / 2)) / τ ^ 2 := by
      dsimp [F]; norm_num; ring_nf
    have hhalf : 1 - Real.cos (τ / 2) = 2 * Real.sin (τ / 4) ^ 2 := by
      have hsq : Real.cos (τ / 4) ^ 2 = 1 - Real.sin (τ / 4) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (τ / 4)]
      rw [show τ / 2 = 2 * (τ / 4) by ring, Real.cos_two_mul, hsq]; ring
    rw [hval, hhalf, Real.sinc_of_ne_zero (div_ne_zero hτ (by norm_num))]
    field_simp [hτ]; ring

/-- Explicit Bochner–Fourier transform of `tentWindow`:
`bochnerFourier (fun t ↦ (tentWindow t : ℂ)) τ = (1 / (2 * √(2π))) * sinc (τ / 4) ^ 2`. -/
theorem bochnerFourier_tentWindow (τ : ℝ) :
    bochnerFourier (fun t : ℝ ↦ (tentWindow t : ℂ)) τ =
      ((1 / (2 * Real.sqrt (2 * Real.pi)) * Real.sinc (τ / 4) ^ 2 : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one]
  have hint_eq :
      (∫ t : ℝ, Complex.exp (-((⟪t, τ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (tentWindow t : ℂ)) =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          Complex.exp (-(t * τ : ℂ) * Complex.I) * (tentWindow t : ℂ) := by
    have hsupp : ∀ t : ℝ, t ∉ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) →
        Complex.exp (-((⟪t, τ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (tentWindow t : ℂ) = 0 := fun t ht ↦ by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hge : 1 / 2 ≤ |t| := ht.elim (fun h ↦ le_trans (by linarith) (neg_le_abs t))
        (fun h ↦ le_trans h.le (le_abs_self t))
      simp [tentWindow_apply, max_eq_left (by linarith : 1 - 2 * |t| ≤ 0)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← intervalIntegral.integral_of_le (by norm_num)]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hint_fn : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(t * τ : ℂ) * Complex.I) * (tentWindow t : ℂ)) volume
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hneg : (∫ t in (-(1 / 2 : ℝ))..0,
        Complex.exp (-(t * τ : ℂ) * Complex.I) * (tentWindow t : ℂ)) =
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
        Complex.exp ((u * τ : ℂ) * Complex.I) * ((1 - 2 * u : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (f := fun t : ℝ ↦ Complex.exp (-(t * τ : ℂ) * Complex.I) * (tentWindow t : ℂ))
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    simp only [tentWindow_apply, abs_neg, abs_of_nonneg hu.1,
      max_eq_right (by linarith [hu.2] : (0 : ℝ) ≤ 1 - 2 * u)]
    push_cast; ring_nf
  have hpos : (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(t * τ : ℂ) * Complex.I) * (tentWindow t : ℂ)) =
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(u * τ : ℂ) * Complex.I) * ((1 - 2 * u : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp [tentWindow_apply, abs_of_nonneg hu.1,
        max_eq_right (by linarith [hu.2] : (0 : ℝ) ≤ 1 - 2 * u)]
  have hsplit :
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          Complex.exp (-(t * τ : ℂ) * Complex.I) * (tentWindow t : ℂ)) =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ((2 * Real.cos (τ * u) * (1 - 2 * u) : ℝ) : ℂ) := by
    have h01 : (0 : ℝ) ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_fn.mono_set (Set.uIcc_subset_uIcc_left h01))
      (hint_fn.mono_set (Set.uIcc_subset_uIcc_right h01)), hneg, hpos,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp_sum : Complex.exp ((u * τ : ℂ) * Complex.I) +
        Complex.exp (-(u * τ : ℂ) * Complex.I) = ((2 * Real.cos (τ * u) : ℝ) : ℂ) := by
      rw [show (u * τ : ℂ) = ((u * τ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; rw [mul_comm (u : ℂ) (τ : ℂ)]; ring
    rw [← add_mul, hexp_sum, ← Complex.ofReal_mul]
  rw [hint_eq, hsplit, intervalIntegral.integral_ofReal, integral_cos_mul_one_sub_two τ,
    Complex.real_smul, two_pi_rpow_neg_half_eq_inv_sqrt, ← Complex.ofReal_mul]
  congr 1; ring

/-- Upper bound `errorConstE1 tentWindow (3 * π / 4) ≤ 1 - 2 / π^2`. -/
theorem errorConstE1_tentWindow_le :
    errorConstE1 tentWindow (3 * Real.pi / 4) ≤ 1 - 2 / Real.pi ^ 2 := by
  rw [errorConstE1_def]
  have hne : ((fun ω : ℝ ↦
      ‖(1 : ℂ) - (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ in (ω - Real.pi)..(ω + Real.pi),
          bochnerFourier (fun t : ℝ ↦ (tentWindow t : ℂ)) τ‖) ''
      Set.Icc (-(3 * Real.pi / 4)) (3 * Real.pi / 4)).Nonempty :=
    ⟨_, ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨ω, hω, rfl⟩
  simp_rw [bochnerFourier_tentWindow, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
  let J : ℝ := (Real.pi)⁻¹ * ∫ u in ((ω - Real.pi) / 4)..((ω + Real.pi) / 4), Real.sinc u ^ 2
  have hval : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) *
      ∫ τ in (ω - Real.pi)..(ω + Real.pi),
        1 / (2 * Real.sqrt (2 * Real.pi)) * Real.sinc (τ / 4) ^ 2 = J := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ Real.sinc u ^ 2)
        (by norm_num : (4 : ℝ) ≠ 0),
      smul_eq_mul, two_pi_rpow_neg_half_eq_inv_sqrt]
    dsimp [J]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [hval, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hle_len : (ω - Real.pi) / 4 ≤ (ω + Real.pi) / 4 := by linarith [Real.pi_pos]
  have hJ_le : J ≤ 1 := by
    calc J = (Real.pi)⁻¹ * ∫ u in ((ω - Real.pi) / 4)..((ω + Real.pi) / 4), Real.sinc u ^ 2 := rfl
      _ ≤ (Real.pi)⁻¹ * ∫ u : ℝ, Real.sinc u ^ 2 := by
          gcongr
          rw [intervalIntegral.integral_of_le hle_len]
          exact setIntegral_le_integral MeasureTheory.memLp_two_sinc.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)
      _ = (Real.pi)⁻¹ * Real.pi := by rw [MeasureTheory.integral_sinc_sq]
      _ = 1 := inv_mul_cancel₀ Real.pi_ne_zero
  have hJ_ge : 2 / Real.pi ^ 2 ≤ J := by
    dsimp [J]
    have hmono :
        (∫ u in ((ω - Real.pi) / 4)..((ω + Real.pi) / 4), (2 / Real.pi) ^ 2) ≤
          ∫ u in ((ω - Real.pi) / 4)..((ω + Real.pi) / 4), Real.sinc u ^ 2 := by
      refine intervalIntegral.integral_mono_on hle_len intervalIntegrable_const
        ((Real.continuous_sinc.pow 2).intervalIntegrable _ _) fun u hu ↦ ?_
      have hu_abs : |u| ≤ Real.pi / 2 := abs_le.mpr
        ⟨by linarith [hu.1, hω.1], by linarith [hu.2, hω.2]⟩
      have hsinc : 2 / Real.pi ≤ Real.sinc u := by
        rw [← Real.sinc_pi_div_two]
        exact Real.sinc_le_sinc_of_abs_le (by rwa [abs_of_pos Real.pi_div_two_pos])
          (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos])
      exact pow_le_pow_left₀ (by positivity) hsinc 2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (ω + Real.pi) / 4 - (ω - Real.pi) / 4 = Real.pi / 2 by ring] at hmono
    have hcalc : (Real.pi)⁻¹ * ((Real.pi / 2) * (2 / Real.pi) ^ 2) = 2 / Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]
    linarith [mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.pi_pos.le)]
  rw [abs_of_nonneg (by linarith)]; linarith

private lemma tentWindow_counterexample_false
    (hbound :
      ‖approxErrorC0 tentWindow isWindowFunction_tentWindow.continuous
          (Nat.le_of_succ_le (le_rfl : 2 ≤ 2)) (sincShift (3 * Real.pi / 4) (1 / 2))
          (continuous_sincShift (3 * Real.pi / 4) (1 / 2))
          (isBandLimited_sincShift (by positivity) (1 / 2))‖ ≤
        (errorConstE1 tentWindow (3 * Real.pi / 4) + errorConstE2 tentWindow 2) *
          ‖(isBandLimited_sincShift (by positivity : (0 : ℝ) < 3 * Real.pi / 4)
            (1 / 2)).memLp_two.toLp (sincShift (3 * Real.pi / 4) (1 / 2))‖) :
    False := by
  let δ : ℝ := 3 * Real.pi / 4
  have hδ0 : 0 < δ := by positivity
  let f : ℝ → ℂ := sincShift δ (1 / 2)
  have hreg0 : regShannon tentWindow 2 f (1 / 2) = 0 := by
    rw [regShannon_def]
    have hzero : ∀ k : ℤ, f k * (((Real.sincPi ((1 / 2 : ℝ) - k) * tentWindow ((1 / 2 : ℝ) - k) *
        Set.indicator (Set.Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ)) ((1 / 2 : ℝ) - k) : ℝ) : ℂ)) = 0 := fun k ↦ by
      have hk_abs : (1 : ℝ) ≤ |1 - 2 * (k : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by omega : (1 : ℤ) - 2 * k ≠ 0)
      have hhalf : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - (k : ℝ)| := by
        have h2 : |1 - 2 * (k : ℝ)| = 2 * |(1 / 2 : ℝ) - (k : ℝ)| := by
          rw [show (1 : ℝ) - 2 * (k : ℝ) = 2 * ((1 / 2 : ℝ) - (k : ℝ)) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [tentWindow_apply, max_eq_left (by linarith), mul_zero, zero_mul,
        Complex.ofReal_zero, mul_zero]
    simp_rw [hzero, tsum_zero]
  have hpt := norm_sub_regShannon_le_norm_approxErrorC0
    isWindowFunction_tentWindow.continuous (Nat.le_of_succ_le (le_rfl : 2 ≤ 2))
    (continuous_sincShift δ (1 / 2)) (isBandLimited_sincShift hδ0 (1 / 2)) (1 / 2)
  change ‖f (1 / 2) - regShannon tentWindow 2 f (1 / 2)‖ ≤ _ at hpt
  have hfval : f (1 / 2) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    simp only [f, δ, sincShift_apply, sub_self, mul_zero, Real.sincPi_zero, mul_one]
    have h34 : (3 * Real.pi / 4) / Real.pi = 3 / 4 := by field_simp [Real.pi_ne_zero]
    rw [h34, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hreg0, sub_zero, hfval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hpt
  have hE2 : errorConstE2 tentWindow 2 = 0 :=
    errorConstE2_eq_zero_of_support fun t ht ↦ by
      have hge : (2 : ℝ) ≤ |t| := le_trans ht (le_abs_self t)
      rw [tentWindow_apply, max_eq_left (by linarith)]
  have hE1 := errorConstE1_tentWindow_le
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hlt1 : 1 - 2 / Real.pi ^ 2 < (4 / 5 : ℝ) := by
    have : 2 / (10 : ℝ) < 2 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos Real.pi_pos) hpi2
    linarith
  have hlt2 : (4 / 5 : ℝ) < Real.sqrt 3 / 2 := by
    have hsq : (8 / 5 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hE2, add_zero, norm_toLp_sincShift hδ0 (1 / 2), mul_one] at hbound
  linarith

/-- **Refutation of the literal bound in `Theorem:approxerror`** (`Theorem:approxerror` fails
without the aliasing error term `errorConstE1Alias`): at `δ = 3π/4`, `m = 2`, `φ = tentWindow`,
and `f = sincShift (3π/4) (1/2)`, we have `‖f‖_{L²} = 1`, `E_1 + E_2 ≤ 1 - 2/π² < 4/5`, while
`‖f - R_{φ, 2} f‖_{C₀(ℝ)} ≥ |f(1/2)| = √3 / 2 > 4/5`. -/
theorem not_theorem_approxerror :
    ¬ ∀ (δ : ℝ), 0 < δ → δ < Real.pi →
      ∀ (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f),
      ∀ (φ : ℝ → ℝ) (hφ : IsWindowFunction φ),
      ∀ (m : ℕ) (hm : 2 ≤ m),
        ‖approxErrorC0 φ hφ.continuous (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
          (errorConstE1 φ δ + errorConstE2 φ m) * ‖hf_bl.memLp_two.toLp f‖ := fun hall ↦
  tentWindow_counterexample_false
    (hall (3 * Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
      (sincShift (3 * Real.pi / 4) (1 / 2)) (continuous_sincShift _ _)
      (isBandLimited_sincShift (by positivity) _) tentWindow isWindowFunction_tentWindow 2 le_rfl)

/-- Same literal refutation for `errorConstE1L2`. -/
theorem not_theorem_approxerror_L2 :
    ¬ ∀ (δ : ℝ), 0 < δ → δ < Real.pi →
      ∀ (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f),
      ∀ (φ : ℝ → ℝ) (hφ : IsWindowFunction φ),
      ∀ (m : ℕ) (hm : 2 ≤ m),
        ‖approxErrorC0 φ hφ.continuous (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
          (errorConstE1L2 φ hφ.memLp_two_ofReal δ + errorConstE2 φ m) *
            ‖hf_bl.memLp_two.toLp f‖ := by
  intro hall
  have hspec := hall (3 * Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
    (sincShift (3 * Real.pi / 4) (1 / 2)) (continuous_sincShift _ _)
    (isBandLimited_sincShift (by positivity) _) tentWindow isWindowFunction_tentWindow 2 le_rfl
  rw [errorConstE1L2_eq_errorConstE1 integrable_tentWindow_complex
    isWindowFunction_tentWindow.memLp_two_ofReal] at hspec
  exact tentWindow_counterexample_false hspec

end Papers.arxiv_2407_16401
