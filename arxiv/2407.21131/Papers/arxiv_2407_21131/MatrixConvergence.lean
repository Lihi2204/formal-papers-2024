module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup and Andrei Stan, "A mutual control
   problem for semilinear systems via fixed point approach", arXiv:2407.21131,
   https://arxiv.org/abs/2407.21131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21131.FixedPoints

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Matrix Families Convergent to Zero

Formalization under standard Lean axioms of the first half of Section 2.1 of Radu Precup and
Andrei Stan, *A mutual control problem for semilinear systems via fixed point approach*
(`arXiv:2407.21131`, `main.tex`, lines 405–514), covering the
continuous exponential quotients $\frac{e^{\theta T} - 1}{\theta}$ and
$\frac{1 - e^{-\theta T}}{\theta}$, the parameterized $2 \times 2$ matrix $M(\theta)$, its
trace–determinant indicator $h(\theta)$, convexity and convergence-to-zero interval criteria, the
sharp derivative and Lemma 1(ii) repairs, and the $a_{22} = 0$ characterization.

## Main declarations

* **Continuous exponential quotients**: `Papers.«arxiv-2407.21131».expDiffDiv`,
  `Papers.«arxiv-2407.21131».oneSubExpNegDiv`, `Papers.«arxiv-2407.21131».expDiffDiv_eq_integral`,
  `Papers.«arxiv-2407.21131».oneSubExpNegDiv_eq_integral`, bounds, continuity, smoothness, and
  limits.
* **Parameterized matrix $M(\theta)$ and characteristic function $h(\theta)$**:
  `Papers.«arxiv-2407.21131».paramTau`, `Papers.«arxiv-2407.21131».paramMatrix`,
  `Papers.«arxiv-2407.21131».paramCharFun`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_paramMatrix_iff`,
  `Papers.«arxiv-2407.21131».paramCharFun_zero`,
  `Papers.«arxiv-2407.21131».hasDerivAt_paramCharFun`,
  `Papers.«arxiv-2407.21131».hasDerivAt_paramCharFun_zero`,
  `Papers.«arxiv-2407.21131».strictConvexOn_paramCharFun`,
  `Papers.«arxiv-2407.21131».paramMatrix_lemma1_part_i`,
  `Papers.«arxiv-2407.21131».paramMatrix_lemma1_part_ii`,
  `Papers.«arxiv-2407.21131».not_isConvergentToZero_paramMatrix_of_tau_nonpos`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_paramMatrix_of_a22_eq_zero_iff`.
* **Section 2.1 boundary counterexamples**:
  `Papers.«arxiv-2407.21131».erratum1_deriv_zero_counterexample`,
  `Papers.«arxiv-2407.21131».erratum1_lemma1_ii_counterexample`.

## Paper correspondence

* `main.tex` lines 407–450: `expDiffDiv`, `oneSubExpNegDiv`, `paramTau`, `paramMatrix`,
  `paramCharFun`, `isConvergentToZero_paramMatrix_iff`, `hasDerivAt_paramCharFun`,
  `hasDerivAt_paramCharFun_zero`, `tendsto_paramCharFun_atTop_of_offDiag_zero`,
  `tendsto_paramCharFun_atTop_of_offDiag_pos`.
* `main.tex` lines 453–514 (Lemma 1 and `a₂₂ = 0` Remark): `strictConvexOn_paramCharFun`,
  `paramMatrix_lemma1_part_i`, `paramMatrix_lemma1_part_ii`,
  `not_isConvergentToZero_paramMatrix_of_tau_nonpos`,
  `isConvergentToZero_paramMatrix_of_a22_eq_zero_iff`.

## Boundary notes

* `main.tex` lines 441 and 459–470: the paper states
  $h'(0) = -a_{22}(1 - a_{11})(T^2 / 2 + 1) < 0$ and claims in Lemma 2.1(ii) that $h(0) \ge 0$
  guarantees a critical point $\theta_1 > 0$; in fact $h'(0) = -\frac{T^2}{2}\tau$, which can be
  nonnegative when $\tau \le 0$ (`erratum1_deriv_zero_counterexample`,
  `erratum1_lemma1_ii_counterexample`). Repaired by adding $\tau > 0$ in
  `paramMatrix_lemma1_part_ii` (and allowing $\sigma_1 = 0$ when $h(0) = 0$) and characterizing
  $\tau \le 0$ in `not_isConvergentToZero_paramMatrix_of_tau_nonpos`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21131

open Filter MeasureTheory Real Set Topology

section ExpQuotients

/-- Continuous extension of `(exp (θ * T) - 1) / θ` at `θ = 0` taking value `T`. -/
noncomputable def expDiffDiv (T θ : ℝ) : ℝ :=
  if θ = 0 then T else (Real.exp (θ * T) - 1) / θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».expDiffDiv`. -/
lemma expDiffDiv_def (T θ : ℝ) :
    expDiffDiv T θ = if θ = 0 then T else (Real.exp (θ * T) - 1) / θ := rfl

@[simp, grind =] lemma expDiffDiv_zero (T : ℝ) : expDiffDiv T 0 = T := by
  simp [expDiffDiv]

@[simp, grind =] lemma expDiffDiv_of_ne_zero (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    expDiffDiv T θ = (Real.exp (θ * T) - 1) / θ := by simp [expDiffDiv, hθ]

@[simp, grind =] lemma expDiffDiv_zero_left (θ : ℝ) : expDiffDiv 0 θ = 0 := by
  by_cases hθ : θ = 0 <;> simp [expDiffDiv, hθ]

/-- Continuous extension of `(1 - exp (-θ * T)) / θ` at `θ = 0` taking value `T`. -/
noncomputable def oneSubExpNegDiv (T θ : ℝ) : ℝ :=
  if θ = 0 then T else (1 - Real.exp (-θ * T)) / θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».oneSubExpNegDiv`. -/
lemma oneSubExpNegDiv_def (T θ : ℝ) :
    oneSubExpNegDiv T θ = if θ = 0 then T else (1 - Real.exp (-θ * T)) / θ := rfl

@[simp, grind =] lemma oneSubExpNegDiv_zero (T : ℝ) : oneSubExpNegDiv T 0 = T := by
  simp [oneSubExpNegDiv]

@[simp, grind =] lemma oneSubExpNegDiv_of_ne_zero (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    oneSubExpNegDiv T θ = (1 - Real.exp (-θ * T)) / θ := by simp [oneSubExpNegDiv, hθ]

@[simp, grind =] lemma oneSubExpNegDiv_zero_left (θ : ℝ) : oneSubExpNegDiv 0 θ = 0 := by
  by_cases hθ : θ = 0 <;> simp [oneSubExpNegDiv, hθ]

/-- Sign-reversal identity: `oneSubExpNegDiv T θ = expDiffDiv T (-θ)`. -/
lemma oneSubExpNegDiv_eq_expDiffDiv_neg (T θ : ℝ) :
    oneSubExpNegDiv T θ = expDiffDiv T (-θ) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [oneSubExpNegDiv_of_ne_zero T hθ, expDiffDiv_of_ne_zero T (neg_ne_zero.mpr hθ)]
    ring

/-- Integral representation `expDiffDiv T θ = ∫ s in 0..T, exp (θ * s)` for all `T, θ : ℝ`. -/
theorem expDiffDiv_eq_integral (T θ : ℝ) :
    expDiffDiv T θ = ∫ s in (0 : ℝ)..T, Real.exp (θ * s) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [expDiffDiv_of_ne_zero T hθ, intervalIntegral.integral_comp_mul_left Real.exp hθ,
      mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
    ring

/-- Integral representation `oneSubExpNegDiv T θ = ∫ s in 0..T, exp (-θ * s)` for all `T, θ`. -/
theorem oneSubExpNegDiv_eq_integral (T θ : ℝ) :
    oneSubExpNegDiv T θ = ∫ s in (0 : ℝ)..T, Real.exp (-θ * s) := by
  simpa only [neg_mul] using
    (oneSubExpNegDiv_eq_expDiffDiv_neg T θ).trans (expDiffDiv_eq_integral T (-θ))

/-- Nonnegativity of `expDiffDiv T θ` when `0 ≤ T`. -/
theorem expDiffDiv_nonneg {T : ℝ} (hT : 0 ≤ T) (θ : ℝ) : 0 ≤ expDiffDiv T θ := by
  rw [expDiffDiv_eq_integral]
  exact intervalIntegral.integral_nonneg hT fun s _ ↦ (Real.exp_pos _).le

/-- Positivity of `expDiffDiv T θ` when `0 < T`. -/
theorem expDiffDiv_pos {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < expDiffDiv T θ := by
  rw [expDiffDiv_eq_integral]
  exact intervalIntegral.integral_pos hT (by fun_prop) (fun s _ ↦ (Real.exp_pos _).le)
    ⟨0, ⟨le_rfl, hT.le⟩, by simp⟩

/-- Nonnegativity of `oneSubExpNegDiv T θ` when `0 ≤ T`. -/
theorem oneSubExpNegDiv_nonneg {T : ℝ} (hT : 0 ≤ T) (θ : ℝ) : 0 ≤ oneSubExpNegDiv T θ := by
  rw [oneSubExpNegDiv_eq_expDiffDiv_neg]; exact expDiffDiv_nonneg hT (-θ)

/-- Positivity of `oneSubExpNegDiv T θ` when `0 < T`. -/
theorem oneSubExpNegDiv_pos {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < oneSubExpNegDiv T θ := by
  rw [oneSubExpNegDiv_eq_expDiffDiv_neg]; exact expDiffDiv_pos hT (-θ)

/-- For `0 ≤ T` and `0 ≤ θ`, `T ≤ expDiffDiv T θ`. -/
theorem le_expDiffDiv_of_nonneg {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) :
    T ≤ expDiffDiv T θ := by
  rw [expDiffDiv_eq_integral]
  calc T = ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by simp
    _ ≤ ∫ s in (0 : ℝ)..T, Real.exp (θ * s) := by
      refine intervalIntegral.integral_mono_on hT (intervalIntegrable_const (μ := volume))
        ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T) ?_
      intro s hs
      exact Real.one_le_exp (mul_nonneg hθ hs.1)

/-- For `0 ≤ T` and `0 ≤ θ`, `oneSubExpNegDiv T θ ≤ T`. -/
theorem oneSubExpNegDiv_le_of_nonneg {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) :
    oneSubExpNegDiv T θ ≤ T := by
  rw [oneSubExpNegDiv_eq_integral]
  have h1 : (∫ _ in (0 : ℝ)..T, (1 : ℝ)) = T := by simp
  calc ∫ s in (0 : ℝ)..T, Real.exp (-θ * s)
      ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hT
          ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)
          (intervalIntegrable_const (μ := volume)) ?_
        intro s hs
        exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    _ = T := h1

/-- For `0 < θ`, `oneSubExpNegDiv T θ ≤ 1 / θ`. -/
theorem oneSubExpNegDiv_le_inv {T θ : ℝ} (hθ : 0 < θ) :
    oneSubExpNegDiv T θ ≤ 1 / θ := by
  rw [oneSubExpNegDiv_of_ne_zero T hθ.ne']
  refine div_le_div_of_nonneg_right ?_ hθ.le
  linarith [Real.exp_pos (-θ * T)]

/-- Strict inequality `oneSubExpNegDiv T θ < 1 / θ` for all `T : ℝ` and `0 < θ`. -/
theorem oneSubExpNegDiv_lt_inv {T θ : ℝ} (hθ : 0 < θ) :
    oneSubExpNegDiv T θ < 1 / θ := by
  rw [oneSubExpNegDiv_of_ne_zero T hθ.ne']
  refine div_lt_div_of_pos_right ?_ hθ
  linarith [Real.exp_pos (-θ * T)]

/-- Integral evaluation `∫ s in 0..t, exp (θ * s) = expDiffDiv t θ` and exponential damping
bound `exp (-θ * t) * ∫ s in 0..t, exp (θ * s) = oneSubExpNegDiv t θ`. -/
theorem exp_neg_mul_expDiffDiv_eq (t θ : ℝ) :
    Real.exp (-θ * t) * expDiffDiv t θ = oneSubExpNegDiv t θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [expDiffDiv_of_ne_zero t hθ, oneSubExpNegDiv_of_ne_zero t hθ, mul_div_assoc']
    congr 1
    rw [mul_sub, mul_one, ← Real.exp_add, show -θ * t + θ * t = 0 by ring, Real.exp_zero]

/-- For `0 ≤ t ≤ T` and `0 ≤ θ`, `oneSubExpNegDiv t θ ≤ oneSubExpNegDiv T θ`. -/
theorem oneSubExpNegDiv_mono_horizon {t T θ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    oneSubExpNegDiv t θ ≤ oneSubExpNegDiv T θ := by
  rw [oneSubExpNegDiv_eq_integral, oneSubExpNegDiv_eq_integral]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-θ * s)) volume 0 T :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have h0t : IntervalIntegrable (fun s ↦ Real.exp (-θ * s)) volume 0 t :=
    hint.mono_set (by
      rw [uIcc_of_le (ht.trans htT), uIcc_of_le ht]; exact Icc_subset_Icc_right htT)
  have htT_int : IntervalIntegrable (fun s ↦ Real.exp (-θ * s)) volume t T :=
    hint.mono_set (by
      rw [uIcc_of_le (ht.trans htT), uIcc_of_le htT]; exact Icc_subset_Icc_left ht)
  rw [← intervalIntegral.integral_add_adjacent_intervals h0t htT_int]
  have hnonneg : 0 ≤ ∫ s in t..T, Real.exp (-θ * s) :=
    intervalIntegral.integral_nonneg htT fun s _ ↦ (Real.exp_pos _).le
  linarith

private lemma hasDerivAt_pow_mul_exp_integral (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ ∫ s in (0 : ℝ)..T, s ^ k * Real.exp (θ * s))
      (∫ s in (0 : ℝ)..T, s ^ (k + 1) * Real.exp (θ₀ * s)) θ₀ := by
  let s_nbhd : Set ℝ := Ioo (θ₀ - 1) (θ₀ + 1)
  have hs_mem : s_nbhd ∈ 𝓝 θ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun θ s ↦ s ^ k * Real.exp (θ * s))
    (F' := fun θ s ↦ s ^ (k + 1) * Real.exp (θ * s))
    (bound := fun _ ↦ T ^ (k + 1) * Real.exp ((|θ₀| + 1) * T))
    (x₀ := θ₀) (a := 0) (b := T) hs_mem ?_ ?_ ?_ ?_
    (intervalIntegrable_const (μ := volume)) ?_).2
  · exact Eventually.of_forall fun θ ↦ (Continuous.aestronglyMeasurable (by fun_prop))
  · exact (Continuous.intervalIntegrable (by fun_prop) 0 T)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine ae_of_all _ fun s hs θ hθ ↦ ?_
    rw [uIoc_of_le hT] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsT : s ≤ T := hs.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (Real.exp_pos _).le)]
    have hpow : s ^ (k + 1) ≤ T ^ (k + 1) := pow_le_pow_left₀ hs0 hsT (k + 1)
    have hθ_le : θ ≤ |θ₀| + 1 := by linarith [hθ.2, le_abs_self θ₀]
    have hexp : Real.exp (θ * s) ≤ Real.exp ((|θ₀| + 1) * T) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg θ₀])
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg hT _)
  · refine ae_of_all _ fun s _ θ _ ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ s ^ k * Real.exp (u * s))
        (s ^ k * (Real.exp (θ * s) * (1 * s))) θ :=
      ((hasDerivAt_id θ).mul_const s).exp.const_mul (s ^ k)
    convert hd using 1
    ring

/-- Smoothness (`HasDerivAt`) of `expDiffDiv T` at every `θ : ℝ`, with integral derivative. -/
theorem hasDerivAt_expDiffDiv (T : ℝ) (hT : 0 ≤ T) (θ : ℝ) :
    HasDerivAt (expDiffDiv T) (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) θ := by
  have h := hasDerivAt_pow_mul_exp_integral 0 hT θ
  have hfun : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..T, s ^ 0 * Real.exp (u * s)) = expDiffDiv T := by
    ext u; simp [expDiffDiv_eq_integral]
  rw [hfun] at h
  simpa only [zero_add, pow_one] using h

/-- Smoothness (`HasDerivAt`) of `oneSubExpNegDiv T` at every `θ : ℝ`, with integral
derivative. -/
theorem hasDerivAt_oneSubExpNegDiv (T : ℝ) (hT : 0 ≤ T) (θ : ℝ) :
    HasDerivAt (oneSubExpNegDiv T) (-(∫ s in (0 : ℝ)..T, s * Real.exp (-θ * s))) θ := by
  have hfun : oneSubExpNegDiv T = fun u ↦ expDiffDiv T (-u) :=
    funext (oneSubExpNegDiv_eq_expDiffDiv_neg T)
  rw [hfun]
  have hd := (hasDerivAt_expDiffDiv T hT (-θ)).comp θ (hasDerivAt_neg θ)
  refine hd.congr_deriv ?_
  ring

/-- Continuity of `expDiffDiv T` on `ℝ` when `0 ≤ T`. -/
theorem continuous_expDiffDiv {T : ℝ} (hT : 0 ≤ T) : Continuous (expDiffDiv T) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_expDiffDiv T hT θ).continuousAt

/-- Continuity of `oneSubExpNegDiv T` on `ℝ` when `0 ≤ T`. -/
theorem continuous_oneSubExpNegDiv {T : ℝ} (hT : 0 ≤ T) : Continuous (oneSubExpNegDiv T) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_oneSubExpNegDiv T hT θ).continuousAt

/-- Integral evaluation `∫ s in 0..T, s * exp (θ * s)` for `θ ≠ 0`. -/
theorem integral_id_mul_exp {T θ : ℝ} (hθ : θ ≠ 0) :
    ∫ s in (0 : ℝ)..T, s * Real.exp (θ * s) =
      ((θ * T - 1) * Real.exp (θ * T) + 1) / θ ^ 2 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ ((θ * r - 1) * Real.exp (θ * r)) / θ ^ 2)
        (s * Real.exp (θ * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ θ * r - 1) θ s := by
      simpa using ((hasDerivAt_id s).const_mul θ).sub_const 1
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (θ * r)) (Real.exp (θ * s) * θ) s := by
      simpa using ((hasDerivAt_id s).const_mul θ).exp
    have hmul := (h1.mul h2).div_const (θ ^ 2)
    convert hmul using 1
    field_simp [hθ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]
  ring

/-- Closed-form derivative formula for `expDiffDiv T` at `θ ≠ 0`. -/
theorem hasDerivAt_expDiffDiv_of_ne_zero (T : ℝ) (hT : 0 ≤ T) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (expDiffDiv T) (((θ * T - 1) * Real.exp (θ * T) + 1) / θ ^ 2) θ := by
  simpa only [integral_id_mul_exp hθ] using hasDerivAt_expDiffDiv T hT θ

/-- Closed-form derivative formula for `oneSubExpNegDiv T` at `θ ≠ 0`. -/
theorem hasDerivAt_oneSubExpNegDiv_of_ne_zero (T : ℝ) (hT : 0 ≤ T) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (oneSubExpNegDiv T)
      ((Real.exp (-θ * T) * (1 + θ * T) - 1) / θ ^ 2) θ := by
  have hd := hasDerivAt_oneSubExpNegDiv T hT θ
  have heq : ∫ s in (0 : ℝ)..T, s * Real.exp (-θ * s) =
      ((-θ * T - 1) * Real.exp (-θ * T) + 1) / (-θ) ^ 2 := by
    simpa only [neg_mul] using integral_id_mul_exp (neg_ne_zero.mpr hθ)
  rw [heq] at hd
  convert hd using 1
  ring

/-- Derivative at `θ = 0` of `expDiffDiv T` equals `T ^ 2 / 2`. -/
theorem hasDerivAt_expDiffDiv_zero (T : ℝ) (hT : 0 ≤ T) :
    HasDerivAt (expDiffDiv T) (T ^ 2 / 2) 0 := by
  simpa using hasDerivAt_expDiffDiv T hT 0

/-- Derivative at `θ = 0` of `oneSubExpNegDiv T` equals `-T ^ 2 / 2`. -/
theorem hasDerivAt_oneSubExpNegDiv_zero (T : ℝ) (hT : 0 ≤ T) :
    HasDerivAt (oneSubExpNegDiv T) (-(T ^ 2 / 2)) 0 := by
  simpa using hasDerivAt_oneSubExpNegDiv T hT 0

/-- Second-moment integral evaluation `∫ s in 0..T, s^2 * exp (θ * s)` for `θ ≠ 0`. -/
theorem integral_sq_mul_exp {T θ : ℝ} (hθ : θ ≠ 0) :
    ∫ s in (0 : ℝ)..T, s ^ 2 * Real.exp (θ * s) =
      (Real.exp (θ * T) * ((θ * T - 1) ^ 2 + 1) - 2) / θ ^ 3 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ (Real.exp (θ * r) * ((θ * r - 1) ^ 2 + 1)) / θ ^ 3)
        (s ^ 2 * Real.exp (θ * s)) s := fun s _ ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (θ * r)) (Real.exp (θ * s) * θ) s := by
      simpa using ((hasDerivAt_id s).const_mul θ).exp
    have hp : HasDerivAt (fun r : ℝ ↦ (θ * r - 1) ^ 2 + 1)
        (2 * (θ * s - 1) * θ) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ θ * r - 1) θ s := by
        simpa using ((hasDerivAt_id s).const_mul θ).sub_const 1
      simpa using ((hlin.pow 2).add_const 1)
    have hmul := (he.mul hp).div_const (θ ^ 3)
    convert hmul using 1
    field_simp [hθ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [mul_zero, zero_sub, Real.exp_zero, even_two, Even.neg_pow, one_pow, one_mul]
  ring

/-- Limit of `expDiffDiv T θ` as `θ → +∞` is `+∞` when `T > 0`. -/
theorem tendsto_expDiffDiv_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (expDiffDiv T) atTop atTop := by
  have hlow : ∀ᶠ θ in atTop, Real.exp (θ * (T / 2)) * (T / 2) ≤ expDiffDiv T θ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    rw [expDiffDiv_eq_integral]
    have hsub : ∫ s in (T / 2)..T, Real.exp (θ * (T / 2)) ≤
        ∫ s in (0 : ℝ)..T, Real.exp (θ * s) := by
      have hint1 : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (θ * (T / 2))) volume (T / 2) T :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun s ↦ Real.exp (θ * s)) volume 0 T :=
        (Continuous.intervalIntegrable (by fun_prop) 0 T)
      have hint_low : IntervalIntegrable (fun s ↦ Real.exp (θ * s)) volume 0 (T / 2) :=
        hint2.mono_set (by
          rw [uIcc_of_le hT.le, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by linarith))
      have hint_hi : IntervalIntegrable (fun s ↦ Real.exp (θ * s)) volume (T / 2) T :=
        hint2.mono_set (by
          rw [uIcc_of_le hT.le, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_left (by linarith))
      have h1 : ∫ s in (T / 2)..T, Real.exp (θ * (T / 2)) ≤
          ∫ s in (T / 2)..T, Real.exp (θ * s) :=
        intervalIntegral.integral_mono_on (by linarith) hint1 hint_hi
          fun s hs ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1 hθ.le)
      have h2 : 0 ≤ ∫ s in (0 : ℝ)..(T / 2), Real.exp (θ * s) :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ (Real.exp_pos _).le
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_low hint_hi]
      linarith
    simpa [intervalIntegral.integral_const, smul_eq_mul,
      show T - T / 2 = T / 2 by ring, mul_comm] using hsub
  have hexp : Tendsto (fun θ : ℝ ↦ Real.exp (θ * (T / 2)) * (T / 2)) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_mul_const (by linarith : 0 < T / 2))).atTop_mul_const
      (by linarith : 0 < T / 2))
  exact tendsto_atTop_mono' _ hlow hexp

/-- Limit of `oneSubExpNegDiv T θ` as `θ → +∞` is `0`. -/
theorem tendsto_oneSubExpNegDiv_atTop {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (oneSubExpNegDiv T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun θ : ℝ ↦ (1 : ℝ) / θ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun θ ↦ oneSubExpNegDiv_nonneg hT θ) ?_ h1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  exact oneSubExpNegDiv_le_inv hθ

end ExpQuotients

section ParameterizedMatrix

/-- Auxiliary scalar `τ = a₂₂ * (1 - a₁₁) - a₁₂ * a₂₁`. -/
def paramTau (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : ℝ :=
  a₂₂ * (1 - a₁₁) - a₁₂ * a₂₁

/-- Definitional equation for `Papers.«arxiv-2407.21131».paramTau`. -/
lemma paramTau_def (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    paramTau a₁₁ a₁₂ a₂₁ a₂₂ = a₂₂ * (1 - a₁₁) - a₁₂ * a₂₁ := rfl

/-- Parameterized `2 × 2` exponential-quotient matrix `M(θ)` with entries `a₁₁`,
`a₁₂ * expDiffDiv T θ`, `a₂₁`, and `a₂₂ * oneSubExpNegDiv T θ`. -/
noncomputable def paramMatrix (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a₁₁
    | 0, 1 => a₁₂ * expDiffDiv T θ
    | 1, 0 => a₂₁
    | 1, 1 => a₂₂ * oneSubExpNegDiv T θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».paramMatrix`. -/
lemma paramMatrix_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a₁₁
        | 0, 1 => a₁₂ * expDiffDiv T θ
        | 1, 0 => a₂₁
        | 1, 1 => a₂₂ * oneSubExpNegDiv T θ := rfl

@[simp, grind =] lemma paramMatrix_zero_zero (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 = a₁₁ := rfl

@[simp, grind =] lemma paramMatrix_zero_one (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 = a₁₂ * expDiffDiv T θ := rfl

@[simp, grind =] lemma paramMatrix_one_zero (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 = a₂₁ := rfl

@[simp, grind =] lemma paramMatrix_one_one (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 = a₂₂ * oneSubExpNegDiv T θ := rfl

/-- Entrywise nonnegativity of `paramMatrix` when `aᵢⱼ ≥ 0` and `T ≥ 0`. -/
theorem paramMatrix_nonneg {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 ≤ T)
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (θ : ℝ)
    (i j : Fin 2) : 0 ≤ paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ i j := by
  fin_cases i <;> fin_cases j
  · exact ha₁₁
  · exact mul_nonneg ha₁₂ (expDiffDiv_nonneg hT θ)
  · exact ha₂₁
  · exact mul_nonneg ha₂₂ (oneSubExpNegDiv_nonneg hT θ)

/-- The trace–determinant indicator function `h(θ) = tr(M(θ)) - 1 - det(M(θ))`. -/
noncomputable def paramCharFun (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  a₁₁ - 1 + a₂₂ * (1 - a₁₁) * oneSubExpNegDiv T θ + a₁₂ * a₂₁ * expDiffDiv T θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».paramCharFun`. -/
lemma paramCharFun_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      a₁₁ - 1 + a₂₂ * (1 - a₁₁) * oneSubExpNegDiv T θ + a₁₂ * a₂₁ * expDiffDiv T θ := rfl

/-- Trace–determinant identity `paramCharFun = tr(M(θ)) - 1 - det(M(θ))`. -/
theorem paramCharFun_eq_trace_sub_one_sub_det (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      Matrix.trace (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) - 1 -
        (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ).det := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, paramCharFun_def]
  simp only [paramMatrix_zero_zero, paramMatrix_zero_one, paramMatrix_one_zero,
    paramMatrix_one_one]
  ring

/-- Value at `θ = 0`: `h(0) = -(1 - a₁₁) * (1 - a₂₂ * T) + a₁₂ * a₂₁ * T`. -/
@[simp, grind =] theorem paramCharFun_zero (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 =
      -(1 - a₁₁) * (1 - a₂₂ * T) + a₁₂ * a₂₁ * T := by
  rw [paramCharFun_def, oneSubExpNegDiv_zero, expDiffDiv_zero]
  ring

/-- Integral representation of `paramCharFun`. -/
theorem paramCharFun_eq_integral (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      a₁₁ - 1 + ∫ s in (0 : ℝ)..T,
        a₂₂ * (1 - a₁₁) * Real.exp (-θ * s) + a₁₂ * a₂₁ * Real.exp (θ * s) := by
  rw [paramCharFun_def, oneSubExpNegDiv_eq_integral, expDiffDiv_eq_integral]
  have hi₁ : IntervalIntegrable (fun s ↦ a₂₂ * (1 - a₁₁) * Real.exp (-θ * s)) volume 0 T :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have hi₂ : IntervalIntegrable (fun s ↦ a₁₂ * a₂₁ * Real.exp (θ * s)) volume 0 T :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Under `0 ≤ aᵢⱼ`, `a₁₁ < 1`, `a₂₂ < 1 / T` (`0 < T`), and `0 ≤ θ`, `M(θ)` converges to zero
if and only if `h(θ) < 0`. -/
theorem isConvergentToZero_paramMatrix_iff {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 ≤ a₂₂)
    (ha₁₁ : a₁₁ < 1) (ha₂₂ : a₂₂ < 1 / T) (hθ : 0 ≤ θ) :
    IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
      paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ < 0 := by
  rw [isConvergentToZero_fin_two_iff (paramMatrix_nonneg hT.le ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0 θ)]
  simp only [paramMatrix_zero_zero, paramMatrix_zero_one, paramMatrix_one_zero,
    paramMatrix_one_one]
  have hm22 : a₂₂ * oneSubExpNegDiv T θ < 1 := by
    calc a₂₂ * oneSubExpNegDiv T θ
        ≤ a₂₂ * T := mul_le_mul_of_nonneg_left (oneSubExpNegDiv_le_of_nonneg hT.le hθ) ha₂₂0
      _ < (1 / T) * T := mul_lt_mul_of_pos_right ha₂₂ hT
      _ = 1 := one_div_mul_cancel hT.ne'
  rw [paramCharFun_def]
  constructor
  · rintro ⟨_, _, hsum⟩; linarith
  · intro hlt; exact ⟨ha₁₁, hm22, by linarith⟩

/-- Auxiliary function `φ(θ) = exp (θ * T) * ((θ * T - 1)^2 + 1)` from the convexity proof of
`h`. -/
noncomputable def auxPhi (T θ : ℝ) : ℝ :=
  Real.exp (θ * T) * ((θ * T - 1) ^ 2 + 1)

/-- Definitional equation for `Papers.«arxiv-2407.21131».auxPhi`. -/
lemma auxPhi_def (T θ : ℝ) : auxPhi T θ = Real.exp (θ * T) * ((θ * T - 1) ^ 2 + 1) := rfl

@[simp, grind =] lemma auxPhi_zero (T : ℝ) : auxPhi T 0 = 2 := by
  simp [auxPhi]; ring

private lemma hasDerivAt_auxPhi (T θ : ℝ) :
    HasDerivAt (auxPhi T) (θ ^ 2 * T ^ 3 * Real.exp (θ * T)) θ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * T)) (Real.exp (θ * T) * T) θ := by
    simpa using ((hasDerivAt_id θ).mul_const T).exp
  have h2 : HasDerivAt (fun u : ℝ ↦ (u * T - 1) ^ 2 + 1) (2 * (θ * T - 1) * T) θ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ u * T - 1) T θ := by
      simpa using ((hasDerivAt_id θ).mul_const T).sub_const 1
    simpa using (hlin.pow 2).add_const 1
  change HasDerivAt (fun u : ℝ ↦ Real.exp (u * T) * ((u * T - 1) ^ 2 + 1)) _ θ
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- Strictly increasing property of `auxPhi T` on `ℝ` when `T > 0`. -/
theorem strictMono_auxPhi {T : ℝ} (hT : 0 < T) : StrictMono (auxPhi T) := by
  have hcont : Continuous (auxPhi T) := by rw [funext (auxPhi_def T)]; fun_prop
  have hle : StrictMonoOn (auxPhi T) (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun θ hθ ↦ ?_
    rw [interior_Iic] at hθ
    rw [(hasDerivAt_auxPhi T θ).deriv]
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero (mem_Iio.mp hθ).ne
    positivity
  have hge : StrictMonoOn (auxPhi T) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun θ hθ ↦ ?_
    rw [interior_Ici] at hθ
    rw [(hasDerivAt_auxPhi T θ).deriv]
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero (mem_Ioi.mp hθ).ne'
    positivity
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rcases le_or_gt b 0 with hb | hb
    · exact hle ha hb hab
    · exact (hle.monotoneOn ha self_mem_Iic ha).trans_lt (hge self_mem_Ici hb.le hb)
  · exact hge ha.le (ha.trans hab).le hab

/-- For `T > 0` and `θ > 0`, `2 < auxPhi T θ`. -/
theorem two_lt_auxPhi {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) : 2 < auxPhi T θ := by
  simpa only [auxPhi_zero] using strictMono_auxPhi hT hθ

/-- For `T > 0` and `θ > 0`, `auxPhi T (-θ) < 2`. -/
theorem auxPhi_neg_lt_two {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) : auxPhi T (-θ) < 2 := by
  simpa only [auxPhi_zero] using strictMono_auxPhi hT (neg_lt_zero.mpr hθ)

/-- First derivative function `h'(θ)` of `paramCharFun` as a smooth integral. -/
noncomputable def paramCharFunDeriv (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T,
    s * (a₁₂ * a₂₁ * Real.exp (θ * s) - a₂₂ * (1 - a₁₁) * Real.exp (-θ * s))

/-- Definitional equation for `Papers.«arxiv-2407.21131».paramCharFunDeriv`. -/
lemma paramCharFunDeriv_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      ∫ s in (0 : ℝ)..T,
        s * (a₁₂ * a₂₁ * Real.exp (θ * s) - a₂₂ * (1 - a₁₁) * Real.exp (-θ * s)) := rfl

/-- Second derivative function `h''(θ)` of `paramCharFun` as a smooth integral. -/
noncomputable def paramCharFunDeriv2 (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T,
    s ^ 2 * (a₁₂ * a₂₁ * Real.exp (θ * s) + a₂₂ * (1 - a₁₁) * Real.exp (-θ * s))

/-- Definitional equation for `Papers.«arxiv-2407.21131».paramCharFunDeriv2`. -/
lemma paramCharFunDeriv2_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      ∫ s in (0 : ℝ)..T,
        s ^ 2 * (a₁₂ * a₂₁ * Real.exp (θ * s) + a₂₂ * (1 - a₁₁) * Real.exp (-θ * s)) := rfl

private lemma integral_pow_mul_lin_exp (k : ℕ) (T c₁ c₂ θ : ℝ) :
    ∫ s in (0 : ℝ)..T, s ^ k * (c₁ * Real.exp (θ * s) + c₂ * Real.exp (-θ * s)) =
      c₁ * (∫ s in (0 : ℝ)..T, s ^ k * Real.exp (θ * s)) +
        c₂ * (∫ s in (0 : ℝ)..T, s ^ k * Real.exp (-θ * s)) := by
  have hi₁ : IntervalIntegrable (fun s ↦ c₁ * (s ^ k * Real.exp (θ * s))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hi₂ : IntervalIntegrable (fun s ↦ c₂ * (s ^ k * Real.exp (-θ * s))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hc : (fun s : ℝ ↦ s ^ k * (c₁ * Real.exp (θ * s) + c₂ * Real.exp (-θ * s))) =
      fun s ↦ c₁ * (s ^ k * Real.exp (θ * s)) + c₂ * (s ^ k * Real.exp (-θ * s)) := by
    ext s; ring
  rw [hc, intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma paramCharFunDeriv_eq (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      a₁₂ * a₂₁ * (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) -
        a₂₂ * (1 - a₁₁) * (∫ s in (0 : ℝ)..T, s * Real.exp (-θ * s)) := by
  rw [paramCharFunDeriv_def]
  have hi₁ : IntervalIntegrable (fun s ↦ a₁₂ * a₂₁ * (s * Real.exp (θ * s))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hi₂ : IntervalIntegrable (fun s ↦ a₂₂ * (1 - a₁₁) * (s * Real.exp (-θ * s))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hc : (fun s : ℝ ↦ s * (a₁₂ * a₂₁ * Real.exp (θ * s) -
        a₂₂ * (1 - a₁₁) * Real.exp (-θ * s))) =
      fun s ↦ a₁₂ * a₂₁ * (s * Real.exp (θ * s)) -
        a₂₂ * (1 - a₁₁) * (s * Real.exp (-θ * s)) := by
    ext s; ring
  rw [hc, intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Everywhere differentiability of `paramCharFun`: `HasDerivAt h (h'(θ)) θ` for all `θ : ℝ`. -/
theorem hasDerivAt_paramCharFun {T : ℝ} (hT : 0 ≤ T) (a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    HasDerivAt (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂)
      (paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ) θ := by
  have h1 : HasDerivAt (oneSubExpNegDiv T) (-(∫ s in (0 : ℝ)..T, s * Real.exp (-θ * s))) θ :=
    hasDerivAt_oneSubExpNegDiv T hT θ
  have h2 : HasDerivAt (expDiffDiv T) (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) θ :=
    hasDerivAt_expDiffDiv T hT θ
  have hc := ((hasDerivAt_const θ (a₁₁ - 1)).add (h1.const_mul (a₂₂ * (1 - a₁₁)))).add
    (h2.const_mul (a₁₂ * a₂₁))
  have hc' := hc.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (paramCharFun_def T a₁₁ a₁₂ a₂₁ a₂₂ u).symm)
  refine hc'.congr_deriv ?_
  rw [paramCharFunDeriv_eq]
  ring

/-- Continuity of `paramCharFun` on `ℝ` when `0 ≤ T`. -/
theorem continuous_paramCharFun {T : ℝ} (hT : 0 ≤ T) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    Continuous (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_paramCharFun hT a₁₁ a₁₂ a₂₁ a₂₂ θ).continuousAt

/-- Everywhere differentiability of `paramCharFunDeriv` with derivative `paramCharFunDeriv2`. -/
theorem hasDerivAt_paramCharFunDeriv {T : ℝ} (hT : 0 ≤ T) (a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    HasDerivAt (paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂)
      (paramCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ) θ := by
  have hpos : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..T, s * Real.exp (u * s))
      (∫ s in (0 : ℝ)..T, s ^ 2 * Real.exp (θ * s)) θ := by
    simpa only [pow_one] using hasDerivAt_pow_mul_exp_integral 1 hT θ
  have hneg : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..T, s * Real.exp (-u * s))
      (-(∫ s in (0 : ℝ)..T, s ^ 2 * Real.exp (-θ * s))) θ := by
    have hr := (hasDerivAt_pow_mul_exp_integral 1 hT (-θ)).comp θ (hasDerivAt_neg θ)
    simpa only [Function.comp_def, pow_one, mul_neg, mul_one,
      show (1 + 1 : ℕ) = 2 by rfl] using hr
  have hfun : paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ =
      fun u ↦ a₁₂ * a₂₁ * (∫ s in (0 : ℝ)..T, s * Real.exp (u * s)) -
        a₂₂ * (1 - a₁₁) * (∫ s in (0 : ℝ)..T, s * Real.exp (-u * s)) :=
    funext (paramCharFunDeriv_eq T a₁₁ a₁₂ a₂₁ a₂₂)
  rw [hfun]
  refine ((hpos.const_mul (a₁₂ * a₂₁)).sub (hneg.const_mul (a₂₂ * (1 - a₁₁)))).congr_deriv ?_
  rw [paramCharFunDeriv2_def, integral_pow_mul_lin_exp 2 T (a₁₂ * a₂₁) (a₂₂ * (1 - a₁₁)) θ]
  ring

/-- Continuity of `paramCharFunDeriv` on `ℝ` when `0 ≤ T`. -/
theorem continuous_paramCharFunDeriv {T : ℝ} (hT : 0 ≤ T) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    Continuous (paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_paramCharFunDeriv hT a₁₁ a₁₂ a₂₁ a₂₂ θ).continuousAt

/-- Exact value `h'(0) = -(T^2 / 2) * τ` at `θ = 0`. -/
@[simp, grind =] theorem paramCharFunDeriv_zero (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ 0 =
      -(T ^ 2 / 2) * paramTau a₁₁ a₁₂ a₂₁ a₂₂ := by
  rw [paramCharFunDeriv_def, paramTau_def]
  have hcongr : (fun s : ℝ ↦ s * (a₁₂ * a₂₁ * Real.exp (0 * s) -
      a₂₂ * (1 - a₁₁) * Real.exp (-0 * s))) =
      fun s ↦ (a₁₂ * a₂₁ - a₂₂ * (1 - a₁₁)) * s := by
    ext s; simp; ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
  ring

/-- Derivative at `θ = 0` of `paramCharFun`: `HasDerivAt h (-(T^2 / 2) * τ) 0`. -/
theorem hasDerivAt_paramCharFun_zero {T : ℝ} (hT : 0 ≤ T) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    HasDerivAt (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂)
      (-(T ^ 2 / 2) * paramTau a₁₁ a₁₂ a₂₁ a₂₂) 0 := by
  simpa only [paramCharFunDeriv_zero] using hasDerivAt_paramCharFun hT a₁₁ a₁₂ a₂₁ a₂₂ 0

/-- Sign equivalence at `θ = 0`: for `T > 0`, `h'(0) < 0 ↔ 0 < τ`. -/
theorem paramCharFunDeriv_zero_lt_zero_iff {T : ℝ} (hT : 0 < T) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ 0 < 0 ↔ 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂ := by
  rw [paramCharFunDeriv_zero]
  have hT2 : 0 < T ^ 2 / 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Closed-form algebraic expression for `h'(θ)` when `θ ≠ 0`. -/
theorem paramCharFunDeriv_of_ne_zero (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      (a₂₂ * Real.exp (-θ * T) * (1 - a₁₁) * (1 + θ * T) +
        a₁₂ * a₂₁ * (θ * T - 1) * Real.exp (θ * T) -
        paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 2 := by
  rw [paramCharFunDeriv_eq, paramTau_def, integral_id_mul_exp hθ,
    integral_id_mul_exp (neg_ne_zero.mpr hθ)]
  field_simp [hθ]
  ring

/-- Closed-form algebraic expression for `h''(θ)` when `θ ≠ 0`. -/
theorem paramCharFunDeriv2_of_ne_zero (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    paramCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      (2 * paramTau a₁₁ a₁₂ a₂₁ a₂₂ + a₁₂ * a₂₁ * auxPhi T θ -
        a₂₂ * (1 - a₁₁) * auxPhi T (-θ)) / θ ^ 3 := by
  rw [paramCharFunDeriv2_def, paramTau_def, auxPhi_def, auxPhi_def,
    integral_pow_mul_lin_exp 2 T (a₁₂ * a₂₁) (a₂₂ * (1 - a₁₁)) θ, integral_sq_mul_exp hθ,
    integral_sq_mul_exp (neg_ne_zero.mpr hθ)]
  field_simp [hθ]
  ring

/-- Positivity of `paramCharFunDeriv2` for all `θ : ℝ` when `T > 0`, `a₁₁ < 1`, `a₂₂ > 0`, and
`a₁₂, a₂₁ ≥ 0`. -/
theorem paramCharFunDeriv2_pos {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₁₁ : a₁₁ < 1) (ha₂₂ : 0 < a₂₂) (θ : ℝ) :
    0 < paramCharFunDeriv2 T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
  rw [paramCharFunDeriv2_def]
  have h1a11 : 0 < 1 - a₁₁ := sub_pos.mpr ha₁₁
  have ha1221 : 0 ≤ a₁₂ * a₂₁ := mul_nonneg ha₁₂ ha₂₁
  refine intervalIntegral.integral_pos hT (by fun_prop) (fun s _ ↦ ?_)
    ⟨T / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · refine mul_nonneg (sq_nonneg s) (add_nonneg ?_ ?_)
    · exact mul_nonneg ha1221 (Real.exp_pos _).le
    · exact mul_nonneg (mul_nonneg ha₂₂.le h1a11.le) (Real.exp_pos _).le
  · have ht2 : 0 < (T / 2) ^ 2 := by positivity
    have hsum : 0 < a₁₂ * a₂₁ * Real.exp (θ * (T / 2)) +
        a₂₂ * (1 - a₁₁) * Real.exp (-θ * (T / 2)) :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha1221 (Real.exp_pos _).le)
        (mul_pos (mul_pos ha₂₂ h1a11) (Real.exp_pos _))
    exact mul_pos ht2 hsum

/-- Strict monotonicity of `h'` on `[0, ∞)` and strict convexity of `h` on `[0, ∞)`. -/
theorem strictMonoOn_paramCharFunDeriv {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₁₁ : a₁₁ < 1) (ha₂₂ : 0 < a₂₂) :
    StrictMonoOn (paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_paramCharFunDeriv hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn fun θ _ ↦ ?_
  rw [(hasDerivAt_paramCharFunDeriv hT.le a₁₁ a₁₂ a₂₁ a₂₂ θ).deriv]
  exact paramCharFunDeriv2_pos hT ha₁₂ ha₂₁ ha₁₁ ha₂₂ θ

/-- Strict convexity of `h` on `[0, ∞)` under `T > 0`, `a₁₁ < 1`, `a₂₂ > 0`, `a₁₂, a₂₁ ≥ 0`. -/
theorem strictConvexOn_paramCharFun {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₁₁ : a₁₁ < 1) (ha₂₂ : 0 < a₂₂) :
    StrictConvexOn ℝ (Ici 0) (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0)
    (continuous_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn fun θ _ ↦ ?_
  have hfun_deriv : deriv (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) =
      paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ := by
    ext u; exact (hasDerivAt_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂ u).deriv
  change 0 < deriv (deriv (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂)) θ
  rw [hfun_deriv, (hasDerivAt_paramCharFunDeriv hT.le a₁₁ a₁₂ a₂₁ a₂₂ θ).deriv]
  exact paramCharFunDeriv2_pos hT ha₁₂ ha₂₁ ha₁₁ ha₂₂ θ

/-- Asymptotic limit of `h(θ)` when `a₁₂ * a₂₁ = 0`: `h(θ) → a₁₁ - 1` as `θ → +∞`. -/
theorem tendsto_paramCharFun_atTop_of_offDiag_zero {T : ℝ} (hT : 0 ≤ T)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hoff : a₁₂ * a₂₁ = 0) :
    Tendsto (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) atTop (𝓝 (a₁₁ - 1)) := by
  have hfun : paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ =
      fun θ ↦ a₁₁ - 1 + a₂₂ * (1 - a₁₁) * oneSubExpNegDiv T θ := by
    ext θ; simp [paramCharFun_def, hoff]
  rw [hfun]
  simpa using tendsto_const_nhds.add
    ((tendsto_oneSubExpNegDiv_atTop hT).const_mul (a₂₂ * (1 - a₁₁)))

/-- Asymptotic limit of `h(θ)` when `a₁₂ * a₂₁ > 0` and `T > 0`: `h(θ) → +∞` as `θ → +∞`. -/
theorem tendsto_paramCharFun_atTop_of_offDiag_pos {T : ℝ} (hT : 0 < T)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (ha₁₁ : a₁₁ < 1) (ha₂₂ : 0 ≤ a₂₂) (hoff : 0 < a₁₂ * a₂₁) :
    Tendsto (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) atTop atTop := by
  have hlow : ∀ θ ≥ 0,
      a₁₁ - 1 + a₁₂ * a₂₁ * expDiffDiv T θ ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := fun θ _ ↦ by
    rw [paramCharFun_def]
    have hnn : 0 ≤ a₂₂ * (1 - a₁₁) * oneSubExpNegDiv T θ :=
      mul_nonneg (mul_nonneg ha₂₂ (sub_pos.mpr ha₁₁).le) (oneSubExpNegDiv_nonneg hT.le θ)
    linarith
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_const_nhds (x := a₁₁ - 1)).add_atTop
      ((tendsto_expDiffDiv_atTop hT).const_mul_atTop hoff))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
  exact hlow θ hθ

/-- Asymptotic limit of `h'(θ)` when `a₁₂ * a₂₁ > 0` and `T > 0`: `h'(θ) → +∞`. -/
theorem tendsto_paramCharFunDeriv_atTop_of_offDiag_pos {T : ℝ} (hT : 0 < T)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (ha₁₁ : a₁₁ < 1) (ha₂₂ : 0 ≤ a₂₂) (hoff : 0 < a₁₂ * a₂₁) :
    Tendsto (paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂) atTop atTop := by
  have hlow : ∀ᶠ θ in atTop,
      (a₁₂ * a₂₁ * (θ * T - 1) * Real.exp (θ * T) -
        paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 2 ≤
        paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    rw [paramCharFunDeriv_of_ne_zero T a₁₁ a₁₂ a₂₁ a₂₂ hθ.ne']
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg θ)
    have hnn : 0 ≤ a₂₂ * Real.exp (-θ * T) * (1 - a₁₁) * (1 + θ * T) :=
      mul_nonneg (mul_nonneg (mul_nonneg ha₂₂ (Real.exp_pos _).le) (sub_pos.mpr ha₁₁).le)
        (by nlinarith)
    linarith
  have hbig : Tendsto (fun θ : ℝ ↦ (a₁₂ * a₂₁ * (θ * T - 1) * Real.exp (θ * T) -
      paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 2) atTop atTop := by
    have hnum_low : ∀ᶠ θ in atTop, Real.exp (θ * T) / θ ^ 2 ≤
        (a₁₂ * a₂₁ * (θ * T - 1) * Real.exp (θ * T) - paramTau a₁₁ a₁₂ a₂₁ a₂₂) / θ ^ 2 := by
      have hlarge1 : ∀ᶠ θ in atTop, 2 ≤ a₁₂ * a₂₁ * (θ * T - 1) := by
        filter_upwards [eventually_ge_atTop ((2 / (a₁₂ * a₂₁) + 1) / T)] with θ hθ
        have h1 : 2 / (a₁₂ * a₂₁) ≤ θ * T - 1 := by
          have : 2 / (a₁₂ * a₂₁) + 1 ≤ θ * T := (div_le_iff₀ hT).mp hθ
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hoff.le
        rwa [mul_div_cancel₀ _ hoff.ne'] at h2
      have hlarge2 : ∀ᶠ θ in atTop, paramTau a₁₁ a₁₂ a₂₁ a₂₂ ≤ Real.exp (θ * T) :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hT)).eventually_ge_atTop _
      filter_upwards [hlarge1, hlarge2, eventually_gt_atTop (0 : ℝ)] with θ h1 h2 hθ
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg θ)
      have hexp1 : Real.exp (θ * T) ≤ (a₁₂ * a₂₁ * (θ * T - 1) - 1) * Real.exp (θ * T) := by
        nlinarith [Real.exp_pos (θ * T)]
      nlinarith
    have hexp_div : Tendsto (fun θ : ℝ ↦ Real.exp (θ * T) / θ ^ 2) atTop atTop := by
      have h : Tendsto (fun θ : ℝ ↦ T ^ 2 * (Real.exp (θ * T) / (θ * T) ^ 2)) atTop atTop :=
        ((Real.tendsto_exp_div_pow_atTop 2).comp
          (tendsto_id.atTop_mul_const hT)).const_mul_atTop (sq_pos_of_pos hT)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
      field_simp [hT.ne', hθ.ne']
    exact tendsto_atTop_mono' _ hnum_low hexp_div
  exact tendsto_atTop_mono' _ hlow hbig

/-- Under `0 < T`, `0 ≤ aᵢⱼ`, `a₁₁ < 1`, and `a₂₂ < 1 / T`, if `h(0) < 0`, then
`paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ 0` converges to zero. -/
theorem paramMatrix_lemma1_part_i {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 ≤ a₂₂)
    (ha₁₁ : a₁₁ < 1) (ha₂₂ : a₂₂ < 1 / T)
    (hh0 : paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 < 0) :
    IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ 0) :=
  (isConvergentToZero_paramMatrix_iff hT ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0 ha₁₁ ha₂₂ le_rfl).mpr hh0

private lemma exists_unique_zero_of_strictMono_of_neg_of_pos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hf_mono : StrictMonoOn f (Icc a b))
    (hfa : f a < 0) (hfb : 0 < f b) : ∃! x ∈ Icc a b, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf_cont ⟨hfa.le, hfb.le⟩
  refine ⟨x, ⟨hx, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact hf_mono.injOn hy hx (hfy.trans hfx.symm)

/-- Under `0 < T`, `0 ≤ a₁₁ < 1`, `0 < a₂₂ < 1 / T`, `a₁₂, a₂₁ ≥ 0`, `h(0) ≥ 0`, and `0 < τ`
(`τ = a₂₂(1 - a₁₁) - a₁₂ a₂₁`), `h` has a unique critical point `θ₁ > 0` with `h'(θ₁) = 0`:
- if `h(θ₁) < 0`, there exist roots `0 ≤ σ₁ < θ₁ < σ₂` (`σ₁ = 0` iff `h(0) = 0`) such that
  `paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ` converges to zero for `θ ≥ 0` if and only if `θ ∈ (σ₁, σ₂)`;
- if `h(θ₁) ≥ 0`, no `θ ≥ 0` has `paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ` convergent to zero. -/
theorem paramMatrix_lemma1_part_ii {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 < a₂₂)
    (ha₁₁ : a₁₁ < 1) (ha₂₂ : a₂₂ < 1 / T)
    (hh0 : 0 ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0)
    (htau : 0 < paramTau a₁₁ a₁₂ a₂₁ a₂₂) :
    ∃! θ₁ : ℝ, 0 < θ₁ ∧ paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ = 0 ∧
      ((paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ < 0 →
          ∃ σ₁ σ₂ : ℝ, 0 ≤ σ₁ ∧ σ₁ < θ₁ ∧ θ₁ < σ₂ ∧
            (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 = 0 ↔ σ₁ = 0) ∧
            paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ σ₁ = 0 ∧
            paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ σ₂ = 0 ∧
            ∀ θ ≥ 0, IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
              θ ∈ Ioo σ₁ σ₂) ∧
        (0 ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ →
          ∀ θ ≥ 0, ¬ IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ))) := by
  have hoff_pos : 0 < a₁₂ * a₂₁ := by
    by_contra hle
    push Not at hle
    have hoff0 : a₁₂ * a₂₁ = 0 := le_antisymm hle (mul_nonneg ha₁₂0 ha₂₁0)
    have hneg : paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 < 0 := by
      rw [paramCharFun_zero, hoff0, zero_mul, add_zero]
      have h1 : 0 < 1 - a₁₁ := sub_pos.mpr ha₁₁
      have h2 : a₂₂ * T < 1 := (lt_div_iff₀ hT).mp (by simpa [one_div] using ha₂₂)
      nlinarith
    linarith
  have hd0 : paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ 0 < 0 :=
    (paramCharFunDeriv_zero_lt_zero_iff hT a₁₁ a₁₂ a₂₁ a₂₂).mpr htau
  have hderiv_tend := tendsto_paramCharFunDeriv_atTop_of_offDiag_pos hT ha₁₁ ha₂₂0.le hoff_pos
  obtain ⟨B, hB, hB_pos⟩ := ((hderiv_tend.eventually_gt_atTop 0).and (Ioi_mem_atTop 0)).exists
  have hmono_d := strictMonoOn_paramCharFunDeriv hT ha₁₂0 ha₂₁0 ha₁₁ ha₂₂0
  obtain ⟨θ₁, ⟨hθ₁_mem, hθ₁_eq⟩, _⟩ := exists_unique_zero_of_strictMono_of_neg_of_pos
    hB_pos (continuous_paramCharFunDeriv hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn
    (hmono_d.mono Icc_subset_Ici_self) hd0 hB
  have hθ₁_pos : 0 < θ₁ := by
    rcases hθ₁_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0] at hθ₁_eq; linarith
    · exact hpos
  have hanti : StrictAntiOn (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Icc 0 θ₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 θ₁)
      (continuous_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [(hasDerivAt_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂ θ).deriv, ← hθ₁_eq]
    exact hmono_d hθ.1.le hθ₁_pos.le hθ.2
  have hmono : StrictMonoOn (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Ici θ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici θ₁)
      (continuous_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn fun θ hθ ↦ ?_
    rw [interior_Ici] at hθ
    rw [(hasDerivAt_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂ θ).deriv, ← hθ₁_eq]
    exact hmono_d hθ₁_pos.le (hθ₁_pos.le.trans hθ.le) hθ
  have hmin : ∀ θ ≥ 0, paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ ≤
      paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := fun θ hθ ↦ by
    rcases le_total θ θ₁ with hle | hge
    · exact hanti.antitoneOn ⟨hθ, hle⟩ ⟨hθ₁_pos.le, le_rfl⟩ hle
    · exact hmono.monotoneOn self_mem_Ici hge hge
  refine ⟨θ₁, ⟨hθ₁_pos, hθ₁_eq, ?_, ?_⟩, ?_⟩
  · intro hhθ₁
    have htend := tendsto_paramCharFun_atTop_of_offDiag_pos hT ha₁₁ ha₂₂0.le hoff_pos
    obtain ⟨C, hC_pos, hC_gt⟩ := ((htend.eventually_gt_atTop 0).and (Ioi_mem_atTop θ₁)).exists
    obtain ⟨σ₂, ⟨hσ₂_mem, hσ₂_eq⟩, _⟩ := exists_unique_zero_of_strictMono_of_neg_of_pos
      hC_gt (continuous_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn
      (hmono.mono Icc_subset_Ici_self) hhθ₁ hC_pos
    have hθ₁_lt_σ₂ : θ₁ < σ₂ := by
      rcases hσ₂_mem.1.eq_or_lt with h | h
      · exfalso; rw [← h] at hσ₂_eq; linarith
      · exact h
    rcases hh0.eq_or_lt with h0_eq | h0_pos
    · refine ⟨0, σ₂, le_rfl, hθ₁_pos, hθ₁_lt_σ₂, ⟨fun _ ↦ rfl, fun _ ↦ h0_eq.symm⟩,
        h0_eq.symm, hσ₂_eq, fun θ hθ ↦ ?_⟩
      rw [isConvergentToZero_paramMatrix_iff hT ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0.le ha₁₁ ha₂₂ hθ]
      constructor
      · intro hhθ
        refine ⟨lt_of_le_of_ne hθ (fun h0 ↦ by rw [← h0, ← h0_eq] at hhθ; linarith), ?_⟩
        by_contra hge
        push Not at hge
        have : 0 ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
          rw [← hσ₂_eq]
          exact hmono.monotoneOn hθ₁_lt_σ₂.le (hθ₁_lt_σ₂.le.trans hge) hge
        linarith
      · rintro ⟨hθ0, hθσ₂⟩
        rcases le_total θ θ₁ with hle | hge
        · exact (hanti ⟨le_rfl, hθ₁_pos.le⟩ ⟨hθ0.le, hle⟩ hθ0).trans_eq h0_eq.symm
        · exact (hmono hge hθ₁_lt_σ₂.le hθσ₂).trans_eq hσ₂_eq
    · obtain ⟨σ₁, hσ₁_mem, hσ₁_eq⟩ := intermediate_value_Icc' hθ₁_pos.le
        (continuous_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn ⟨hhθ₁.le, h0_pos.le⟩
      have hσ₁_pos : 0 < σ₁ :=
        lt_of_le_of_ne hσ₁_mem.1 (fun h0 ↦ by rw [← h0] at hσ₁_eq; linarith)
      have hσ₁_lt_θ₁ : σ₁ < θ₁ :=
        lt_of_le_of_ne hσ₁_mem.2 (fun h1 ↦ by rw [h1] at hσ₁_eq; linarith)
      refine ⟨σ₁, σ₂, hσ₁_pos.le, hσ₁_lt_θ₁, hθ₁_lt_σ₂,
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, hσ₁_eq, hσ₂_eq, fun θ hθ ↦ ?_⟩
      rw [isConvergentToZero_paramMatrix_iff hT ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0.le ha₁₁ ha₂₂ hθ]
      constructor
      · intro hhθ
        have hσ₁_lt_θ : σ₁ < θ := by
          by_contra hle
          push Not at hle
          have : 0 ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
            rw [← hσ₁_eq]
            exact hanti.antitoneOn ⟨hθ, hle.trans hσ₁_lt_θ₁.le⟩ hσ₁_mem hle
          linarith
        have hθ_lt_σ₂ : θ < σ₂ := by
          by_contra hge
          push Not at hge
          have : 0 ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ := by
            rw [← hσ₂_eq]
            exact hmono.monotoneOn hθ₁_lt_σ₂.le (hθ₁_lt_σ₂.le.trans hge) hge
          linarith
        exact ⟨hσ₁_lt_θ, hθ_lt_σ₂⟩
      · rintro ⟨hσ₁θ, hθσ₂⟩
        rcases le_total θ θ₁ with hle | hge
        · exact (hanti hσ₁_mem ⟨hθ, hle⟩ hσ₁θ).trans_eq hσ₁_eq
        · exact (hmono hge hθ₁_lt_σ₂.le hθσ₂).trans_eq hσ₂_eq
  · intro hhθ₁ θ hθ
    rw [isConvergentToZero_paramMatrix_iff hT ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0.le ha₁₁ ha₂₂ hθ]
    linarith [hmin θ hθ]
  · rintro θ' ⟨hθ'_pos, hθ'_eq, _⟩
    exact hmono_d.injOn hθ'_pos.le hθ₁_pos.le (hθ'_eq.trans hθ₁_eq.symm)

/-- When `0 < T`, `0 ≤ a₁₁ < 1`, `0 < a₂₂ < 1 / T`, `0 ≤ a₁₂, a₂₁`, `0 ≤ h(0)`, and `τ ≤ 0`,
`h'(θ) > 0` for all `θ > 0` (so `h'` has no positive zero) and `paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ`
never converges to zero for any `θ ≥ 0`. -/
theorem not_isConvergentToZero_paramMatrix_of_tau_nonpos {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) (ha₂₂0 : 0 < a₂₂)
    (ha₁₁ : a₁₁ < 1) (ha₂₂ : a₂₂ < 1 / T)
    (hh0 : 0 ≤ paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0)
    (htau : paramTau a₁₁ a₁₂ a₂₁ a₂₂ ≤ 0) :
    (∀ θ > 0, 0 < paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ) ∧
      (∀ θ ≥ 0, ¬ IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ)) := by
  have hd0 : 0 ≤ paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ 0 := by
    rw [paramCharFunDeriv_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) htau
  have hmono_d := strictMonoOn_paramCharFunDeriv hT ha₁₂0 ha₂₁0 ha₁₁ ha₂₂0
  have hd_pos : ∀ θ > 0, 0 < paramCharFunDeriv T a₁₁ a₁₂ a₂₁ a₂₂ θ := fun θ hθ ↦
    hd0.trans_lt (hmono_d self_mem_Ici hθ.le hθ)
  have hmono : StrictMonoOn (paramCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂).continuousOn fun θ hθ ↦ ?_
    rw [interior_Ici] at hθ
    rw [(hasDerivAt_paramCharFun hT.le a₁₁ a₁₂ a₂₁ a₂₂ θ).deriv]
    exact hd_pos θ hθ
  refine ⟨hd_pos, fun θ hθ ↦ ?_⟩
  rw [isConvergentToZero_paramMatrix_iff hT ha₁₁0 ha₁₂0 ha₂₁0 ha₂₂0.le ha₁₁ ha₂₂ hθ]
  have hle := hmono.monotoneOn self_mem_Ici hθ hθ
  linarith

/-- Degenerate diagonal case `a₂₂ = 0`: under `0 < T` and `0 ≤ a₁₁, a₁₂, a₂₁`,
`paramMatrix T a₁₁ a₁₂ a₂₁ 0 θ` converges to zero if and only if `a₁₁ < 1` and
`a₁₂ * a₂₁ * expDiffDiv T θ < 1 - a₁₁`. -/
theorem isConvergentToZero_paramMatrix_of_a22_eq_zero_iff {T a₁₁ a₁₂ a₂₁ θ : ℝ} (hT : 0 < T)
    (ha₁₁0 : 0 ≤ a₁₁) (ha₁₂0 : 0 ≤ a₁₂) (ha₂₁0 : 0 ≤ a₂₁) :
    IsConvergentToZero (paramMatrix T a₁₁ a₁₂ a₂₁ 0 θ) ↔
      a₁₁ < 1 ∧ a₁₂ * a₂₁ * expDiffDiv T θ < 1 - a₁₁ := by
  rw [isConvergentToZero_fin_two_iff (paramMatrix_nonneg hT.le ha₁₁0 ha₁₂0 ha₂₁0 le_rfl θ)]
  simp only [paramMatrix_zero_zero, paramMatrix_zero_one, paramMatrix_one_zero,
    paramMatrix_one_one, zero_mul, zero_lt_one, mul_zero, add_zero, true_and]
  constructor
  · rintro ⟨ha₁₁, hlt⟩; exact ⟨ha₁₁, by linarith⟩
  · rintro ⟨ha₁₁, hlt⟩; exact ⟨ha₁₁, by linarith⟩

end ParameterizedMatrix

section Erratum1

/-- Concrete parameter tuple `(T, a₁₁, a₁₂, a₂₁, a₂₂) = (1, 0, 1, 1, 1 / 2)` satisfying
`0 < T`, `0 ≤ a₁₁ < 1`, `0 < a₂₂ < 1 / T`, `0 ≤ a₁₂, a₂₁`, and `0 ≤ h(0)` while
`h'(0) = 1 / 4 > 0`. -/
theorem erratum1_deriv_zero_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) < 1 / 1 ∧
      0 ≤ paramCharFun 1 0 1 1 (1 / 2) 0 ∧
      paramCharFunDeriv 1 0 1 1 (1 / 2) 0 = 1 / 4 ∧
      0 < paramCharFunDeriv 1 0 1 1 (1 / 2) 0 := by
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [paramCharFun_zero]; norm_num
  · rw [paramCharFunDeriv_zero, paramTau_def]; norm_num
  · rw [paramCharFunDeriv_zero, paramTau_def]; norm_num

/-- Concrete parameter tuple `(T, a₁₁, a₁₂, a₂₁, a₂₂) = (1, 0, 1, 1, 1 / 2)` satisfying
`0 < T`, `0 ≤ a₁₁ < 1`, `0 < a₂₂ < 1 / T`, `0 ≤ a₁₂, a₂₁`, and `0 ≤ h(0)` for which
`h'(θ₁) > 0` (and thus `h'(θ₁) ≠ 0`) for every `θ₁ > 0`. -/
theorem erratum1_lemma1_ii_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 1 ∧
      0 ≤ paramCharFun 1 0 1 1 (1 / 2) 0 ∧
      ∀ θ₁ > 0, 0 < paramCharFunDeriv 1 0 1 1 (1 / 2) θ₁ ∧
        paramCharFunDeriv 1 0 1 1 (1 / 2) θ₁ ≠ 0 := by
  have hh0 : 0 ≤ paramCharFun 1 0 1 1 (1 / 2) 0 := by rw [paramCharFun_zero]; norm_num
  have htau : paramTau 0 1 1 (1 / 2) ≤ 0 := by rw [paramTau_def]; norm_num
  have hmain := not_isConvergentToZero_paramMatrix_of_tau_nonpos (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh0 htau
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, hh0, fun θ₁ hθ₁ ↦ ?_⟩
  have hpos := hmain.1 θ₁ hθ₁
  exact ⟨hpos, hpos.ne'⟩

end Erratum1

end Papers.arxiv_2407_21131
