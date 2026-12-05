module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Jawaharlal Ayyanathan, Ehsan
   Taheri, "Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control
   Problems", arXiv:2409.03884, https://arxiv.org/abs/2409.03884. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.StateTriggered
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time-Triggered Smooth Window Factors

Formalization under standard Lean axioms of the hyperbolic-tangent time-triggered Composite
Smooth Control (CSC) activation and window factors on `ℝ`, together with an analysis of the
printed trigger product and the sign-corrected smooth window trigger.

## Main declarations

- **Printed trigger factors and CSC bridge**: `onTrigger`, `printedOffTrigger`,
  `printedTriggerProduct`, `onTrigger_eq_cscSigmoid`.
- **Printed product bounds and limits**: `printedTriggerProduct_lt_half_on_Icc`,
  `printedTriggerProduct_midpoint_lt_quarter`, `printedTriggerProduct_gt_quarter_of_gt`,
  `tendsto_printedTriggerProduct_one_of_gt`, `tendsto_printedTriggerProduct_zero_of_mem_Ioo`.
- **Sign-corrected CSC window factor**: `offTrigger`, `windowTrigger`,
  `offTrigger_eq_onTrigger_neg`, `offTrigger_eq_cscSigmoid`, `windowTrigger_eq_cscSigmoid`.
- **Analytic and geometric properties**: strict `(0, 1)` range (`onTrigger_pos`,
  `onTrigger_lt_one`, `offTrigger_pos`, `offTrigger_lt_one`, `windowTrigger_pos`,
  `windowTrigger_lt_one`), reflection symmetry (`windowTrigger_symm`), midpoint peak
  (`windowTrigger_le_midpoint`), and exact derivatives (`hasDerivAt_onTrigger`,
  `hasDerivAt_offTrigger`, `hasDerivAt_windowTrigger`).
- **Sharp-smoothing limits and dominated convergence**: pointwise limits as `ρ → 0⁺`
  (`tendsto_windowTrigger_one_of_mem_Ioo`, `tendsto_windowTrigger_half_left`,
  `tendsto_windowTrigger_half_right`, `tendsto_windowTrigger_zero_of_lt`,
  `tendsto_windowTrigger_zero_of_gt`), interval-integral convergence
  (`tendsto_integral_windowTrigger_mul`), and the representative mission benchmark witness
  (`windowTrigger_benchmark_witness`).

## Source correspondence

Corresponds to Section 3 (`\label{sec:time_state_rdf}`, lines 165–184) of
`MainAASCO.tex` (`arXiv:2409.03884`).

## Formalization Notes

In `MainAASCO.tex` (`\label{eq:mu1mu2}`, lines 170–176), the
second trigger factor $\mu_2(t; t_2, \rho)$ is printed with $+\tanh((t - t_2)/\rho)$ rather than
$-\tanh((t - t_2)/\rho)$, and the accompanying text states that $\mu_1 \times \mu_2$ becomes $1$
on $[t_1, t_2]$ and $0$ elsewhere. For any $t_1 < t_2$ and $\rho > 0$, the printed product is
strictly below $1/2$ throughout $[t_1, t_2]$, strictly below $1/4$ at the midpoint
$(t_1 + t_2)/2$, converges to $0$ on $(t_1, t_2)$ as $\rho \to 0^+$, and is strictly above
$1/4$ on $(t_2, \infty)$ where it converges to $1$ as $\rho \to 0^+$. Replacing $+\tanh$ with
$-\tanh$ in `offTrigger` yields the smooth window factor `windowTrigger`, which satisfies all
intended window-activation, symmetry, unimodality, and integral convergence properties.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2409_03884

/-! ### Printed trigger factors and CSC sigmoid bridge -/

section PrintedTriggers

/-- Smooth turn-on trigger factor `μ₁(t; t₁, ρ) = (1 + tanh((t - t₁) / ρ)) / 2`. -/
noncomputable def onTrigger (t t₁ ρ : ℝ) : ℝ :=
  (1 + Real.tanh ((t - t₁) / ρ)) / 2

/-- Definitional unfolding of `onTrigger`. -/
lemma onTrigger_def (t t₁ ρ : ℝ) :
    onTrigger t t₁ ρ = (1 + Real.tanh ((t - t₁) / ρ)) / 2 := rfl

/-- Pointwise evaluation of `onTrigger`. -/
@[simp, grind =]
lemma onTrigger_apply (t t₁ ρ : ℝ) :
    onTrigger t t₁ ρ = (1 + Real.tanh ((t - t₁) / ρ)) / 2 := rfl

/-- Printed second trigger factor `μ₂(t; t₂, ρ) = (1 + tanh((t - t₂) / ρ)) / 2`. -/
noncomputable def printedOffTrigger (t t₂ ρ : ℝ) : ℝ :=
  (1 + Real.tanh ((t - t₂) / ρ)) / 2

/-- Definitional unfolding of `printedOffTrigger`. -/
lemma printedOffTrigger_def (t t₂ ρ : ℝ) :
    printedOffTrigger t t₂ ρ = (1 + Real.tanh ((t - t₂) / ρ)) / 2 := rfl

/-- Pointwise evaluation of `printedOffTrigger`. -/
@[simp, grind =]
lemma printedOffTrigger_apply (t t₂ ρ : ℝ) :
    printedOffTrigger t t₂ ρ = (1 + Real.tanh ((t - t₂) / ρ)) / 2 := rfl

/-- Product `μ₁(t; t₁, ρ) * μ₂(t; t₂, ρ)` of the printed trigger factors. -/
noncomputable def printedTriggerProduct (t t₁ t₂ ρ : ℝ) : ℝ :=
  onTrigger t t₁ ρ * printedOffTrigger t t₂ ρ

/-- Definitional unfolding of `printedTriggerProduct`. -/
lemma printedTriggerProduct_def (t t₁ t₂ ρ : ℝ) :
    printedTriggerProduct t t₁ t₂ ρ = onTrigger t t₁ ρ * printedOffTrigger t t₂ ρ := rfl

/-- Pointwise evaluation of `printedTriggerProduct`. -/
@[simp, grind =]
lemma printedTriggerProduct_apply (t t₁ t₂ ρ : ℝ) :
    printedTriggerProduct t t₁ t₂ ρ =
      ((1 + Real.tanh ((t - t₁) / ρ)) / 2) * ((1 + Real.tanh ((t - t₂) / ρ)) / 2) := rfl

/-- Coincidence of `printedOffTrigger` with `onTrigger`. -/
lemma printedOffTrigger_eq_onTrigger (t t₂ ρ : ℝ) :
    printedOffTrigger t t₂ ρ = onTrigger t t₂ ρ := rfl

/-- Bridge between `onTrigger` and `Optimization.cscSigmoid`: since `Optimization.cscSigmoid`
activates on negative trigger coordinates, `onTrigger t t₁ ρ` equals
`Optimization.cscSigmoid (fun _ : Fin 1 ↦ t₁ - t) ρ⁻¹`. -/
theorem onTrigger_eq_cscSigmoid (t t₁ ρ : ℝ) :
    onTrigger t t₁ ρ = Optimization.cscSigmoid (fun _ : Fin 1 ↦ t₁ - t) ρ⁻¹ := by
  rw [onTrigger_apply, Optimization.cscSigmoid_def, Fin.prod_univ_one]
  have harg : ρ⁻¹ * (t₁ - t) = -((t - t₁) / ρ) := by ring
  rw [harg, Real.tanh_neg]
  ring

end PrintedTriggers

/-! ### Repaired CSC window trigger factor and bridges -/

section RepairedTriggers

/-- Sign-corrected smooth turn-off trigger factor `(1 - tanh((t - t₂) / ρ)) / 2`. -/
noncomputable def offTrigger (t t₂ ρ : ℝ) : ℝ :=
  (1 - Real.tanh ((t - t₂) / ρ)) / 2

/-- Definitional unfolding of `offTrigger`. -/
lemma offTrigger_def (t t₂ ρ : ℝ) :
    offTrigger t t₂ ρ = (1 - Real.tanh ((t - t₂) / ρ)) / 2 := rfl

/-- Pointwise evaluation of `offTrigger`. -/
@[simp, grind =]
lemma offTrigger_apply (t t₂ ρ : ℝ) :
    offTrigger t t₂ ρ = (1 - Real.tanh ((t - t₂) / ρ)) / 2 := rfl

/-- Repaired smooth time-window trigger factor `onTrigger t t₁ ρ * offTrigger t t₂ ρ`. -/
noncomputable def windowTrigger (t t₁ t₂ ρ : ℝ) : ℝ :=
  onTrigger t t₁ ρ * offTrigger t t₂ ρ

/-- Definitional unfolding of `windowTrigger`. -/
lemma windowTrigger_def (t t₁ t₂ ρ : ℝ) :
    windowTrigger t t₁ t₂ ρ = onTrigger t t₁ ρ * offTrigger t t₂ ρ := rfl

/-- Pointwise evaluation of `windowTrigger`. -/
@[simp, grind =]
lemma windowTrigger_apply (t t₁ t₂ ρ : ℝ) :
    windowTrigger t t₁ t₂ ρ =
      ((1 + Real.tanh ((t - t₁) / ρ)) / 2) * ((1 - Real.tanh ((t - t₂) / ρ)) / 2) := rfl

/-- Time-reversal identity relating `offTrigger` and `onTrigger`:
`offTrigger t t₂ ρ = onTrigger t₂ t ρ`. -/
theorem offTrigger_eq_onTrigger_neg (t t₂ ρ : ℝ) :
    offTrigger t t₂ ρ = onTrigger t₂ t ρ := by
  rw [offTrigger_apply, onTrigger_apply]
  have harg : (t₂ - t) / ρ = -((t - t₂) / ρ) := by ring
  rw [harg, Real.tanh_neg]
  ring

/-- Bridge between `offTrigger` and `Optimization.cscSigmoid`:
`offTrigger t t₂ ρ = Optimization.cscSigmoid (fun _ : Fin 1 ↦ t - t₂) ρ⁻¹`. -/
theorem offTrigger_eq_cscSigmoid (t t₂ ρ : ℝ) :
    offTrigger t t₂ ρ = Optimization.cscSigmoid (fun _ : Fin 1 ↦ t - t₂) ρ⁻¹ := by
  rw [offTrigger_eq_onTrigger_neg, onTrigger_eq_cscSigmoid]

/-- Two-coordinate CSC sigmoid representation of `windowTrigger`:
`windowTrigger t t₁ t₂ ρ = Optimization.cscSigmoid ![t₁ - t, t - t₂] ρ⁻¹`. -/
theorem windowTrigger_eq_cscSigmoid (t t₁ t₂ ρ : ℝ) :
    windowTrigger t t₁ t₂ ρ = Optimization.cscSigmoid ![t₁ - t, t - t₂] ρ⁻¹ := by
  rw [windowTrigger_def, onTrigger_eq_cscSigmoid, offTrigger_eq_cscSigmoid,
    Optimization.cscSigmoid_def, Optimization.cscSigmoid_def, Optimization.cscSigmoid_def,
    Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_two]
  simp

end RepairedTriggers

/-! ### Strict `(0, 1)` bounds, symmetry, and unimodality -/

section BoundsAndSymmetry

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  have hexp : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (sub_pos.mpr hexp) (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))

private lemma tanh_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.tanh x ≤ 0 := by
  rcases eq_or_lt_of_le hx with rfl | hxlt
  · simp
  · have hpos : 0 < Real.tanh (-x) := tanh_pos_of_pos (neg_pos.mpr hxlt)
    rw [Real.tanh_neg] at hpos
    linarith

/-- For all `t, t₁, ρ : ℝ`, `0 < onTrigger t t₁ ρ`. -/
theorem onTrigger_pos (t t₁ ρ : ℝ) : 0 < onTrigger t t₁ ρ := by
  rw [onTrigger_apply]
  linarith [Real.neg_one_lt_tanh ((t - t₁) / ρ)]

/-- For all `t, t₁, ρ : ℝ`, `onTrigger t t₁ ρ < 1`. -/
theorem onTrigger_lt_one (t t₁ ρ : ℝ) : onTrigger t t₁ ρ < 1 := by
  rw [onTrigger_apply]
  linarith [Real.tanh_lt_one ((t - t₁) / ρ)]

/-- For all `t, t₂, ρ : ℝ`, `0 < printedOffTrigger t t₂ ρ`. -/
theorem printedOffTrigger_pos (t t₂ ρ : ℝ) : 0 < printedOffTrigger t t₂ ρ :=
  onTrigger_pos t t₂ ρ

/-- For all `t, t₂, ρ : ℝ`, `printedOffTrigger t t₂ ρ < 1`. -/
theorem printedOffTrigger_lt_one (t t₂ ρ : ℝ) : printedOffTrigger t t₂ ρ < 1 :=
  onTrigger_lt_one t t₂ ρ

/-- For all `t, t₂, ρ : ℝ`, `0 < offTrigger t t₂ ρ`. -/
theorem offTrigger_pos (t t₂ ρ : ℝ) : 0 < offTrigger t t₂ ρ := by
  rw [offTrigger_eq_onTrigger_neg]
  exact onTrigger_pos t₂ t ρ

/-- For all `t, t₂, ρ : ℝ`, `offTrigger t t₂ ρ < 1`. -/
theorem offTrigger_lt_one (t t₂ ρ : ℝ) : offTrigger t t₂ ρ < 1 := by
  rw [offTrigger_eq_onTrigger_neg]
  exact onTrigger_lt_one t₂ t ρ

/-- For all `t, t₁, t₂, ρ : ℝ`, `0 < windowTrigger t t₁ t₂ ρ`. -/
theorem windowTrigger_pos (t t₁ t₂ ρ : ℝ) : 0 < windowTrigger t t₁ t₂ ρ := by
  rw [windowTrigger_def]
  exact mul_pos (onTrigger_pos t t₁ ρ) (offTrigger_pos t t₂ ρ)

/-- For all `t, t₁, t₂, ρ : ℝ`, `windowTrigger t t₁ t₂ ρ < 1`. -/
theorem windowTrigger_lt_one (t t₁ t₂ ρ : ℝ) : windowTrigger t t₁ t₂ ρ < 1 := by
  rw [windowTrigger_def]
  exact (mul_lt_of_lt_one_left (offTrigger_pos t t₂ ρ) (onTrigger_lt_one t t₁ ρ)).trans
    (offTrigger_lt_one t t₂ ρ)

/-- Midpoint reflection symmetry of `windowTrigger`:
`windowTrigger (t₁ + t₂ - t) t₁ t₂ ρ = windowTrigger t t₁ t₂ ρ`. -/
theorem windowTrigger_symm (t t₁ t₂ ρ : ℝ) :
    windowTrigger (t₁ + t₂ - t) t₁ t₂ ρ = windowTrigger t t₁ t₂ ρ := by
  rw [windowTrigger_def, windowTrigger_def, offTrigger_eq_onTrigger_neg,
    offTrigger_eq_onTrigger_neg]
  have h1 : t₁ + t₂ - t - t₁ = t₂ - t := by ring
  have h2 : t₂ - (t₁ + t₂ - t) = t - t₁ := by ring
  simp only [onTrigger_apply, h1, h2]
  exact mul_comm _ _

private lemma onTrigger_eq_inv_one_add_exp (t t₁ ρ : ℝ) :
    onTrigger t t₁ ρ = (1 + Real.exp (-2 * ((t - t₁) / ρ)))⁻¹ := by
  rw [onTrigger_eq_cscSigmoid, Optimization.cscSigmoid_eq_rashsSigmoid_two_mul,
    Optimization.rashsSigmoid_def, Fin.prod_univ_one]
  rw [show 2 * ρ⁻¹ * (t₁ - t) = -2 * ((t - t₁) / ρ) by rw [div_eq_mul_inv]; ring]

/-- Global midpoint peak inequality: for `t₁ ≤ t₂` and `0 < ρ`, `windowTrigger t t₁ t₂ ρ` attains
its maximum at the interval midpoint `(t₁ + t₂) / 2`. -/
theorem windowTrigger_le_midpoint {t t₁ t₂ ρ : ℝ} (_h12 : t₁ ≤ t₂) (_hρ : 0 < ρ) :
    windowTrigger t t₁ t₂ ρ ≤ windowTrigger ((t₁ + t₂) / 2) t₁ t₂ ρ := by
  rw [windowTrigger_def, windowTrigger_def, offTrigger_eq_onTrigger_neg,
    offTrigger_eq_onTrigger_neg, onTrigger_eq_inv_one_add_exp, onTrigger_eq_inv_one_add_exp,
    onTrigger_eq_inv_one_add_exp, onTrigger_eq_inv_one_add_exp, ← mul_inv, ← mul_inv]
  set a : ℝ := (t - t₁) / ρ
  set b : ℝ := (t₂ - t) / ρ
  have hm1 : ((t₁ + t₂) / 2 - t₁) / ρ = (a + b) / 2 := by
    dsimp [a, b]; ring
  have hm2 : (t₂ - (t₁ + t₂) / 2) / ρ = (a + b) / 2 := by
    dsimp [a, b]; ring
  rw [hm1, hm2]
  have hpos : 0 < (1 + Real.exp (-2 * ((a + b) / 2))) * (1 + Real.exp (-2 * ((a + b) / 2))) := by
    positivity
  refine inv_anti₀ hpos ?_
  have h2a : Real.exp (-2 * a) = Real.exp (-a) * Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2b : Real.exp (-2 * b) = Real.exp (-b) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hab : Real.exp (-2 * ((a + b) / 2)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2a, h2b, hab]
  linear_combination sq_nonneg (Real.exp (-a) - Real.exp (-b))

end BoundsAndSymmetry

/-! ### Printed trigger product erratum disproofs -/

section PrintedErrata

/-- For any `t₁ < t₂`, `0 < ρ`, and `t ∈ [t₁, t₂]`, the printed trigger product is strictly
less than `1 / 2` (and hence never approaches `1` anywhere on `[t₁, t₂]`). -/
theorem printedTriggerProduct_lt_half_on_Icc {t t₁ t₂ ρ : ℝ} (_h12 : t₁ < t₂) (hρ : 0 < ρ)
    (ht : t ∈ Set.Icc t₁ t₂) : printedTriggerProduct t t₁ t₂ ρ < 1 / 2 := by
  rw [printedTriggerProduct_def]
  have h1 : onTrigger t t₁ ρ < 1 := onTrigger_lt_one t t₁ ρ
  have h2pos : 0 < printedOffTrigger t t₂ ρ := printedOffTrigger_pos t t₂ ρ
  have harg : (t - t₂) / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hρ.le
  have htanh : Real.tanh ((t - t₂) / ρ) ≤ 0 := tanh_nonpos_of_nonpos harg
  have h2le : printedOffTrigger t t₂ ρ ≤ 1 / 2 := by
    rw [printedOffTrigger_apply]
    linarith
  exact (mul_lt_of_lt_one_left h2pos h1).trans_le h2le

/-- At the interval midpoint `(t₁ + t₂) / 2` with `t₁ < t₂` and `0 < ρ`, the printed trigger
product is strictly less than `1 / 4`. -/
theorem printedTriggerProduct_midpoint_lt_quarter {t₁ t₂ ρ : ℝ} (h12 : t₁ < t₂) (hρ : 0 < ρ) :
    printedTriggerProduct ((t₁ + t₂) / 2) t₁ t₂ ρ < 1 / 4 := by
  set u : ℝ := (t₂ - t₁) / (2 * ρ)
  have hu : 0 < u := div_pos (sub_pos.mpr h12) (mul_pos zero_lt_two hρ)
  have htanh : 0 < Real.tanh u := tanh_pos_of_pos hu
  have h1 : ((t₁ + t₂) / 2 - t₁) / ρ = u := by dsimp [u]; ring
  have h2 : ((t₁ + t₂) / 2 - t₂) / ρ = -u := by dsimp [u]; ring
  rw [printedTriggerProduct_apply, h1, h2, Real.tanh_neg]
  have hprod : ((1 + Real.tanh u) / 2) * ((1 + -Real.tanh u) / 2) =
      (1 - Real.tanh u ^ 2) / 4 := by ring
  rw [hprod]
  have hsq : 0 < Real.tanh u ^ 2 := sq_pos_of_pos htanh
  linarith

/-- Beyond the upper endpoint (`t₂ < t`, with `t₁ < t₂` and `0 < ρ`), the printed trigger product
exceeds `1 / 4` instead of vanishing. -/
theorem printedTriggerProduct_gt_quarter_of_gt {t t₁ t₂ ρ : ℝ} (h12 : t₁ < t₂) (hρ : 0 < ρ)
    (ht : t₂ < t) : 1 / 4 < printedTriggerProduct t t₁ t₂ ρ := by
  have ht1 : t₁ < t := h12.trans ht
  have htanh1 : 0 < Real.tanh ((t - t₁) / ρ) :=
    tanh_pos_of_pos (div_pos (sub_pos.mpr ht1) hρ)
  have htanh2 : 0 < Real.tanh ((t - t₂) / ρ) :=
    tanh_pos_of_pos (div_pos (sub_pos.mpr ht) hρ)
  rw [printedTriggerProduct_apply]
  have h1 : (1 / 2 : ℝ) < (1 + Real.tanh ((t - t₁) / ρ)) / 2 := by linarith
  have h2 : (1 / 2 : ℝ) < (1 + Real.tanh ((t - t₂) / ρ)) / 2 := by linarith
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ < ((1 + Real.tanh ((t - t₁) / ρ)) / 2) * ((1 + Real.tanh ((t - t₂) / ρ)) / 2) :=
      mul_lt_mul'' h1 h2 (by norm_num) (by norm_num)

end PrintedErrata

/-! ### Derivatives and continuity -/

section Derivatives

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq x
  rw [hsq]

/-- Exact time derivative of `onTrigger` in terms of `Real.cosh`. -/
theorem hasDerivAt_onTrigger (t t₁ ρ : ℝ) :
    HasDerivAt (fun s ↦ onTrigger s t₁ ρ) (1 / (2 * ρ * Real.cosh ((t - t₁) / ρ) ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₁) / ρ) (1 / ρ) t := by
    simpa using ((hasDerivAt_id t).sub_const t₁).div_const ρ
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.tanh ((s - t₁) / ρ))
      ((1 / Real.cosh ((t - t₁) / ρ) ^ 2) * (1 / ρ)) t :=
    HasDerivAt.comp (h := fun s ↦ (s - t₁) / ρ) t (hasDerivAt_tanh ((t - t₁) / ρ)) h1
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 + Real.tanh ((s - t₁) / ρ)) / 2)
      (((1 / Real.cosh ((t - t₁) / ρ) ^ 2) * (1 / ρ)) / 2) t :=
    (h2.const_add 1).div_const 2
  have hfn : (fun s ↦ onTrigger s t₁ ρ) = fun s ↦ (1 + Real.tanh ((s - t₁) / ρ)) / 2 := rfl
  rw [hfn]
  convert h3 using 1
  rw [one_div, one_div, one_div, div_eq_mul_inv, mul_inv, mul_inv]
  ring

/-- Exact time derivative of `offTrigger` in terms of `Real.cosh`. -/
theorem hasDerivAt_offTrigger (t t₂ ρ : ℝ) :
    HasDerivAt (fun s ↦ offTrigger s t₂ ρ) (-1 / (2 * ρ * Real.cosh ((t - t₂) / ρ) ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₂) / ρ) (1 / ρ) t := by
    simpa using ((hasDerivAt_id t).sub_const t₂).div_const ρ
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.tanh ((s - t₂) / ρ))
      ((1 / Real.cosh ((t - t₂) / ρ) ^ 2) * (1 / ρ)) t :=
    HasDerivAt.comp (h := fun s ↦ (s - t₂) / ρ) t (hasDerivAt_tanh ((t - t₂) / ρ)) h1
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 - Real.tanh ((s - t₂) / ρ)) / 2)
      (-((1 / Real.cosh ((t - t₂) / ρ) ^ 2) * (1 / ρ)) / 2) t :=
    (h2.const_sub 1).div_const 2
  have hfn : (fun s ↦ offTrigger s t₂ ρ) = fun s ↦ (1 - Real.tanh ((s - t₂) / ρ)) / 2 := rfl
  rw [hfn]
  convert h3 using 1
  rw [neg_div, neg_div, one_div, one_div, one_div, div_eq_mul_inv, mul_inv, mul_inv]
  ring

/-- Exact time derivative of `windowTrigger` in terms of `Real.cosh`. -/
theorem hasDerivAt_windowTrigger (t t₁ t₂ ρ : ℝ) :
    HasDerivAt (fun s ↦ windowTrigger s t₁ t₂ ρ)
      (offTrigger t t₂ ρ / (2 * ρ * Real.cosh ((t - t₁) / ρ) ^ 2) -
        onTrigger t t₁ ρ / (2 * ρ * Real.cosh ((t - t₂) / ρ) ^ 2)) t := by
  have hfn : (fun s ↦ windowTrigger s t₁ t₂ ρ) =
      (fun s ↦ onTrigger s t₁ ρ) * (fun s ↦ offTrigger s t₂ ρ) := rfl
  rw [hfn]
  convert (hasDerivAt_onTrigger t t₁ ρ).mul (hasDerivAt_offTrigger t t₂ ρ) using 1
  ring

/-- `onTrigger · t₁ ρ` is continuous on `ℝ` for every `t₁, ρ : ℝ`. -/
theorem continuous_onTrigger (t₁ ρ : ℝ) :
    Continuous (fun t ↦ onTrigger t t₁ ρ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_onTrigger t t₁ ρ).continuousAt

/-- `offTrigger · t₂ ρ` is continuous on `ℝ` for every `t₂, ρ : ℝ`. -/
theorem continuous_offTrigger (t₂ ρ : ℝ) :
    Continuous (fun t ↦ offTrigger t t₂ ρ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_offTrigger t t₂ ρ).continuousAt

/-- `windowTrigger · t₁ t₂ ρ` is continuous on `ℝ` for every `t₁, t₂, ρ : ℝ`. -/
theorem continuous_windowTrigger (t₁ t₂ ρ : ℝ) :
    Continuous (fun t ↦ windowTrigger t t₁ t₂ ρ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_windowTrigger t t₁ t₂ ρ).continuousAt

end Derivatives

/-! ### Sharp-smoothing limits as `ρ → 0⁺` -/

section SharpLimits

private lemma tendsto_onTrigger_one_of_lt {t a : ℝ} (ha : a < t) :
    Tendsto (fun ρ ↦ onTrigger t a ρ) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [onTrigger_eq_cscSigmoid]
  have hneg : ∀ _ : Fin 1, a - t < 0 := fun _ ↦ sub_neg.mpr ha
  exact (Optimization.tendsto_cscSigmoid_atTop_one_of_neg hneg).comp tendsto_inv_nhdsGT_zero

private lemma tendsto_onTrigger_zero_of_lt {t a : ℝ} (ht : t < a) :
    Tendsto (fun ρ ↦ onTrigger t a ρ) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [onTrigger_eq_cscSigmoid]
  have hpos : ∃ _ : Fin 1, 0 < a - t := ⟨0, sub_pos.mpr ht⟩
  exact (Optimization.tendsto_cscSigmoid_atTop_zero_of_pos hpos).comp tendsto_inv_nhdsGT_zero

private lemma tendsto_offTrigger_one_of_lt {t b : ℝ} (ht : t < b) :
    Tendsto (fun ρ ↦ offTrigger t b ρ) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [offTrigger_eq_onTrigger_neg]
  exact tendsto_onTrigger_one_of_lt ht

private lemma tendsto_offTrigger_zero_of_lt {t b : ℝ} (hb : b < t) :
    Tendsto (fun ρ ↦ offTrigger t b ρ) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [offTrigger_eq_onTrigger_neg]
  exact tendsto_onTrigger_zero_of_lt hb

/-- For `t₁ < t₂` and `t₂ < t`, the printed trigger product converges to `1` as `ρ → 0⁺`
(rather than `0`). -/
theorem tendsto_printedTriggerProduct_one_of_gt {t t₁ t₂ : ℝ} (h12 : t₁ < t₂) (ht : t₂ < t) :
    Tendsto (fun ρ ↦ printedTriggerProduct t t₁ t₂ ρ) (𝓝[>] 0) (𝓝 1) := by
  have h1 := tendsto_onTrigger_one_of_lt (h12.trans ht)
  have h2 := tendsto_onTrigger_one_of_lt ht
  simpa [printedTriggerProduct_def, printedOffTrigger] using h1.mul h2

/-- For `t ∈ (t₁, t₂)`, the printed trigger product converges to `0` as `ρ → 0⁺`
(rather than `1`). -/
theorem tendsto_printedTriggerProduct_zero_of_mem_Ioo {t t₁ t₂ : ℝ} (ht : t ∈ Set.Ioo t₁ t₂) :
    Tendsto (fun ρ ↦ printedTriggerProduct t t₁ t₂ ρ) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_onTrigger_one_of_lt ht.1
  have h2 := tendsto_onTrigger_zero_of_lt ht.2
  simpa [printedTriggerProduct_def, printedOffTrigger] using h1.mul h2

/-- Interior limit of `windowTrigger`: for `t ∈ (t₁, t₂)`, `windowTrigger t t₁ t₂ ρ → 1`
as `ρ → 0⁺`. -/
theorem tendsto_windowTrigger_one_of_mem_Ioo {t t₁ t₂ : ℝ} (ht : t ∈ Set.Ioo t₁ t₂) :
    Tendsto (fun ρ ↦ windowTrigger t t₁ t₂ ρ) (𝓝[>] 0) (𝓝 1) := by
  have h1 := tendsto_onTrigger_one_of_lt ht.1
  have h2 := tendsto_offTrigger_one_of_lt ht.2
  simpa [windowTrigger_def] using h1.mul h2

/-- Left-endpoint limit of `windowTrigger`: for `t₁ < t₂`, `windowTrigger t₁ t₁ t₂ ρ → 1 / 2`
as `ρ → 0⁺`. -/
theorem tendsto_windowTrigger_half_left {t₁ t₂ : ℝ} (h12 : t₁ < t₂) :
    Tendsto (fun ρ ↦ windowTrigger t₁ t₁ t₂ ρ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 : (fun ρ ↦ onTrigger t₁ t₁ ρ) = fun _ ↦ (1 / 2 : ℝ) := by
    ext ρ
    simp [onTrigger_apply]
  have h2 := tendsto_offTrigger_one_of_lt h12
  simpa [windowTrigger_def, h1] using tendsto_const_nhds.mul h2

/-- Right-endpoint limit of `windowTrigger`: for `t₁ < t₂`, `windowTrigger t₂ t₁ t₂ ρ → 1 / 2`
as `ρ → 0⁺`. -/
theorem tendsto_windowTrigger_half_right {t₁ t₂ : ℝ} (h12 : t₁ < t₂) :
    Tendsto (fun ρ ↦ windowTrigger t₂ t₁ t₂ ρ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hsym : (fun ρ ↦ windowTrigger t₂ t₁ t₂ ρ) = fun ρ ↦ windowTrigger t₁ t₁ t₂ ρ := by
    ext ρ
    rw [← windowTrigger_symm t₂ t₁ t₂ ρ]
    congr 1
    ring
  rw [hsym]
  exact tendsto_windowTrigger_half_left h12

/-- Left exterior limit of `windowTrigger`: for `t₁ ≤ t₂` and `t < t₁`,
`windowTrigger t t₁ t₂ ρ → 0` as `ρ → 0⁺`. -/
theorem tendsto_windowTrigger_zero_of_lt {t t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (ht : t < t₁) :
    Tendsto (fun ρ ↦ windowTrigger t t₁ t₂ ρ) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_onTrigger_zero_of_lt ht
  have h2 := tendsto_offTrigger_one_of_lt (lt_of_lt_of_le ht h12)
  simpa [windowTrigger_def] using h1.mul h2

/-- Right exterior limit of `windowTrigger`: for `t₁ ≤ t₂` and `t₂ < t`,
`windowTrigger t t₁ t₂ ρ → 0` as `ρ → 0⁺`. -/
theorem tendsto_windowTrigger_zero_of_gt {t t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (ht : t₂ < t) :
    Tendsto (fun ρ ↦ windowTrigger t t₁ t₂ ρ) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_onTrigger_one_of_lt (lt_of_le_of_lt h12 ht)
  have h2 := tendsto_offTrigger_zero_of_lt ht
  simpa [windowTrigger_def] using h1.mul h2

end SharpLimits

/-! ### Dominated convergence of interval integrals -/

section DominatedConvergence

/-- As `ρ → 0⁺`, the `windowTrigger`-weighted interval integral over `t₀..tf` converges to the
sharp restriction integral over `t₁..t₂` for any interval-integrable integrand `g`. -/
theorem tendsto_integral_windowTrigger_mul {g : ℝ → ℝ} {t₀ t₁ t₂ tf : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ < t₂) (h2f : t₂ ≤ tf)
    (hg : IntervalIntegrable g volume t₀ tf) :
    Tendsto (fun ρ ↦ ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * g t)
      (𝓝[>] 0) (𝓝 (∫ t in t₁..t₂, g t)) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioc t₁ t₂) g
  have hint_eq : ∫ t in t₀..tf, f t = ∫ t in t₁..t₂, g t := by
    have h0f : t₀ ≤ tf := h01.trans (h12.le.trans h2f)
    rw [intervalIntegral.integral_of_le h0f,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioc t₀ tf ∩ Set.Ioc t₁ t₂ = Set.Ioc t₁ t₂ :=
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc h01 h2f)
    rw [hinter, ← intervalIntegral.integral_of_le h12.le]
  rw [← hint_eq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖g t‖) ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun ρ ↦ ?_
    exact (continuous_windowTrigger t₁ t₂ ρ).aestronglyMeasurable.mul hg.def'.aestronglyMeasurable
  · refine Eventually.of_forall fun ρ ↦ Eventually.of_forall fun t _ ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (windowTrigger_pos t t₁ t₂ ρ).le]
    exact mul_le_of_le_one_left (norm_nonneg (g t)) (windowTrigger_lt_one t t₁ t₂ ρ).le
  · have ht1_ae : ∀ᵐ t ∂volume, t ≠ t₁ := ae_iff.mpr (by simp)
    have ht2_ae : ∀ᵐ t ∂volume, t ≠ t₂ := ae_iff.mpr (by simp)
    filter_upwards [ht1_ae, ht2_ae] with t ht1 ht2 _
    rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
    · have hnot : t ∉ Set.Ioc t₁ t₂ := fun h ↦ hlt1.asymm h.1
      simp only [f, Set.indicator_of_notMem hnot]
      simpa using (tendsto_windowTrigger_zero_of_lt h12.le hlt1).mul_const (g t)
    · rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
      · have hmem : t ∈ Set.Ioc t₁ t₂ := ⟨hgt1, hlt2.le⟩
        simp only [f, Set.indicator_of_mem hmem]
        simpa using (tendsto_windowTrigger_one_of_mem_Ioo ⟨hgt1, hlt2⟩).mul_const (g t)
      · have hnot : t ∉ Set.Ioc t₁ t₂ := fun h ↦ hgt2.not_ge h.2
        simp only [f, Set.indicator_of_notMem hnot]
        simpa using (tendsto_windowTrigger_zero_of_gt h12.le hgt2).mul_const (g t)

end DominatedConvergence

/-! ### Representative mission benchmark witness -/

section BenchmarkWitness

/-- Representative mission benchmark witness (`t₁ = 200`, `t₂ = 700`, `ρ = 1e-5`): at the
midpoint `t = 450`, `windowTrigger` lies within `1e-10` of `1`, whereas `printedTriggerProduct`
is strictly below `1 / 4`. -/
theorem windowTrigger_benchmark_witness :
    1 - windowTrigger 450 200 700 (1e-5) < 1e-10 ∧
      printedTriggerProduct 450 200 700 (1e-5) < 1 / 4 := by
  refine ⟨?_, ?_⟩
  · have hon : onTrigger 450 200 (1e-5) = (1 + Real.exp (-50000000))⁻¹ := by
      rw [onTrigger_eq_inv_one_add_exp]
      congr 2
      norm_num
    have hoff : offTrigger 450 700 (1e-5) = (1 + Real.exp (-50000000))⁻¹ := by
      rw [offTrigger_eq_onTrigger_neg, onTrigger_eq_inv_one_add_exp]
      congr 2
      norm_num
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp50 : (2 : ℝ) ^ 35 < Real.exp 50000000 := by
      have h50 : Real.exp 50000000 = Real.exp 1 ^ 50000000 := by simp
      have hpow1 : (2 : ℝ) ^ 35 ≤ (2 : ℝ) ^ 50000000 :=
        pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hpow2 : (2 : ℝ) ^ 50000000 < Real.exp 1 ^ 50000000 := by
        gcongr
      exact h50 ▸ hpow1.trans_lt hpow2
    have hexp_neg : Real.exp (-50000000) < 1 / (3 * 10 ^ 10) := by
      rw [Real.exp_neg, one_div]
      refine inv_strictAnti₀ (by norm_num) ?_
      linarith
    set e : ℝ := Real.exp (-50000000)
    have he_pos : 0 < e := Real.exp_pos _
    have hdiff : 1 - (1 + e)⁻¹ * (1 + e)⁻¹ = (2 * e + e ^ 2) / (1 + e) ^ 2 := by
      have hne : (1 + e : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [windowTrigger_def, hon, hoff, hdiff]
    have hle1 : (2 * e + e ^ 2) / (1 + e) ^ 2 ≤ 2 * e + e ^ 2 := by
      refine div_le_self (by positivity) ?_
      have : 1 ≤ (1 + e) ^ 2 := by nlinarith
      exact this
    have he_lt1 : e < 1 := hexp_neg.trans (by norm_num)
    have hsq_lt : e ^ 2 < e := by nlinarith
    have hbound : 2 * e + e ^ 2 < 3 * e := by linarith
    have h3e : 3 * e < 1e-10 := by
      have : 3 * e < 3 * (1 / (3 * 10 ^ 10)) := by linarith
      linarith
    exact hle1.trans_lt (hbound.trans h3e)
  · have hmid : (200 + 700 : ℝ) / 2 = 450 := by norm_num
    rw [← hmid]
    exact printedTriggerProduct_midpoint_lt_quarter (by norm_num) (by norm_num)

end BenchmarkWitness

end Papers.arxiv_2409_03884
