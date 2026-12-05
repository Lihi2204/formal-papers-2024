module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.GlobalRay

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower Exponential and Variation-of-Constants Comparison Lemmas (`arXiv:2412.03678`)

Scalar right-derivative lower exponential comparison lemmas, variation-of-constants lower bounds
and equalities, positivity-propagation steps, and `[t₀, ∞)`-shifted global ODE solution helpers
supporting the backstepping CBF safety theorem (`\label{thrm_1}`, `\eqref{h_j}`, `\eqref{h_n}`,
lines 316–343) in `root.tex`.

## Main declarations

* `ODE.mul_exp_le_of_hasDerivWithinAt_ge_neg_mul_Icc`,
  `ODE.mul_exp_le_of_hasDerivWithinAt_ge_neg_mul`, `ODE.pos_of_hasDerivWithinAt_ge_neg_mul`:
  right-derivative lower exponential comparison on `[a, b]` and `[t₀, ∞)`, and positivity
  preservation (`\eqref{h_n}`).
* `ODE.variation_of_constants_le_of_hasDerivWithinAt`,
  `ODE.variation_of_constants_eq_of_hasDerivWithinAt`: right-derivative variation-of-constants
  lower bound and equality on `[t₀, ∞)` (`\eqref{h_j}`).
* `ODE.variation_of_constants_pos_step`, `ODE.variation_of_constants_pos_step_of_exp`:
  backward-induction positivity and exponential lower-bound propagation steps (`\eqref{h_n_1}`).
* `ODE.isGlobalODESolutionIci_shift_iff`, `ODE.isGlobalODESolutionIci_shift`,
  `ODE.isGlobalODESolutionIci_unshift`: equivalence and translation helpers between solutions on
  `[t₀, ∞)` and `ODE.IsGlobalODESolutionIci` on `[0, ∞)`.
* `ODE.variation_of_constants_active_witness`, `ODE.not_mul_exp_le_without_deriv_ge`:
  nontrivial active saturation witness `(1 + t) * Real.exp (-t)` and sharpness counterexample.

## Source correspondence

* `root.tex` (`arXiv:2412.03678`), proof of Theorem 1
  (`\label{thrm_1}`, lines 316–343):
  * `\eqref{h_n}`: `ODE.mul_exp_le_of_hasDerivWithinAt_ge_neg_mul`,
    `ODE.pos_of_hasDerivWithinAt_ge_neg_mul`.
  * `\eqref{h_j}`: `ODE.variation_of_constants_le_of_hasDerivWithinAt`,
    `ODE.variation_of_constants_eq_of_hasDerivWithinAt`.
  * `\eqref{h_n_1}` and backward strong induction step:
    `ODE.variation_of_constants_pos_step`, `ODE.variation_of_constants_pos_step_of_exp`.
-/

@[expose] public section

open Filter MeasureTheory Set ODE
open scoped intervalIntegral Topology

namespace Papers.arxiv_2412_03678

/-! ## 1. Right-Derivative Lower Exponential Comparison -/

section LowerExponential

/-- Right-derivative lower exponential comparison on `[a, b]`: if `φ` is continuous on `[a, b]`
and satisfies `-c * φ s ≤ φ' s` in the right-derivative sense on `[a, b)`, then
`φ a * Real.exp (-c * (t - a)) ≤ φ t` for every `t ∈ [a, b]`. -/
theorem mul_exp_le_of_hasDerivWithinAt_ge_neg_mul_Icc {φ φ' : ℝ → ℝ} {a b c : ℝ}
    (hφ : ContinuousOn φ (Icc a b))
    (hφd : ∀ s ∈ Ico a b, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hge : ∀ s ∈ Ico a b, -c * φ s ≤ φ' s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ a * Real.exp (-c * (t - a)) ≤ φ t := by
  have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -φ s)
    (V' := fun s ↦ -φ' s) (a := a) (b := b) (lam := c) hφ.neg
    (fun s hs ↦ (hφd s hs).neg) (fun s hs ↦ by linarith [hge s hs]) ht
  rw [← neg_mul, neg_mul (φ a), neg_le_neg_iff] at h
  exact h

/-- Right-derivative lower exponential comparison on `[t₀, ∞)`. -/
theorem mul_exp_le_of_hasDerivWithinAt_ge_neg_mul {φ φ' : ℝ → ℝ} {t₀ c : ℝ}
    (hφ : ContinuousOn φ (Ici t₀))
    (hφd : ∀ s ∈ Ici t₀, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hge : ∀ s ∈ Ici t₀, -c * φ s ≤ φ' s) {t : ℝ} (ht : t₀ ≤ t) :
    φ t₀ * Real.exp (-c * (t - t₀)) ≤ φ t :=
  mul_exp_le_of_hasDerivWithinAt_ge_neg_mul_Icc
    (hφ.mono Icc_subset_Ici_self) (fun s hs ↦ hφd s hs.1) (fun s hs ↦ hge s hs.1) ⟨ht, le_rfl⟩

/-- Positivity propagation on `[t₀, ∞)`: if `0 < φ t₀` and `-c * φ s ≤ φ' s` holds in the
right-derivative sense on `[t₀, ∞)`, then `0 < φ t` for all `t ≥ t₀`. -/
theorem pos_of_hasDerivWithinAt_ge_neg_mul {φ φ' : ℝ → ℝ} {t₀ c : ℝ}
    (hφ₀ : 0 < φ t₀) (hφ : ContinuousOn φ (Ici t₀))
    (hφd : ∀ s ∈ Ici t₀, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hge : ∀ s ∈ Ici t₀, -c * φ s ≤ φ' s) {t : ℝ} (ht : t₀ ≤ t) :
    0 < φ t :=
  (mul_pos hφ₀ (Real.exp_pos (-c * (t - t₀)))).trans_le
    (mul_exp_le_of_hasDerivWithinAt_ge_neg_mul hφ hφd hge ht)

end LowerExponential

/-! ## 2. Variation-of-Constants Lower Bounds and Backward Positivity Steps -/

section VariationOfConstants

private lemma hasDerivWithinAt_intervalIntegral_Ici {f : ℝ → ℝ} {a b s : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hs : s ∈ Ico a b) :
    HasDerivWithinAt (fun τ ↦ ∫ u in a..τ, f u) (f s) (Ici s) s := by
  have hmem : Icc a b ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
  have hint : IntervalIntegrable f volume a s :=
    (hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
      (nhdsWithin_le_of_mem hmem))
    ((hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)

/-- **Variation-of-constants lower comparison on `[t₀, ∞)`**: if `φ` and `ψ` are continuous on
`[t₀, ∞)` and `φ` satisfies the right-derivative differential inequality `-c * φ s + ψ s ≤ φ' s`
on `[t₀, ∞)`, then for every `t ≥ t₀`,
`φ t₀ * Real.exp (-c * (t - t₀)) + ∫ τ in t₀..t, ψ τ * Real.exp (-c * (t - τ)) ≤ φ t`. -/
theorem variation_of_constants_le_of_hasDerivWithinAt {φ φ' ψ : ℝ → ℝ} {t₀ c : ℝ}
    (hφ : ContinuousOn φ (Ici t₀)) (hψ : ContinuousOn ψ (Ici t₀))
    (hφd : ∀ s ∈ Ici t₀, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hge : ∀ s ∈ Ici t₀, -c * φ s + ψ s ≤ φ' s) {t : ℝ} (ht : t₀ ≤ t) :
    φ t₀ * Real.exp (-c * (t - t₀)) +
      ∫ τ in t₀..t, ψ τ * Real.exp (-c * (t - τ)) ≤ φ t := by
  let g : ℝ → ℝ := fun τ ↦ ψ τ * Real.exp (c * (τ - t₀))
  have hg_cont : ContinuousOn g (Ici t₀) :=
    hψ.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  let T : ℝ := t + 1
  have ht₀T : t₀ ≤ T := by linarith
  have hg_Icc : ContinuousOn g (Icc t₀ T) := hg_cont.mono Icc_subset_Ici_self
  let G : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, g τ
  have hG_cont : ContinuousOn G (Icc t₀ T) := by
    have hI : IntegrableOn g (uIcc t₀ T) := by
      rw [uIcc_of_le ht₀T]; exact hg_Icc.integrableOn_Icc
    simpa only [G, uIcc_of_le ht₀T] using intervalIntegral.continuousOn_primitive_interval hI
  let W : ℝ → ℝ := fun s ↦ -(φ s * Real.exp (c * (s - t₀)) - G s)
  have hW_cont : ContinuousOn W (Icc t₀ T) :=
    (((hφ.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).sub hG_cont).neg
  have hW_deriv : ∀ s ∈ Ico t₀ T,
      HasDerivWithinAt W (-(φ' s + c * φ s - ψ s) * Real.exp (c * (s - t₀))) (Ici s) s :=
    fun s hs ↦ by
      have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (c * (τ - t₀)))
          (c * Real.exp (c * (s - t₀))) (Ici s) s := by
        have h1 : HasDerivAt (fun τ ↦ c * (τ - t₀)) c s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul c
        exact h1.exp.hasDerivWithinAt.congr_deriv (by ring)
      have hprod := (hφd s hs.1).mul hexp_d
      have hG_d := hasDerivWithinAt_intervalIntegral_Ici hg_Icc hs
      exact (hprod.sub hG_d).neg.congr_deriv (by dsimp only [g]; ring)
  have hW_le : ∀ s ∈ Ico t₀ T,
      -(φ' s + c * φ s - ψ s) * Real.exp (c * (s - t₀)) ≤ -0 * W s := fun s hs ↦ by
    rw [neg_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith [hge s hs.1]))
      (Real.exp_pos _).le
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hW_cont hW_deriv hW_le ⟨ht, by linarith⟩
  have hG0 : G t₀ = 0 := intervalIntegral.integral_same
  have hW0 : W t₀ = -φ t₀ := by simp [W, hG0]
  have hWt : φ t₀ + G t ≤ φ t * Real.exp (c * (t - t₀)) := by
    have h1 : W t ≤ -φ t₀ := by simpa [hW0] using hbound
    dsimp only [W] at h1
    linarith
  have hexp_pos : 0 < Real.exp (-c * (t - t₀)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hWt hexp_pos.le
  have hrhs : φ t * Real.exp (c * (t - t₀)) * Real.exp (-c * (t - t₀)) = φ t := by
    rw [mul_assoc, ← Real.exp_add]
    have hzero : c * (t - t₀) + -c * (t - t₀) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  have hint_eq : G t * Real.exp (-c * (t - t₀)) =
      ∫ τ in t₀..t, ψ τ * Real.exp (-c * (t - τ)) := by
    dsimp only [G]
    rw [← intervalIntegral.integral_mul_const]
    congr 1; ext τ
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  linarith [hmul, hrhs, hint_eq]

/-- **Variation-of-constants equality on `[t₀, ∞)`**: if `φ` and `ψ` are continuous on `[t₀, ∞)`
and `φ` has right derivative `φ' s = -c * φ s + ψ s` on `[t₀, ∞)`, then for every `t ≥ t₀`,
`φ t = φ t₀ * Real.exp (-c * (t - t₀)) + ∫ τ in t₀..t, ψ τ * Real.exp (-c * (t - τ))`. -/
theorem variation_of_constants_eq_of_hasDerivWithinAt {φ φ' ψ : ℝ → ℝ} {t₀ c : ℝ}
    (hφ : ContinuousOn φ (Ici t₀)) (hψ : ContinuousOn ψ (Ici t₀))
    (hφd : ∀ s ∈ Ici t₀, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (heq : ∀ s ∈ Ici t₀, φ' s = -c * φ s + ψ s) {t : ℝ} (ht : t₀ ≤ t) :
    φ t = φ t₀ * Real.exp (-c * (t - t₀)) +
      ∫ τ in t₀..t, ψ τ * Real.exp (-c * (t - τ)) := by
  have hlow := variation_of_constants_le_of_hasDerivWithinAt (c := c) hφ hψ hφd
    (fun s hs ↦ (heq s hs).ge) ht
  have hup := variation_of_constants_le_of_hasDerivWithinAt (φ := fun s ↦ -φ s)
    (φ' := fun s ↦ -φ' s) (ψ := fun s ↦ -ψ s) (c := c) hφ.neg hψ.neg
    (fun s hs ↦ (hφd s hs).neg) (fun s hs ↦ by linarith [heq s hs]) ht
  have hint_neg : ∫ τ in t₀..t, -ψ τ * Real.exp (-c * (t - τ)) =
      -(∫ τ in t₀..t, ψ τ * Real.exp (-c * (t - τ))) := by
    simpa only [neg_mul] using
      (intervalIntegral.integral_neg (f := fun τ ↦ ψ τ * Real.exp (-c * (t - τ))) (a := t₀)
        (b := t))
  rw [hint_neg] at hup
  linarith

/-- **Positivity-propagation backstepping step**: if `0 < φ t₀`, `φ` is continuous on `[t₀, ∞)`
with right derivative `φ' s ≥ -c₁ * φ s + ψ s`, and `0 ≤ ψ τ` on `[t₀, ∞)`, then
`φ t₀ * Real.exp (-c₁ * (t - t₀)) ≤ φ t` and `0 < φ t` for all `t ≥ t₀`. -/
theorem variation_of_constants_pos_step {φ φ' ψ : ℝ → ℝ} {t₀ c₁ : ℝ}
    (hφ₀ : 0 < φ t₀) (hφ : ContinuousOn φ (Ici t₀))
    (hφd : ∀ s ∈ Ici t₀, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hge : ∀ s ∈ Ici t₀, -c₁ * φ s + ψ s ≤ φ' s)
    (hψ : ∀ τ ∈ Ici t₀, 0 ≤ ψ τ) {t : ℝ} (ht : t₀ ≤ t) :
    φ t₀ * Real.exp (-c₁ * (t - t₀)) ≤ φ t ∧ 0 < φ t := by
  have hle := mul_exp_le_of_hasDerivWithinAt_ge_neg_mul (c := c₁) hφ hφd
    (fun s hs ↦ by linarith [hge s hs, hψ s hs]) ht
  exact ⟨hle, (mul_pos hφ₀ (Real.exp_pos (-c₁ * (t - t₀)))).trans_le hle⟩

/-- **Exponentially forced backstepping step**: if `0 < φ t₀`, `0 < ψ₀`, `-c₁ * φ s + ψ s ≤ φ' s`
on `[t₀, ∞)`, and `ψ₀ * Real.exp (-c₂ * (τ - t₀)) ≤ ψ τ` on `[t₀, ∞)`, then for all `t ≥ t₀`, `φ t`
satisfies the explicit variation-of-constants lower bound with `ψ₀ * exp (-c₂ * (τ - t₀))`, hence
`φ t₀ * Real.exp (-c₁ * (t - t₀)) ≤ φ t` and `0 < φ t`. -/
theorem variation_of_constants_pos_step_of_exp {φ φ' ψ : ℝ → ℝ} {t₀ c₁ c₂ ψ₀ : ℝ}
    (hφ₀ : 0 < φ t₀) (hψ₀ : 0 < ψ₀) (hφ : ContinuousOn φ (Ici t₀))
    (hφd : ∀ s ∈ Ici t₀, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hge : ∀ s ∈ Ici t₀, -c₁ * φ s + ψ s ≤ φ' s)
    (hψ : ∀ τ ∈ Ici t₀, ψ₀ * Real.exp (-c₂ * (τ - t₀)) ≤ ψ τ) {t : ℝ} (ht : t₀ ≤ t) :
    (φ t₀ * Real.exp (-c₁ * (t - t₀)) +
      ψ₀ * ∫ τ in t₀..t, Real.exp (-c₂ * (τ - t₀)) * Real.exp (-c₁ * (t - τ)) ≤ φ t) ∧
    φ t₀ * Real.exp (-c₁ * (t - t₀)) ≤ φ t ∧ 0 < φ t := by
  let ψlow : ℝ → ℝ := fun τ ↦ ψ₀ * Real.exp (-c₂ * (τ - t₀))
  have hψlow_cont : ContinuousOn ψlow (Ici t₀) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hvoc := variation_of_constants_le_of_hasDerivWithinAt (c := c₁) hφ hψlow_cont hφd
    (fun s hs ↦ by dsimp only [ψlow]; linarith [hge s hs, hψ s hs]) ht
  have hvoc' : φ t₀ * Real.exp (-c₁ * (t - t₀)) +
      ψ₀ * ∫ τ in t₀..t, Real.exp (-c₂ * (τ - t₀)) * Real.exp (-c₁ * (t - τ)) ≤ φ t := by
    simpa only [ψlow, mul_assoc, intervalIntegral.integral_const_mul] using hvoc
  have hint_nn : 0 ≤ ∫ τ in t₀..t, Real.exp (-c₂ * (τ - t₀)) * Real.exp (-c₁ * (t - τ)) :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hle : φ t₀ * Real.exp (-c₁ * (t - t₀)) ≤ φ t := by
    linarith [mul_nonneg hψ₀.le hint_nn]
  exact ⟨hvoc', hle, (mul_pos hφ₀ (Real.exp_pos (-c₁ * (t - t₀)))).trans_le hle⟩

end VariationOfConstants

/-! ## 3. Time-Shifted Global ODE Solutions on `[t₀, ∞)` -/

section TimeShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence between `ODE.IsGlobalODESolutionIci` for the time-shifted vector field
`fun s z ↦ F (t₀ + s) z` along `fun s ↦ x (t₀ + s)` and the ODE condition on `[t₀, ∞)`. -/
theorem isGlobalODESolutionIci_shift_iff {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESolutionIci (fun s z ↦ F (t₀ + s) z) x₀ (fun s ↦ x (t₀ + s)) ↔
      x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t := by
  constructor
  · intro h
    refine ⟨by simpa using h.apply_zero, fun t ht ↦ ?_⟩
    have ht0 : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
    have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) :=
      fun _ hr ↦ sub_nonneg.mpr hr
    have hsub : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Ici t₀) t :=
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
    have hd := (h.hasDerivWithinAt ht0).scomp t hsub hmaps
    simpa only [Function.comp_def, add_sub_cancel, one_smul] using hd
  · rintro ⟨hx₀, hderiv⟩
    have hshift_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ x (t₀ + u)) (F (t₀ + s) (x (t₀ + s))) (Ici 0) s :=
      fun s hs ↦ by
        have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Ici 0) (Ici t₀) :=
          fun _ hu ↦ le_add_of_nonneg_right hu
        have hadd : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Ici 0) s :=
          ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
        simpa only [Function.comp_def, one_smul] using
          (hderiv (t₀ + s) (hmaps hs)).scomp s hadd hmaps
    exact ⟨fun s hs ↦ (hshift_deriv s hs).continuousWithinAt, by simpa using hx₀, hshift_deriv⟩

/-- Shifting a global ODE solution on `[t₀, ∞)` to `[0, ∞)` as an `ODE.IsGlobalODESolutionIci`
for the shifted vector field `fun s z ↦ F (t₀ + s) z`. -/
theorem isGlobalODESolutionIci_shift {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx₀ : x t₀ = x₀) (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t) :
    IsGlobalODESolutionIci (fun s z ↦ F (t₀ + s) z) x₀ (fun s ↦ x (t₀ + s)) :=
  isGlobalODESolutionIci_shift_iff.mpr ⟨hx₀, hderiv⟩

/-- Translating a shifted solution `y` satisfying
`ODE.IsGlobalODESolutionIci (fun s z ↦ F (t₀ + s) z) x₀ y` back to `t ↦ y (t - t₀)` on `[t₀, ∞)`. -/
theorem isGlobalODESolutionIci_unshift {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {y : ℝ → E}
    (hy : IsGlobalODESolutionIci (fun s z ↦ F (t₀ + s) z) x₀ y) :
    (fun t ↦ y (t - t₀)) t₀ = x₀ ∧ ContinuousOn (fun t ↦ y (t - t₀)) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt (fun t ↦ y (t - t₀)) (F t (y (t - t₀))) (Ici t₀) t := by
  have h := (isGlobalODESolutionIci_shift_iff (F := F) (t₀ := t₀) (x₀ := x₀)
    (x := fun t ↦ y (t - t₀))).mp (by simpa only [add_sub_cancel_left] using hy)
  exact ⟨h.1, fun t ht ↦ (h.2 t ht).continuousWithinAt, h.2⟩

end TimeShift

/-! ## 4. Nontrivial Active and Sharpness Witnesses -/

section Witnesses

/-- **Active saturation witness**: `φ t = (1 + t) * Real.exp (-t)` with forcing
`ψ t = Real.exp (-t)` satisfies `φ' s = -φ s + ψ s` on `[0, ∞)` (`φ 0 = 1 > 0`), saturates
`ODE.variation_of_constants_le_of_hasDerivWithinAt` with equality, and satisfies
`Real.exp (-t) ≤ φ t` and `0 < φ t` for all `t ≥ 0`. -/
theorem variation_of_constants_active_witness :
    let φ : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t)
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ContinuousOn φ (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ 0 < φ 0 ∧
      (∀ s ∈ Ici 0, HasDerivWithinAt φ (-1 * φ s + ψ s) (Ici s) s) ∧
      (∀ t ≥ 0, φ 0 * Real.exp (-1 * (t - 0)) +
        ∫ τ in (0 : ℝ)..t, ψ τ * Real.exp (-1 * (t - τ)) = φ t) ∧
      (∀ t ≥ 0, φ 0 * Real.exp (-1 * (t - 0)) ≤ φ t ∧ 0 < φ t) := by
  intro φ ψ
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (continuousOn_const.add continuousOn_id).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hψ_cont : ContinuousOn ψ (Ici 0) := (Real.continuous_exp.comp continuous_neg).continuousOn
  have hφ₀ : 0 < φ 0 := by simp [φ]
  have hφd : ∀ s ∈ Ici 0, HasDerivWithinAt φ (-1 * φ s + ψ s) (Ici s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    exact (h1.mul h2).hasDerivWithinAt.congr_deriv (by dsimp only [φ, ψ]; ring)
  refine ⟨hφ_cont, hψ_cont, hφ₀, hφd, fun t ht ↦ ?_, fun t ht ↦
    variation_of_constants_pos_step hφ₀ hφ_cont hφd (fun _ _ ↦ le_rfl)
      (fun τ _ ↦ (Real.exp_pos _).le) ht⟩
  have hvoc := variation_of_constants_eq_of_hasDerivWithinAt hφ_cont hψ_cont hφd
    (fun _ _ ↦ rfl) ht
  exact hvoc.symm

/-- **Sharpness counterexample**: `φ t = 1 - t` satisfies `0 < φ 0`, `ContinuousOn φ (Ici 0)`, and
`HasDerivWithinAt φ (-1) (Ici s) s` everywhere on `[0, ∞)`, and with `ψ t = -t` satisfies
`-1 * φ s + ψ s ≤ -1` on `[0, ∞)`, yet violates `-1 * φ s ≤ -1`, `0 ≤ ψ τ`, the lower exponential
bound `φ 0 * Real.exp (-1 * (t - 0)) ≤ φ t`, and positivity `0 < φ t` at `t = 2`. -/
theorem not_mul_exp_le_without_deriv_ge :
    let φ : ℝ → ℝ := fun t ↦ 1 - t
    let ψ : ℝ → ℝ := fun t ↦ -t
    0 < φ 0 ∧ ContinuousOn φ (Ici 0) ∧ (∀ s ∈ Ici 0, HasDerivWithinAt φ (-1) (Ici s) s) ∧
      (∀ s ∈ Ici 0, -1 * φ s + ψ s ≤ -1) ∧
      ¬ (∀ s ∈ Ici 0, -1 * φ s ≤ -1) ∧ ¬ (∀ τ ∈ Ici 0, 0 ≤ ψ τ) ∧
      ∃ t ≥ (0 : ℝ), φ t < φ 0 * Real.exp (-1 * (t - 0)) ∧ φ t < 0 := by
  intro φ ψ
  refine ⟨by norm_num [φ], continuousOn_const.sub continuousOn_id, fun s _ ↦ ?_,
    fun s _ ↦ by dsimp only [φ, ψ]; linarith, fun h ↦ ?_, fun h ↦ ?_,
    2, by norm_num, ?_, by norm_num [φ]⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ 1 + -t) (-1) s :=
      ((hasDerivAt_id s).neg.const_add (1 : ℝ)).congr_deriv (by ring)
    exact h1.hasDerivWithinAt.congr
      (fun t _ ↦ sub_eq_add_neg 1 t) (sub_eq_add_neg 1 s)
  · have h1 := h 1 (by norm_num); norm_num [φ] at h1
  · have h1 := h 1 (by norm_num); norm_num [ψ] at h1
  · dsimp only [φ]
    linarith [Real.exp_pos (-1 * ((2 : ℝ) - 0))]

end Witnesses

end Papers.arxiv_2412_03678
