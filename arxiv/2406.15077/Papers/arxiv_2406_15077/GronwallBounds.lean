module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating-Factor Grönwall Bounds and Smooth Positive-Part Regularizers

Analytical infrastructure under standard Lean axioms for quantitative pointwise and Maxwellian
upper bounds of the spatially homogeneous inelastic Boltzmann equation (`arXiv:2406.15077v2`):

1. **Integrating-factor Grönwall inequalities and supremum bounds**: exact Duhamel-type
   integrating-factor bounds on `[0, t]` from right-hand derivatives on `(0, t)`, constant-ratio
   and supremum upper bounds under nonnegativity hypotheses, the sharp sign-free generalization,
   and smooth counterexamples demonstrating the necessity of each sign hypothesis.
2. **Smooth $C^1$ positive-part regularizer**: the quadratic-linear $C^1$ approximation
   `posPartSmooth` to `z ↦ max z 0` and its derivative `posPartSmoothDeriv`, together with
   two-sided uniform error bounds, convergence as `δ → 0⁺`, and the collision sign-difference
   estimate `mul_sub_posPartSmoothDeriv_le`.

## Main declarations

- **Integrating-factor and supremum Grönwall bounds**:
  `gronwall_exp_integral_le_of_hasDerivWithinAt`, `gronwall_exp_integral_le_of_deriv`,
  `gronwall_le_const_add_init`, `lemma_2_1_general`, `gronwall_sup_div_add_init`,
  `lemma_2_1_repaired`.
- **Smooth counterexamples to unconstrained supremum Grönwall bounds**:
  `gronwall_sup_counterexample_neg_rhs`, `gronwall_sup_counterexample_neg_init`.
- **Smooth $C^1$ positive-part regularizer**:
  `posPartSmooth`, `posPartSmoothDeriv`, `posPartSmooth_def`, `posPartSmoothDeriv_def`,
  `posPartSmooth_zero`, `posPartSmoothDeriv_zero`, `posPartSmooth_of_nonpos`,
  `posPartSmoothDeriv_of_nonpos`, `posPartSmooth_of_mem_Ioo`, `posPartSmooth_of_ge`,
  `posPartSmoothDeriv_of_mem_Ioo`, `posPartSmoothDeriv_of_ge`, `hasDerivAt_posPartSmooth`,
  `continuous_posPartSmooth`, `continuous_posPartSmoothDeriv`, `posPartSmooth_nonneg`,
  `posPartSmooth_le_max`, `sub_half_le_posPartSmooth`, `posPartSmoothDeriv_nonneg`,
  `posPartSmoothDeriv_le_one`, `tendsto_posPartSmooth_nhdsGT_zero`,
  `mul_sub_posPartSmoothDeriv_le`.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`):
  - Section 2, Lemma 2.1 (`\label{sup_f}`, lines 598–617):
    `gronwall_exp_integral_le_of_hasDerivWithinAt`, `gronwall_exp_integral_le_of_deriv`,
    `gronwall_le_const_add_init`, `gronwall_sup_div_add_init`, `lemma_2_1_repaired`,
    `lemma_2_1_general`.
  - Section 3, Lemma 3.1 (`\label{comparison}`, lines 1027–1050):
    `posPartSmooth`, `posPartSmoothDeriv`, `hasDerivAt_posPartSmooth`,
    `tendsto_posPartSmooth_nhdsGT_zero`, `mul_sub_posPartSmoothDeriv_le`.

## Formalization notes

- In `arXiv:2406.15077v2`, Section 2, Lemma 2.1 (`\label{sup_f}`), passing from the integrating
  factor bound `f(t) ≤ e^{-∫_0^t h₁} f(0) + (1 - e^{-∫_0^t h₁}) sup_{[0, t]} (h₂ / h₁)` to
  `f(t) ≤ sup_{[0, t]} (h₂ / h₁) + f(0)` uses `e^{-∫_0^t h₁} f(0) ≤ f(0)` and
  `(1 - e^{-∫_0^t h₁}) sup_{[0, t]} (h₂ / h₁) ≤ sup_{[0, t]} (h₂ / h₁)`, which hold when
  `0 ≤ f(0)` and `0 ≤ sup_{[0, t]} (h₂ / h₁)` (in particular when `0 ≤ h₂`, as in all applications
  to nonnegative Boltzmann densities and collision gain bounds in the paper). Without those sign
  conditions, smooth counterexamples exist (`gronwall_sup_counterexample_neg_rhs` and
  `gronwall_sup_counterexample_neg_init`). Both the nonnegative-data statements
  (`gronwall_sup_div_add_init`, `lemma_2_1_repaired`) and the sign-free bound (`lemma_2_1_general`)
  are established here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open MeasureTheory Set Filter Topology

/-! ### 1. Integrating-Factor Grönwall Bounds and Supremum Inequalities -/

/-- Continuous clamping of `ℝ` onto `[0, t]` for `0 ≤ t`. -/
private def clampIcc (t x : ℝ) : ℝ := max 0 (min t x)

private lemma continuous_clampIcc (t : ℝ) : Continuous (clampIcc t) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem_Icc {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : clampIcc t x ∈ Set.Icc 0 t :=
  ⟨le_max_left 0 _, max_le ht (min_le_left t x)⟩

private lemma clampIcc_eq_self {t x : ℝ} (hx : x ∈ Set.Icc 0 t) : clampIcc t x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

/-- Exact integrating-factor (Duhamel) Grönwall upper bound on `[0, t]`: if `f`, `h₁`, `h₂` are
continuous on `[0, t]`, `f` has right-hand derivative `f' s` on `(0, t)`, and
`f' s + h₁ s * f s ≤ h₂ s` for every `s ∈ (0, t)`, then
`f t ≤ exp(-∫_0^t h₁) f(0) + ∫_0^t exp(-∫_τ^t h₁) h₂(τ) dτ`. -/
theorem gronwall_exp_integral_le_of_hasDerivWithinAt {f f' h₁ h₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t))
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 t))
    (hf' : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, f' s + h₁ s * f s ≤ h₂ s) :
    f t ≤ Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) * f 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-∫ s in τ..t, h₁ s) * h₂ τ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let h₁e : ℝ → ℝ := fun x ↦ h₁ (clampIcc t x)
  let h₂e : ℝ → ℝ := fun x ↦ h₂ (clampIcc t x)
  have hh₁e_cont : Continuous h₁e :=
    hh₁.comp_continuous (continuous_clampIcc t) (clampIcc_mem_Icc ht)
  have hh₂e_cont : Continuous h₂e :=
    hh₂.comp_continuous (continuous_clampIcc t) (clampIcc_mem_Icc ht)
  have hh₁e_eq : ∀ x ∈ Set.Icc 0 t, h₁e x = h₁ x := fun x hx ↦ by
    simp only [h₁e, clampIcc_eq_self hx]
  have hh₂e_eq : ∀ x ∈ Set.Icc 0 t, h₂e x = h₂ x := fun x hx ↦ by
    simp only [h₂e, clampIcc_eq_self hx]
  let H : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, h₁e u
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (h₁e s) s := fun s ↦
    (hh₁e_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hH_cont : Continuous H :=
    Differentiable.continuous fun s ↦ (hH_deriv s).differentiableAt
  have hP_int_cont : Continuous (fun τ ↦ Real.exp (H τ) * h₂e τ) :=
    (Real.continuous_exp.comp hH_cont).mul hh₂e_cont
  let P : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (H τ) * h₂e τ
  have hP_deriv : ∀ s : ℝ, HasDerivAt P (Real.exp (H s) * h₂e s) s := fun s ↦
    (hP_int_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hP_cont : Continuous P :=
    Differentiable.continuous fun s ↦ (hP_deriv s).differentiableAt
  let G : ℝ → ℝ := fun s ↦ Real.exp (H s) * f s - P s
  let G' : ℝ → ℝ := fun s ↦
    (Real.exp (H s) * h₁ s) * f s + Real.exp (H s) * f' s - Real.exp (H s) * h₂ s
  have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp hH_cont).continuousOn.mul hf).sub hP_cont.continuousOn
  have hG_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt G (G' s) (Set.Ici s) s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
    have h1 : HasDerivWithinAt (fun u ↦ Real.exp (H u))
        (Real.exp (H s) * h₁ s) (Set.Ici s) s := by
      rw [← hh₁e_eq s hs_Icc]; exact ((hH_deriv s).exp).hasDerivWithinAt
    have h2 : HasDerivWithinAt P (Real.exp (H s) * h₂ s) (Set.Ici s) s := by
      rw [← hh₂e_eq s hs_Icc]; exact (hP_deriv s).hasDerivWithinAt
    exact (h1.mul (hf' s hs)).sub h2
  have hG'_nonpos : ∀ s ∈ Set.Ioo 0 t, G' s ≤ 0 := fun s hs ↦ by
    have hlin : G' s = Real.exp (H s) * (f' s + h₁ s * f s - h₂ s) := by dsimp [G']; ring
    rw [hlin]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hineq s hs))
  have hGt_le_eps : ∀ ε ∈ Set.Ioo 0 t, G t ≤ G ε := fun ε hε ↦
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ G ε) (B' := fun _ ↦ 0)
      (hG_cont.mono (Set.Icc_subset_Icc_left hε.1.le))
      (fun s hs ↦ hG_deriv s ⟨hε.1.trans_le hs.1, hs.2⟩) le_rfl continuousOn_const
      (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (G ε))
      (fun s hs ↦ hG'_nonpos s ⟨hε.1.trans_le hs.1, hs.2⟩) ⟨hε.2.le, le_rfl⟩
  have hne : (𝓝[Set.Ioo 0 t] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht_pos.ne]; exact ⟨le_rfl, ht⟩)
  have hGt_le : G t ≤ G 0 :=
    ge_of_tendsto ((hG_cont 0 ⟨le_rfl, ht⟩).mono Set.Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall hGt_le_eps)
  have hft_mul : Real.exp (H t) * f t ≤ f 0 + P t := by
    have hG0 : G 0 = f 0 := by simp [G, H, P]
    dsimp only [G] at hGt_le; linarith
  have hexp_mul : Real.exp (-H t) * (Real.exp (H t) * f t) ≤ Real.exp (-H t) * (f 0 + P t) :=
    mul_le_mul_of_nonneg_left hft_mul (Real.exp_pos _).le
  have h_cancel : Real.exp (-H t) * (Real.exp (H t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h_cancel, mul_add] at hexp_mul
  have hHt_eq : H t = ∫ s in (0 : ℝ)..t, h₁ s :=
    intervalIntegral.integral_congr fun s hs ↦ hh₁e_eq s (by rwa [Set.uIcc_of_le ht] at hs)
  have hP_eq : Real.exp (-H t) * P t =
      ∫ τ in (0 : ℝ)..t, Real.exp (-∫ s in τ..t, h₁ s) * h₂ τ := by
    simp only [P, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    have hadj : H τ + ∫ s in τ..t, h₁e s = H t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hh₁e_cont.intervalIntegrable 0 τ) (hh₁e_cont.intervalIntegrable τ t)
    have hsub : -H t + H τ = -∫ s in τ..t, h₁ s := by
      have h_int_eq : (∫ s in τ..t, h₁e s) = ∫ s in τ..t, h₁ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hτ.2] at hs; exact hh₁e_eq s ⟨hτ.1.trans hs.1, hs.2⟩
      linarith
    rw [← mul_assoc, ← Real.exp_add, hsub, hh₂e_eq τ hτ]
  linarith [hexp_mul, hP_eq, congrArg (fun z ↦ Real.exp (-z) * f 0) hHt_eq]

/-- Integrating-factor Grönwall upper bound on `[0, t]` phrased in terms of `DifferentiableOn` and
`deriv` on the open interval `(0, t)`. -/
theorem gronwall_exp_integral_le_of_deriv {f h₁ h₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 t))
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 t))
    (hineq : ∀ s ∈ Set.Ioo 0 t, deriv f s + h₁ s * f s ≤ h₂ s) :
    f t ≤ Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) * f 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-∫ s in τ..t, h₁ s) * h₂ τ :=
  gronwall_exp_integral_le_of_hasDerivWithinAt ht hf hh₁ hh₂
    (fun s hs ↦
      ((hf_diff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt.hasDerivWithinAt)
    hineq

/-- Helper bound when `f' s + h₁ s * f s ≤ M * h₁ s` on `(0, t)`. -/
private lemma gronwall_convex_comb_le {f f' h₁ : ℝ → ℝ} {t M : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t))
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t))
    (hf' : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, f' s + h₁ s * f s ≤ M * h₁ s) :
    f t ≤ (1 - Real.exp (-∫ s in (0 : ℝ)..t, h₁ s)) * M +
      Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) * f 0 := by
  have h := gronwall_exp_integral_le_of_hasDerivWithinAt (f := fun s ↦ f s - M) ht
    (hf.sub continuousOn_const) hh₁ (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _)
    (fun s hs ↦ (hf' s hs).sub_const M) (fun s hs ↦ by linarith [hineq s hs])
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at h
  linarith

/-- Constant-ratio Grönwall upper bound without evaluating a supremum: if `0 ≤ M`, `0 ≤ f 0`,
`0 ≤ h₁` on `(0, t)`, `f' s + h₁ s * f s ≤ h₂ s`, and `h₂ s ≤ M * h₁ s` on `(0, t)`, then
`f t ≤ M + f 0`. -/
theorem gronwall_le_const_add_init {f f' h₁ h₂ : ℝ → ℝ} {t M : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hf0 : 0 ≤ f 0)
    (hf : ContinuousOn f (Set.Icc 0 t)) (hh₁ : ContinuousOn h₁ (Set.Icc 0 t))
    (hh₁_nonneg : ∀ s ∈ Set.Ioo 0 t, 0 ≤ h₁ s)
    (hf' : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, f' s + h₁ s * f s ≤ h₂ s)
    (hbound : ∀ s ∈ Set.Ioo 0 t, h₂ s ≤ M * h₁ s) :
    f t ≤ M + f 0 := by
  have hcomb := gronwall_convex_comb_le ht hf hh₁ hf'
    (fun s hs ↦ (hineq s hs).trans (hbound s hs))
  have h_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, h₁ s := by
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo hh₁_nonneg
  have hexp_le_one : Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) := Real.exp_pos _
  nlinarith

/-- Sharp sign-free supremum Grönwall inequality on `[0, t]`: for any continuous `f`, `h₁`, `h₂`
on `[0, t]` with `0 < h₁` on `[0, t]` and `f' s + h₁ s * f s ≤ h₂ s` on `(0, t)`, one has
`f t ≤ max 0 (sup_{s ∈ [0, t]} (h₂ s / h₁ s)) + max 0 (f 0)` without sign assumptions on `h₂` or
`f 0`. -/
theorem lemma_2_1_general {f f' h₁ h₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t))
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 t))
    (hh₁_pos : ∀ s ∈ Set.Icc 0 t, 0 < h₁ s)
    (hf' : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, f' s + h₁ s * f s ≤ h₂ s) :
    f t ≤ max 0 (sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t)) + max 0 (f 0) := by
  let S := sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t)
  let M := max 0 S
  have hbdd : BddAbove ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (hh₂.div hh₁ fun s hs ↦ (hh₁_pos s hs).ne')).bddAbove
  have hle_M : ∀ s ∈ Set.Ioo 0 t, f' s + h₁ s * f s ≤ M * h₁ s := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
    have hdiv_le : h₂ s / h₁ s ≤ M :=
      (le_csSup hbdd (Set.mem_image_of_mem _ hs_Icc)).trans (le_max_right 0 S)
    exact (hineq s hs).trans ((div_le_iff₀ (hh₁_pos s hs_Icc)).mp hdiv_le)
  have hcomb := gronwall_convex_comb_le ht hf hh₁ hf' hle_M
  have h_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, h₁ s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ (hh₁_pos s hs).le
  have hexp_le_one : Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) := Real.exp_pos _
  nlinarith [le_max_left 0 S, le_max_right 0 (f 0), le_max_left 0 (f 0)]

/-- Supremum Grönwall inequality on `[0, t]` (`0 < t`) under nonnegative forcing and initial value:
if `0 < h₁` and `0 ≤ h₂` on `[0, t]`, `0 ≤ f 0`, and `f' s + h₁ s * f s ≤ h₂ s` on `(0, t)`, then
`f t ≤ sup_{s ∈ [0, t]} (h₂ s / h₁ s) + f 0`. -/
theorem gronwall_sup_div_add_init {f f' h₁ h₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : ContinuousOn f (Set.Icc 0 t))
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 t))
    (hh₁_pos : ∀ s ∈ Set.Icc 0 t, 0 < h₁ s)
    (hh₂_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ h₂ s) (hf0 : 0 ≤ f 0)
    (hf' : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, f' s + h₁ s * f s ≤ h₂ s) :
    f t ≤ sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t) + f 0 := by
  have hgen := lemma_2_1_general ht.le hf hh₁ hh₂ hh₁_pos hf' hineq
  have hbdd : BddAbove ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (hh₂.div hh₁ fun s hs ↦ (hh₁_pos s hs).ne')).bddAbove
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.le⟩
  have hsup_nonneg : 0 ≤ sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t) :=
    (div_nonneg (hh₂_nonneg 0 h0_mem) (hh₁_pos 0 h0_mem).le).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ h0_mem))
  rwa [max_eq_right hsup_nonneg, max_eq_right hf0] at hgen

/-- Global differentiable form of the supremum Grönwall inequality on `(0, ∞)` under `0 < h₁`,
`0 ≤ h₂` on `[0, ∞)`, and `0 ≤ f 0`. -/
theorem lemma_2_1_repaired {f h₁ h₂ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hh₁_pos : ∀ s ≥ 0, 0 < h₁ s) (hh₂_nonneg : ∀ s ≥ 0, 0 ≤ h₂ s)
    (hf0 : 0 ≤ f 0) (hineq : ∀ s > 0, deriv f s + h₁ s * f s ≤ h₂ s)
    {t : ℝ} (ht : 0 < t) :
    f t ≤ sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t) + f 0 :=
  gronwall_sup_div_add_init ht hf.continuous.continuousOn hh₁.continuousOn hh₂.continuousOn
    (fun s hs ↦ hh₁_pos s hs.1) (fun s hs ↦ hh₂_nonneg s hs.1) hf0
    (fun s _ ↦ (hf s).hasDerivAt.hasDerivWithinAt) (fun s hs ↦ hineq s hs.1)

/-! ### 2. Smooth Counterexamples to Unconstrained Supremum Grönwall Bounds -/

/-- Smooth counterexample showing that the supremum Grönwall bound
`f 1 ≤ sup_{s ∈ [0, 1]} (h₂ s / h₁ s) + f 0` fails when `h₂` is negative even with `f 0 = 0` and
`h₁ = 1 > 0`: for `h₁ = 1`, `h₂ = -1`, and `f t = exp(-t) - 1`, one has `f' + h₁ f = -1 = h₂`
everywhere, `f 0 = 0`, and `sup_{[0, 1]} (h₂ / h₁) + f 0 = -1 < exp(-1) - 1 = f 1`. -/
theorem gronwall_sup_counterexample_neg_rhs :
    let h₁ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let h₂ : ℝ → ℝ := fun _ ↦ (-1 : ℝ)
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1
    ContDiff ℝ (⊤ : ℕ∞) h₁ ∧ ContDiff ℝ (⊤ : ℕ∞) h₂ ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ t ≥ 0, 0 < h₁ t) ∧ f 0 = 0 ∧
    (∀ t > 0, deriv f t + h₁ t * f t ≤ h₂ t) ∧
    sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 1) + f 0 < f 1 := by
  intro h₁ h₂ f
  refine ⟨contDiff_const, contDiff_const,
    (Real.contDiff_exp.comp contDiff_id.neg).sub contDiff_const,
    fun _ _ ↦ zero_lt_one, by simp [f], fun t _ ↦ ?_, ?_⟩
  · have hdf : HasDerivAt f (-Real.exp (-t)) t := by
      convert (((hasDerivAt_id t).neg).exp).sub_const (1 : ℝ) using 1
      · ext x; rfl
      · dsimp; ring
    rw [hdf.deriv]; simp only [h₁, h₂, f]; linarith
  · have himg : ((fun s ↦ h₂ s / h₁ s) '' Set.Icc (0 : ℝ) 1) = {(-1 : ℝ)} := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, h₁, h₂]
      exact ⟨fun ⟨_, _, hy⟩ ↦ by norm_num at hy; exact hy.symm,
        fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [hy]⟩⟩
    rw [himg, csSup_singleton]
    simp only [f, neg_zero, Real.exp_zero, sub_self, add_zero]
    linarith [Real.exp_pos (-1 : ℝ)]

/-- Smooth counterexample showing that the supremum Grönwall bound
`f 1 ≤ sup_{s ∈ [0, 1]} (h₂ s / h₁ s) + f 0` fails when `f 0 < 0` even with `h₁ = 1 > 0` and
`h₂ = 0 ≥ 0`: for `f t = -exp(-t)`, one has `f' + h₁ f = 0 = h₂` everywhere, yet
`sup_{[0, 1]} (h₂ / h₁) + f 0 = -1 < -exp(-1) = f 1`. -/
theorem gronwall_sup_counterexample_neg_init :
    let h₁ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let h₂ : ℝ → ℝ := fun _ ↦ (0 : ℝ)
    let f : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    ContDiff ℝ (⊤ : ℕ∞) h₁ ∧ ContDiff ℝ (⊤ : ℕ∞) h₂ ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ t ≥ 0, 0 < h₁ t) ∧ (∀ s ≥ 0, 0 ≤ h₂ s) ∧
    (∀ t > 0, deriv f t + h₁ t * f t ≤ h₂ t) ∧
    sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 1) + f 0 < f 1 := by
  intro h₁ h₂ f
  refine ⟨contDiff_const, contDiff_const, (Real.contDiff_exp.comp contDiff_id.neg).neg,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ le_rfl, fun t _ ↦ ?_, ?_⟩
  · have hdf : HasDerivAt f (Real.exp (-t)) t := by
      convert (((hasDerivAt_id t).neg).exp).neg using 1
      · ext x; rfl
      · dsimp; ring
    rw [hdf.deriv]; simp only [h₁, h₂, f]; linarith
  · have himg : ((fun s ↦ h₂ s / h₁ s) '' Set.Icc (0 : ℝ) 1) = {(0 : ℝ)} := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, h₁, h₂]
      exact ⟨fun ⟨_, _, hy⟩ ↦ by norm_num at hy; exact hy.symm,
        fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [hy]⟩⟩
    rw [himg, csSup_singleton]
    simp only [f, neg_zero, Real.exp_zero, zero_add, neg_lt_neg_iff]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

/-! ### 3. Smooth $C^1$ Positive-Part Regularizer -/

/-- Smooth $C^1$ quadratic-linear approximation to `z ↦ max z 0` at scale `δ > 0`, equal to `0` on
`(-∞, 0]`, `z ^ 2 / (2 * δ)` on `(0, δ)`, and `z - δ / 2` on `[δ, ∞)`. -/
def posPartSmooth (δ z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < δ then z ^ 2 / (2 * δ) else z - δ / 2

/-- Derivative of `posPartSmooth δ`, equal to `0` on `(-∞, 0]`, `z / δ` on `(0, δ)`, and `1` on
`[δ, ∞)`. -/
def posPartSmoothDeriv (δ z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < δ then z / δ else 1

/-- Definitional expansion of `posPartSmooth`. -/
theorem posPartSmooth_def (δ z : ℝ) :
    posPartSmooth δ z = if z ≤ 0 then 0 else if z < δ then z ^ 2 / (2 * δ) else z - δ / 2 := rfl

/-- Definitional expansion of `posPartSmoothDeriv`. -/
theorem posPartSmoothDeriv_def (δ z : ℝ) :
    posPartSmoothDeriv δ z = if z ≤ 0 then 0 else if z < δ then z / δ else 1 := rfl

/-- `posPartSmooth δ` evaluates to `0` at `z = 0`. -/
@[simp, grind =]
theorem posPartSmooth_zero (δ : ℝ) : posPartSmooth δ 0 = 0 := by simp [posPartSmooth]

/-- `posPartSmoothDeriv δ` evaluates to `0` at `z = 0`. -/
@[simp, grind =]
theorem posPartSmoothDeriv_zero (δ : ℝ) : posPartSmoothDeriv δ 0 = 0 := by
  simp [posPartSmoothDeriv]

/-- `posPartSmooth δ z` vanishes for `z ≤ 0`. -/
theorem posPartSmooth_of_nonpos {δ z : ℝ} (hz : z ≤ 0) : posPartSmooth δ z = 0 := by
  simp [posPartSmooth, hz]

/-- `posPartSmoothDeriv δ z` vanishes for `z ≤ 0`. -/
theorem posPartSmoothDeriv_of_nonpos {δ z : ℝ} (hz : z ≤ 0) : posPartSmoothDeriv δ z = 0 := by
  simp [posPartSmoothDeriv, hz]

/-- Evaluation of `posPartSmooth δ z` on the transition band `z ∈ (0, δ)`. -/
theorem posPartSmooth_of_mem_Ioo {δ z : ℝ} (hz : z ∈ Set.Ioo 0 δ) :
    posPartSmooth δ z = z ^ 2 / (2 * δ) := by simp [posPartSmooth, not_le.mpr hz.1, hz.2]

/-- Evaluation of `posPartSmooth δ z` above the transition scale `δ ≤ z` (`0 < δ`). -/
theorem posPartSmooth_of_ge {δ z : ℝ} (hδ : 0 < δ) (hz : δ ≤ z) :
    posPartSmooth δ z = z - δ / 2 := by
  simp [posPartSmooth, not_le.mpr (hδ.trans_le hz), not_lt.mpr hz]

/-- Evaluation of `posPartSmoothDeriv δ z` on the transition band `z ∈ (0, δ)`. -/
theorem posPartSmoothDeriv_of_mem_Ioo {δ z : ℝ} (hz : z ∈ Set.Ioo 0 δ) :
    posPartSmoothDeriv δ z = z / δ := by simp [posPartSmoothDeriv, not_le.mpr hz.1, hz.2]

/-- Evaluation of `posPartSmoothDeriv δ z` above the transition scale `δ ≤ z` (`0 < δ`). -/
theorem posPartSmoothDeriv_of_ge {δ z : ℝ} (hδ : 0 < δ) (hz : δ ≤ z) :
    posPartSmoothDeriv δ z = 1 := by
  simp [posPartSmoothDeriv, not_le.mpr (hδ.trans_le hz), not_lt.mpr hz]

/-- Pointwise derivative `HasDerivAt (posPartSmooth δ) (posPartSmoothDeriv δ z) z` across all of
`ℝ`, including the two $C^1$ splice points `z = 0` and `z = δ`. -/
theorem hasDerivAt_posPartSmooth {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasDerivAt (posPartSmooth δ) (posPartSmoothDeriv δ z) z := by
  have hquad_deriv : ∀ w : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * δ)) (w / δ) w := fun w ↦ by
    convert (hasDerivAt_pow 2 w).div_const (2 * δ) using 1
    field_simp [hδ.ne']; ring
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · rw [posPartSmoothDeriv_of_nonpos hz_neg.le]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hz_neg] with w hw
    exact posPartSmooth_of_nonpos (Set.mem_Iio.mp hw).le
  · rw [posPartSmoothDeriv_zero]
    have hunion : HasDerivWithinAt (posPartSmooth δ) 0 (Set.Iic 0 ∪ Set.Ici 0) 0 := by
      refine HasDerivWithinAt.union ?_ ?_
      · exact (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
          (fun w hw ↦ posPartSmooth_of_nonpos hw) (posPartSmooth_zero δ)
      · have h0 : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / (2 * δ)) 0 (Set.Ici 0) 0 := by
          simpa using (hquad_deriv 0).hasDerivWithinAt
        refine h0.congr_of_eventuallyEq ?_ (by simp)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ), self_mem_nhdsWithin]
          with w hwδ hw0
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hw0) with rfl | hw_pos
        · simp
        · exact posPartSmooth_of_mem_Ioo ⟨hw_pos, hwδ⟩
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rcases lt_trichotomy z δ with hz_lt | hz_eq | hz_gt
    · rw [posPartSmoothDeriv_of_mem_Ioo ⟨hz_pos, hz_lt⟩]
      refine (hquad_deriv z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hz_pos, hz_lt⟩] with w hw
      exact posPartSmooth_of_mem_Ioo hw
    · subst z
      rw [posPartSmoothDeriv_of_ge hδ le_rfl]
      have hunion : HasDerivWithinAt (posPartSmooth δ) 1 (Set.Iic δ ∪ Set.Ici δ) δ := by
        refine HasDerivWithinAt.union ?_ ?_
        · have hδ_left : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / (2 * δ)) 1 (Set.Iic δ) δ := by
            simpa [div_self hδ.ne'] using (hquad_deriv δ).hasDerivWithinAt
          have hval_δ : posPartSmooth δ δ = δ ^ 2 / (2 * δ) := by
            rw [posPartSmooth_of_ge hδ le_rfl]; field_simp [hδ.ne']; ring
          refine hδ_left.congr_of_eventuallyEq ?_ hval_δ
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hδ), self_mem_nhdsWithin]
            with w hw0 hwδ
          rcases eq_or_lt_of_le (Set.mem_Iic.mp hwδ) with rfl | hw_lt
          · exact hval_δ
          · exact posPartSmooth_of_mem_Ioo ⟨hw0, hw_lt⟩
        · have hlin : HasDerivWithinAt (fun u : ℝ ↦ u - δ / 2) 1 (Set.Ici δ) δ :=
            ((hasDerivAt_id δ).sub_const (δ / 2)).hasDerivWithinAt
          exact hlin.congr (fun w hw ↦ posPartSmooth_of_ge hδ hw) (posPartSmooth_of_ge hδ le_rfl)
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [posPartSmoothDeriv_of_ge hδ hz_gt.le]
      refine ((hasDerivAt_id z).sub_const (δ / 2)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hz_gt] with w hw
      exact posPartSmooth_of_ge hδ (Set.mem_Ioi.mp hw).le

/-- Global continuity of `posPartSmooth δ` for `0 < δ`. -/
theorem continuous_posPartSmooth {δ : ℝ} (hδ : 0 < δ) : Continuous (posPartSmooth δ) :=
  Differentiable.continuous fun z ↦ (hasDerivAt_posPartSmooth hδ z).differentiableAt

/-- Global continuity of `posPartSmoothDeriv δ` for `0 < δ`. -/
theorem continuous_posPartSmoothDeriv {δ : ℝ} (hδ : 0 < δ) : Continuous (posPartSmoothDeriv δ) := by
  have heq : posPartSmoothDeriv δ =
      fun z : ℝ ↦ if z ≤ 0 then (0 : ℝ) else if z ≤ δ then z / δ else 1 := by
    ext z
    rcases le_or_gt z 0 with hz0 | hz0
    · simp [posPartSmoothDeriv, hz0]
    · rcases lt_trichotomy z δ with hlt | hz_eq | hgt
      · simp [posPartSmoothDeriv, not_le.mpr hz0, hlt, hlt.le]
      · subst z; simp [posPartSmoothDeriv, not_le.mpr hδ, div_self hδ.ne']
      · simp [posPartSmoothDeriv, not_le.mpr hz0, not_lt.mpr hgt.le, not_le.mpr hgt]
  rw [heq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · refine (continuous_if_le continuous_id continuous_const
      (continuous_id.div_const δ).continuousOn continuousOn_const ?_).continuousOn
    intro z hz; change z = δ at hz; dsimp; rw [hz, div_self hδ.ne']
  · intro z hz; change z = 0 at hz; simp [hz, hδ.le]

/-- Nonnegativity of `posPartSmooth δ z` for `0 < δ`. -/
theorem posPartSmooth_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : 0 ≤ posPartSmooth δ z := by
  simp only [posPartSmooth]; split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · linarith

/-- Upper bound `posPartSmooth δ z ≤ max z 0` for `0 < δ`. -/
theorem posPartSmooth_le_max {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : posPartSmooth δ z ≤ max z 0 := by
  simp only [posPartSmooth]; split_ifs with h1 h2
  · exact le_max_right z 0
  · rw [max_eq_left (not_le.mp h1).le, div_le_iff₀ (by positivity)]; nlinarith
  · rw [max_eq_left (hδ.le.trans (not_lt.mp h2))]; linarith

/-- Lower bound `max z 0 - δ / 2 ≤ posPartSmooth δ z` for `0 < δ`. -/
theorem sub_half_le_posPartSmooth {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    max z 0 - δ / 2 ≤ posPartSmooth δ z := by
  simp only [posPartSmooth]; split_ifs with h1 h2
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left (not_le.mp h1).le, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (z - δ)]
  · rw [max_eq_left (hδ.le.trans (not_lt.mp h2))]

/-- Nonnegativity of `posPartSmoothDeriv δ z` for `0 < δ`. -/
theorem posPartSmoothDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : 0 ≤ posPartSmoothDeriv δ z := by
  simp only [posPartSmoothDeriv]; split_ifs with h1 h2
  · exact le_rfl
  · exact div_nonneg (not_le.mp h1).le hδ.le
  · exact zero_le_one

/-- Upper bound `posPartSmoothDeriv δ z ≤ 1` for `0 < δ`. -/
theorem posPartSmoothDeriv_le_one {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : posPartSmoothDeriv δ z ≤ 1 := by
  simp only [posPartSmoothDeriv]; split_ifs with h1 h2
  · exact zero_le_one
  · exact (div_le_one hδ).mpr h2.le
  · exact le_rfl

/-- Pointwise convergence `posPartSmooth δ z → max z 0` as `δ → 0⁺`. -/
theorem tendsto_posPartSmooth_nhdsGT_zero (z : ℝ) :
    Tendsto (fun δ ↦ posPartSmooth δ z) (𝓝[>] 0) (𝓝 (max z 0)) := by
  have hlow : Tendsto (fun δ : ℝ ↦ max z 0 - δ / 2) (𝓝[>] 0) (𝓝 (max z 0)) := by
    have hcont : Continuous (fun δ : ℝ ↦ max z 0 - δ / 2) :=
      continuous_const.sub (continuous_id.div_const 2)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using sub_half_le_posPartSmooth hδ z
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using posPartSmooth_le_max hδ z

/-- Key comparison inequality for `posPartSmoothDeriv`: for all `z, w : ℝ` and `0 < δ`,
`z * (posPartSmoothDeriv δ w - posPartSmoothDeriv δ z) ≤ 1_{(0, δ)}(z) * z`. -/
theorem mul_sub_posPartSmoothDeriv_le {δ : ℝ} (hδ : 0 < δ) (z w : ℝ) :
    z * (posPartSmoothDeriv δ w - posPartSmoothDeriv δ z) ≤ (Set.Ioo 0 δ).indicator id z := by
  rcases le_or_gt z 0 with hz_le | hz_pos
  · have hz_not : z ∉ Set.Ioo 0 δ := fun h ↦ not_lt_of_ge hz_le h.1
    rw [Set.indicator_of_notMem hz_not, posPartSmoothDeriv_of_nonpos hz_le, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hz_le (posPartSmoothDeriv_nonneg hδ w)
  · rcases lt_or_ge z δ with hz_lt | hz_ge
    · have hz_mem : z ∈ Set.Ioo 0 δ := ⟨hz_pos, hz_lt⟩
      rw [Set.indicator_of_mem hz_mem, id_eq]
      have hdiff_le : posPartSmoothDeriv δ w - posPartSmoothDeriv δ z ≤ 1 := by
        linarith [posPartSmoothDeriv_le_one hδ w, posPartSmoothDeriv_nonneg hδ z]
      nlinarith
    · have hz_not : z ∉ Set.Ioo 0 δ := fun h ↦ not_lt_of_ge hz_ge h.2
      rw [Set.indicator_of_notMem hz_not, posPartSmoothDeriv_of_ge hδ hz_ge]
      exact mul_nonpos_of_nonneg_of_nonpos hz_pos.le
        (sub_nonpos.mpr (posPartSmoothDeriv_le_one hδ w))

end Papers.arxiv_2406_15077

end
