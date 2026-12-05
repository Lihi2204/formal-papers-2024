module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04656.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic

/-!
# Output Feedback Invariance of Nonuniform Complete Observability and Detectability

This module formalizes Section 4.1 and Section 5 of `arXiv:2410.04656v1`:

1. **Closed-loop output feedback formulation**: substituting $u(t) = -F(t) y(t)$ with
   $K(t) := B(t) F(t)$ into $\dot{x} = A(t)x + B(t)u$, $y = C(t)x$ produces the closed-loop
   plant $\dot{x} = (A(t) - K(t) C(t)) x$ (`\eqref{ClosedLoop2a}`–`\eqref{ClosedLoop2b}`).
2. **Robustness of nonuniform bounded growth (Lemma 4.1)**: if $A$ admits
   nonuniform bounded growth with constants $(K_0, a, \varepsilon)$,
   $\|K(z)\| \le \mathcal{K} e^{\delta z}$, $\|C(z)\| \le \mathcal{C} e^{-\gamma z}$, and
   $\gamma - (\varepsilon + \delta) > 0$, then $\tilde{A} := A - KC$ admits nonuniform bounded
   growth on $[0, +\infty)$ with constants
   $(K_0 \exp(K_0 \mathcal{K} \mathcal{C} / (\gamma - (\varepsilon + \delta))), a, \varepsilon)$.
3. **Preservation of nonuniform complete observability under output feedback (Theorem 4.1)**:
under the hypotheses of Lemma 4.1 (both with the paper's auxiliary
   condition $-a + \varepsilon + \delta > 0$ and unconditionally for all $a \in \mathbb{R}$),
   $(A, C)$ is nonuniformly completely observable if and only if $(A - KC, C)$ is nonuniformly
   completely observable.
4. **Uniform exponential stability and detectability (Section 5, `\eqref{SistError}`, Definition
   5.1)**: observer error dynamics $\dot{e}(t) = (A(t) - P(t) C(t)) e(t)$, uniform exponential
   decay of estimation error under uniform exponential detectability, and preservation of NUCO
   under uniformly bounded observer gains when $C(t)$ decays exponentially.

## Main declarations

* `Papers.arxiv_2410_04656.outputFeedbackClosedLoop`: closed-loop system matrix
  $A(t) - (B(t) F(t)) C(t)$ induced by output feedback $u(t) = -F(t) y(t)$.
* `Papers.arxiv_2410_04656.hasNonuniformBoundedGrowthWith_sub_gain`,
  `Papers.arxiv_2410_04656.hasNonuniformBoundedGrowth_sub_gain`: preservation of nonuniform
  bounded growth under $A \mapsto A - KC$ (Lemma 4.1).
* `Papers.arxiv_2410_04656.isNUCO_iff_outputFeedback_of_nubg`,
  `Papers.arxiv_2410_04656.theorem_observableconK`: preservation of nonuniform complete
  observability under output feedback (Theorem 4.1).
* `Papers.arxiv_2410_04656.IsUniformlyExpStable.isUniformlyExpDetectable`,
  `Papers.arxiv_2410_04656.observer_error_decay_of_expStable`,
  `Papers.arxiv_2410_04656.isNUCO_iff_observerGain_of_nubg`: Section 5 stability and
  detectability results (`\eqref{SistError}`, Definition 5.1).

## Source correspondence

* Section 4.1 (lines 423–694, Lemma 4.1 `\label{RobustezNUBG}`, Theorem 4.1
  `\label{observableconK}`).
* Section 5 (lines 714–760, `\eqref{SistError}`, Definition 5.1).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section ClosedLoop

variable {n p m : Type*} [Fintype p] [Fintype m]

/-- Closed-loop state matrix $A(t) - (B(t) F(t)) C(t)$ obtained from $\dot{x} = A(t)x + B(t)u$,
$y = C(t)x$ under linear output feedback $u(t) = -F(t) y(t)$. -/
@[expose] def outputFeedbackClosedLoop (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (C : ℝ → Matrix m n ℝ) (F : ℝ → Matrix p m ℝ) : ℝ → Matrix n n ℝ :=
  fun t ↦ A t - (B t * F t) * C t

/-- Definitional unfolding of `outputFeedbackClosedLoop`. -/
theorem outputFeedbackClosedLoop_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (C : ℝ → Matrix m n ℝ) (F : ℝ → Matrix p m ℝ) :
    outputFeedbackClosedLoop A B C F = fun t ↦ A t - (B t * F t) * C t := rfl

/-- Pointwise evaluation of `outputFeedbackClosedLoop`. -/
@[simp, grind =] theorem outputFeedbackClosedLoop_apply (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) (C : ℝ → Matrix m n ℝ) (F : ℝ → Matrix p m ℝ) (t : ℝ) :
    outputFeedbackClosedLoop A B C F t = A t - (B t * F t) * C t := rfl

/-- With $K(t) := B(t) F(t)$, `outputFeedbackClosedLoop A B C F` equals $A - KC$. -/
theorem outputFeedbackClosedLoop_eq_sub_gain (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (C : ℝ → Matrix m n ℝ) (F : ℝ → Matrix p m ℝ) :
    outputFeedbackClosedLoop A B C F = fun t ↦ A t - (fun s ↦ B s * F s) t * C t := rfl

/-- Local bounded measurability of $A - KC$ from that of $A$, $K$, and $C$. -/
theorem IsLocBoundedMeasurable.sub_outputGain [Fintype n] [DecidableEq n] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A) (hK : IsLocBoundedMeasurable K)
    (hC : IsLocBoundedMeasurable C) :
    IsLocBoundedMeasurable (fun t ↦ A t - K t * C t) :=
  hA.sub (hK.mul hC)

/-- Local bounded measurability of the output-feedback closed-loop matrix. -/
theorem IsLocBoundedMeasurable.outputFeedbackClosedLoop [Fintype n] [DecidableEq n]
    [DecidableEq p] [DecidableEq m] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {C : ℝ → Matrix m n ℝ} {F : ℝ → Matrix p m ℝ}
    (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    (hC : IsLocBoundedMeasurable C) (hF : IsLocBoundedMeasurable F) :
    IsLocBoundedMeasurable (outputFeedbackClosedLoop A B C F) :=
  hA.sub_outputGain (hB.mul hF) hC

end ClosedLoop

section Lemma41Helpers

private lemma gronwall_continuous_on_Icc {u w : ℝ → ℝ} {C₀ T : ℝ} (hT : 0 ≤ T) (_hC₀ : 0 ≤ C₀)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T))
    (hw_nonneg : ∀ r ∈ Set.Icc 0 T, 0 ≤ w r)
    (hineq : ∀ r ∈ Set.Icc 0 T, u r ≤ C₀ + ∫ s in (0 : ℝ)..r, w s * u s) :
    ∀ r ∈ Set.Icc 0 T, u r ≤ C₀ * Real.exp (∫ s in (0 : ℝ)..r, w s) := by
  let H : ℝ → ℝ := fun r ↦ C₀ + ∫ s in (0 : ℝ)..r, w s * u s
  let W : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, w s
  let g : ℝ → ℝ := fun r ↦ H r * Real.exp (-W r)
  have hwu_cont : ContinuousOn (fun s ↦ w s * u s) (Set.Icc 0 T) := hw.mul hu
  have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · refine (continuousOn_const.add ?_).mul
        ((Real.continuous_exp.comp continuous_neg).comp_continuousOn ?_)
      · exact Set.uIcc_of_le hT ▸
          intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := 0) (b₁ := 0)
            (b₂ := T) (hwu_cont.intervalIntegrable_of_Icc hT) Set.left_mem_uIcc
      · exact Set.uIcc_of_le hT ▸
          intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := 0) (b₁ := 0)
            (b₂ := T) (hw.intervalIntegrable_of_Icc hT) Set.left_mem_uIcc
    · intro r hr
      have hr' : r ∈ Set.Ioo (0 : ℝ) T := (interior_Icc (α := ℝ)) ▸ hr
      have hH_d : HasDerivAt H (w r * u r) r := by
        simpa [H] using (intervalIntegral.integral_hasDerivAt_right
          ((hwu_cont.mono (Set.Icc_subset_Icc_right hr'.2.le)).intervalIntegrable_of_Icc hr'.1.le)
          (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hr'.1 hr'.2) ▸
            hwu_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hwu_cont.continuousAt (Icc_mem_nhds hr'.1 hr'.2))).const_add C₀
      have hW_d : HasDerivAt W (w r) r :=
        intervalIntegral.integral_hasDerivAt_right
          ((hw.mono (Set.Icc_subset_Icc_right hr'.2.le)).intervalIntegrable_of_Icc hr'.1.le)
          (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hr'.1 hr'.2) ▸
            hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hw.continuousAt (Icc_mem_nhds hr'.1 hr'.2))
      exact (hH_d.mul (hW_d.neg.exp)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Set.Ioo (0 : ℝ) T := (interior_Icc (α := ℝ)) ▸ hr
      have hH_d : HasDerivAt H (w r * u r) r := by
        simpa [H] using (intervalIntegral.integral_hasDerivAt_right
          ((hwu_cont.mono (Set.Icc_subset_Icc_right hr'.2.le)).intervalIntegrable_of_Icc hr'.1.le)
          (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hr'.1 hr'.2) ▸
            hwu_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hwu_cont.continuousAt (Icc_mem_nhds hr'.1 hr'.2))).const_add C₀
      have hW_d : HasDerivAt W (w r) r :=
        intervalIntegral.integral_hasDerivAt_right
          ((hw.mono (Set.Icc_subset_Icc_right hr'.2.le)).intervalIntegrable_of_Icc hr'.1.le)
          (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hr'.1 hr'.2) ▸
            hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hw.continuousAt (Icc_mem_nhds hr'.1 hr'.2))
      have hg_d : HasDerivAt g (w r * u r * Real.exp (-W r) +
          H r * (Real.exp (-W r) * -w r)) r :=
        hH_d.mul (hW_d.neg.exp)
      rw [hg_d.deriv]
      have hur : u r ≤ H r := hineq r (interior_subset hr)
      have hwr : 0 ≤ w r := hw_nonneg r (interior_subset hr)
      have hexp : 0 < Real.exp (-W r) := Real.exp_pos _
      nlinarith [mul_nonneg hwr (sub_nonneg.mpr hur)]
  intro r hr
  have hg_le : g r ≤ g 0 := hg_anti (Set.left_mem_Icc.mpr hT) hr hr.1
  have hg0 : g 0 = C₀ := by simp [g, H, W]
  rw [hg0] at hg_le
  have hHr : H r ≤ C₀ * Real.exp (W r) := by
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (W r)).le
    have hsimp : g r * Real.exp (W r) = H r := by
      dsimp only [g]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  exact (hineq r hr).trans hHr

private lemma integral_exp_decay_le {c : ℝ} (hc : 0 < c) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (_ht : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, Real.exp (-c * s) ≤ 1 / c := by
  have hint : ∫ s in t₁..t₂, Real.exp (-c * s) =
      (Real.exp (-c * t₂) - Real.exp (-c * t₁)) / (-c) := by
    have hderiv : ∀ s ∈ Set.uIcc t₁ t₂,
        HasDerivAt (fun r ↦ Real.exp (-c * r) / (-c)) (Real.exp (-c * s)) s := fun s _ ↦ by
      have hd : HasDerivAt (fun r ↦ Real.exp (-c * r)) (Real.exp (-c * s) * (-c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-c)).exp
      convert hd.div_const (-c) using 1
      field_simp [hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    ring
  rw [hint, div_neg, ← neg_div, neg_sub]
  refine div_le_div_of_nonneg_right ?_ hc.le
  linarith [Real.exp_le_one_iff.mpr (show -c * t₁ ≤ 0 by nlinarith), Real.exp_pos (-c * t₂)]

private lemma sub_gain_norm_le_of_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ}
    {K₀ a ε 𝒦 𝒞 δ γ : ℝ} (hA : IsLocBoundedMeasurable A)
    (hK : IsLocBoundedMeasurable K) (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖ ≤
      K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ))) *
        Real.exp (ε * t₁) * Real.exp (a * (t₂ - t₁)) := by
  obtain ⟨hK₀, _, _, hΦ⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  have hKC : IsLocBoundedMeasurable (fun s ↦ K s * C s) := hK.mul hC
  let u : ℝ → ℝ := fun r ↦ Real.exp (-a * (t₁ + r)) *
    ‖transitionMatrix (fun s ↦ A s - K s * C s) (t₁ + r) t₁‖
  let w : ℝ → ℝ := fun r ↦ K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * (t₁ + r))
  have hu_cont : ContinuousOn u (Set.Icc 0 (t₂ - t₁)) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.add continuous_id))).mul
      (continuous_norm.comp ((continuous_transitionMatrix_fst _ t₁).comp
        (continuous_const.add continuous_id)))).continuousOn
  have hw_cont : ContinuousOn w (Set.Icc 0 (t₂ - t₁)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.add continuous_id)))).continuousOn
  have hineq : ∀ r ∈ Set.Icc 0 (t₂ - t₁),
      u r ≤ K₀ * Real.exp ((-a + ε) * t₁) + ∫ τ in (0 : ℝ)..r, w τ * u τ := by
    intro r hr
    have htr : 0 ≤ t₁ + r := by linarith [hr.1]
    have hduh := transitionMatrix_sub_eq_sub_integral hA hKC htr ht₁
    have hnorm1 : ‖transitionMatrix (fun s ↦ A s - K s * C s) (t₁ + r) t₁‖ ≤
        ‖transitionMatrix A (t₁ + r) t₁‖ +
          ‖∫ s in t₁..(t₁ + r), transitionMatrix A (t₁ + r) s * (K s * C s) *
            transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ := by
      rw [hduh, sub_eq_add_neg]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have hint_norm : ‖∫ s in t₁..(t₁ + r), transitionMatrix A (t₁ + r) s * (K s * C s) *
        transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ ≤
        ∫ s in t₁..(t₁ + r), ‖transitionMatrix A (t₁ + r) s * (K s * C s) *
          transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith [hr.1])
    have hint_mono : ∫ s in t₁..(t₁ + r), ‖transitionMatrix A (t₁ + r) s * (K s * C s) *
        transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ ≤
        ∫ s in t₁..(t₁ + r), K₀ * Real.exp (a * (t₁ + r - s) + ε * s) *
          (𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s))) *
          ‖transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ := by
      refine intervalIntegral.integral_mono_on (by linarith [hr.1]) ?_ ?_ fun s hs ↦ ?_
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hr.1])).mpr
          ((((IsLocBoundedMeasurable.of_continuous
            (continuous_transitionMatrix_snd A (t₁ + r))).mul hKC).mul
            (IsLocBoundedMeasurable.of_continuous
              (continuous_transitionMatrix_fst _ t₁))).integrableOn_norm_Icc ht₁
            (by linarith [hr.1])))
      · exact (((((Real.continuous_exp.comp (by continuity)).const_mul K₀).mul
            ((Real.continuous_exp.comp (by continuity)).const_mul 𝒦 |>.mul
              ((Real.continuous_exp.comp (by continuity)).const_mul 𝒞))).mul
            (continuous_norm.comp (continuous_transitionMatrix_fst _ t₁))).intervalIntegrable
            t₁ (t₁ + r))
      · have hs0 : 0 ≤ s := ht₁.trans hs.1
        have hΦs : ‖transitionMatrix A (t₁ + r) s‖ ≤
            K₀ * Real.exp (a * (t₁ + r - s) + ε * s) :=
          (hΦ (t₁ + r) htr s hs0).trans_eq (by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.2), mul_assoc, ← Real.exp_add]; congr 2; ring)
        have hKCs : ‖K s * C s‖ ≤ 𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s)) :=
          (Matrix.l2_opNorm_mul (K s) (C s)).trans
            (mul_le_mul (hKbnd s hs0) (hCbnd s hs0) (norm_nonneg _) (by positivity))
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hΦs hKCs (norm_nonneg _)
            (by positivity))) (norm_nonneg _))
    have hΦ0 : ‖transitionMatrix A (t₁ + r) t₁‖ ≤ K₀ * Real.exp (a * r + ε * t₁) :=
      (hΦ (t₁ + r) htr t₁ ht₁).trans_eq (by
        rw [show |t₁ + r - t₁| = r by rw [add_sub_cancel_left, abs_of_nonneg hr.1],
          mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hshift : ∫ s in t₁..(t₁ + r), K₀ * Real.exp (a * (t₁ + r - s) + ε * s) *
        (𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s))) *
        ‖transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ =
        Real.exp (a * (t₁ + r)) * ∫ τ in (0 : ℝ)..r, w τ * u τ := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun s ↦ K₀ * Real.exp (a * (t₁ + r - s) + ε * s) *
          (𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s))) *
          ‖transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖) t₁ (a := 0) (b := r)
      simp only [zero_add, add_comm r t₁] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [w, u]
      simp only [add_comm τ t₁]
      have hexp : Real.exp (a * (t₁ + r)) *
          (Real.exp (-(γ - (ε + δ)) * (t₁ + τ)) * Real.exp (-a * (t₁ + τ))) =
          Real.exp (a * (t₁ + r - (t₁ + τ)) + ε * (t₁ + τ)) *
            (Real.exp (δ * (t₁ + τ)) * Real.exp (-γ * (t₁ + τ))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc K₀ * Real.exp (a * (t₁ + r - (t₁ + τ)) + ε * (t₁ + τ)) *
            (𝒦 * Real.exp (δ * (t₁ + τ)) * (𝒞 * Real.exp (-γ * (t₁ + τ)))) *
            ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ + τ) t₁‖
        _ = K₀ * 𝒦 * 𝒞 * (Real.exp (a * (t₁ + r - (t₁ + τ)) + ε * (t₁ + τ)) *
              (Real.exp (δ * (t₁ + τ)) * Real.exp (-γ * (t₁ + τ)))) *
              ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ + τ) t₁‖ := by ring
        _ = K₀ * 𝒦 * 𝒞 * (Real.exp (a * (t₁ + r)) *
              (Real.exp (-(γ - (ε + δ)) * (t₁ + τ)) * Real.exp (-a * (t₁ + τ)))) *
              ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ + τ) t₁‖ := by rw [← hexp]
        _ = Real.exp (a * (t₁ + r)) * (K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * (t₁ + τ)) *
              (Real.exp (-a * (t₁ + τ)) *
                ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ + τ) t₁‖)) := by ring
    dsimp only [u]
    have hcomb : ‖transitionMatrix (fun s ↦ A s - K s * C s) (t₁ + r) t₁‖ ≤
        K₀ * Real.exp (a * r + ε * t₁) +
          Real.exp (a * (t₁ + r)) * ∫ τ in (0 : ℝ)..r, w τ * u τ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-a * (t₁ + r))).le
    refine hmul.trans_eq ?_
    rw [mul_add, ← mul_assoc _ K₀, mul_comm (Real.exp (-a * (t₁ + r))) K₀, mul_assoc K₀,
      ← Real.exp_add, show -a * (t₁ + r) + (a * r + ε * t₁) = (-a + ε) * t₁ by ring,
      ← mul_assoc (Real.exp (-a * (t₁ + r))), ← Real.exp_add,
      show -a * (t₁ + r) + a * (t₁ + r) = 0 by ring, Real.exp_zero, one_mul]
  have hgron := gronwall_continuous_on_Icc (sub_nonneg.mpr ht) (by positivity) hu_cont hw_cont
    (fun r _ ↦ by dsimp only [w]; positivity) hineq (t₂ - t₁)
    (Set.right_mem_Icc.mpr (sub_nonneg.mpr ht))
  have hw_int : ∫ τ in (0 : ℝ)..(t₂ - t₁), w τ ≤ K₀ * 𝒦 * 𝒞 / (γ - (ε + δ)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun s ↦ K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * s)) t₁ (a := 0) (b := t₂ - t₁)
    have hcomp' : ∫ τ in (0 : ℝ)..(t₂ - t₁), w τ =
        ∫ s in t₁..t₂, K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * s) := by
      have hcongr : ∫ τ in (0 : ℝ)..(t₂ - t₁), w τ =
          ∫ x in (0 : ℝ)..(t₂ - t₁), K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * (x + t₁)) :=
        intervalIntegral.integral_congr fun x _ ↦ by dsimp only [w]; rw [add_comm t₁ x]
      rw [hcongr, hcomp, zero_add, sub_add_cancel]
    rw [hcomp', intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_exp_decay_le hged ht₁ ht) (by positivity)).trans_eq
      (by ring)
  have hu_t2 : u (t₂ - t₁) = Real.exp (-a * t₂) *
      ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖ := by
    simp [u]
  rw [hu_t2] at hgron
  have hmul2 := mul_le_mul_of_nonneg_left
    (hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_int) (by positivity)))
    (Real.exp_pos (a * t₂)).le
  have hexp : Real.exp (a * t₂) * Real.exp ((-a + ε) * t₁) =
      Real.exp (ε * t₁) * Real.exp (a * (t₂ - t₁)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖
    _ = Real.exp (a * t₂) * (Real.exp (-a * t₂) *
          ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖) := by
        rw [← mul_assoc, ← Real.exp_add, show a * t₂ + -a * t₂ = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (a * t₂) *
          (K₀ * Real.exp ((-a + ε) * t₁) * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ)))) := hmul2
    _ = K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ))) *
          (Real.exp (a * t₂) * Real.exp ((-a + ε) * t₁)) := by ring
    _ = K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ))) *
          Real.exp (ε * t₁) * Real.exp (a * (t₂ - t₁)) := by rw [hexp]; ring

private lemma sub_gain_norm_le_of_ge {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ}
    {K₀ a ε 𝒦 𝒞 δ γ : ℝ} (hA : IsLocBoundedMeasurable A)
    (hK : IsLocBoundedMeasurable K) (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) {t₁ t₂ : ℝ} (ht₂ : 0 ≤ t₂) (ht : t₂ ≤ t₁) :
    ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖ ≤
      K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ))) *
        Real.exp (ε * t₁) * Real.exp (a * (t₁ - t₂)) := by
  obtain ⟨hK₀, _, _, hΦ⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  have hKC : IsLocBoundedMeasurable (fun s ↦ K s * C s) := hK.mul hC
  let u : ℝ → ℝ := fun r ↦ Real.exp (a * (t₁ - r)) *
    ‖transitionMatrix (fun s ↦ A s - K s * C s) (t₁ - r) t₁‖
  let w : ℝ → ℝ := fun r ↦ K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * (t₁ - r))
  have hu_cont : ContinuousOn u (Set.Icc 0 (t₁ - t₂)) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul
      (continuous_norm.comp ((continuous_transitionMatrix_fst _ t₁).comp
        (continuous_const.sub continuous_id)))).continuousOn
  have hw_cont : ContinuousOn w (Set.Icc 0 (t₁ - t₂)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).continuousOn
  have hineq : ∀ r ∈ Set.Icc 0 (t₁ - t₂),
      u r ≤ K₀ * Real.exp ((a + ε) * t₁) + ∫ τ in (0 : ℝ)..r, w τ * u τ := by
    intro r hr
    have htr : 0 ≤ t₁ - r := by linarith [hr.2]
    have ht₁0 : 0 ≤ t₁ := ht₂.trans ht
    have hduh := transitionMatrix_sub_eq_sub_integral hA hKC htr ht₁0
    have hswap : ∫ s in t₁..(t₁ - r), transitionMatrix A (t₁ - r) s * (K s * C s) *
        transitionMatrix (fun z ↦ A z - K z * C z) s t₁ =
        -(∫ s in (t₁ - r)..t₁, transitionMatrix A (t₁ - r) s * (K s * C s) *
          transitionMatrix (fun z ↦ A z - K z * C z) s t₁) :=
      intervalIntegral.integral_symm _ _
    have hnorm1 : ‖transitionMatrix (fun s ↦ A s - K s * C s) (t₁ - r) t₁‖ ≤
        ‖transitionMatrix A (t₁ - r) t₁‖ +
          ‖∫ s in (t₁ - r)..t₁, transitionMatrix A (t₁ - r) s * (K s * C s) *
            transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ := by
      rw [hduh, hswap, sub_neg_eq_add]; exact norm_add_le _ _
    have hint_norm : ‖∫ s in (t₁ - r)..t₁, transitionMatrix A (t₁ - r) s * (K s * C s) *
        transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ ≤
        ∫ s in (t₁ - r)..t₁, ‖transitionMatrix A (t₁ - r) s * (K s * C s) *
          transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith [hr.1])
    have hint_mono : ∫ s in (t₁ - r)..t₁, ‖transitionMatrix A (t₁ - r) s * (K s * C s) *
        transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ ≤
        ∫ s in (t₁ - r)..t₁, K₀ * Real.exp (a * (s - (t₁ - r)) + ε * s) *
          (𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s))) *
          ‖transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ := by
      refine intervalIntegral.integral_mono_on (by linarith [hr.1]) ?_ ?_ fun s hs ↦ ?_
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hr.1])).mpr
          ((((IsLocBoundedMeasurable.of_continuous
            (continuous_transitionMatrix_snd A (t₁ - r))).mul hKC).mul
            (IsLocBoundedMeasurable.of_continuous
              (continuous_transitionMatrix_fst _ t₁))).integrableOn_norm_Icc htr
            (by linarith [hr.1])))
      · exact (((((Real.continuous_exp.comp (by continuity)).const_mul K₀).mul
            ((Real.continuous_exp.comp (by continuity)).const_mul 𝒦 |>.mul
              ((Real.continuous_exp.comp (by continuity)).const_mul 𝒞))).mul
            (continuous_norm.comp (continuous_transitionMatrix_fst _ t₁))).intervalIntegrable
            (t₁ - r) t₁)
      · have hs0 : 0 ≤ s := htr.trans hs.1
        have hΦs : ‖transitionMatrix A (t₁ - r) s‖ ≤
            K₀ * Real.exp (a * (s - (t₁ - r)) + ε * s) :=
          (hΦ (t₁ - r) htr s hs0).trans_eq (by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1), mul_assoc, ← Real.exp_add]
            congr 2; ring)
        have hKCs : ‖K s * C s‖ ≤ 𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s)) :=
          (Matrix.l2_opNorm_mul (K s) (C s)).trans
            (mul_le_mul (hKbnd s hs0) (hCbnd s hs0) (norm_nonneg _) (by positivity))
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hΦs hKCs (norm_nonneg _)
            (by positivity))) (norm_nonneg _))
    have hΦ0 : ‖transitionMatrix A (t₁ - r) t₁‖ ≤ K₀ * Real.exp (a * r + ε * t₁) :=
      (hΦ (t₁ - r) htr t₁ ht₁0).trans_eq (by
        rw [abs_sub_comm, show t₁ - (t₁ - r) = r by ring, abs_of_nonneg hr.1,
          mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hshift : ∫ s in (t₁ - r)..t₁, K₀ * Real.exp (a * (s - (t₁ - r)) + ε * s) *
        (𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s))) *
        ‖transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖ =
        Real.exp (-a * (t₁ - r)) * ∫ τ in (0 : ℝ)..r, w τ * u τ := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s ↦ K₀ * Real.exp (a * (s - (t₁ - r)) + ε * s) *
          (𝒦 * Real.exp (δ * s) * (𝒞 * Real.exp (-γ * s))) *
          ‖transitionMatrix (fun z ↦ A z - K z * C z) s t₁‖) t₁ (a := 0) (b := r)
      simp only [sub_zero] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [w, u]
      have hexp : Real.exp (-a * (t₁ - r)) *
          (Real.exp (-(γ - (ε + δ)) * (t₁ - τ)) * Real.exp (a * (t₁ - τ))) =
          Real.exp (a * (t₁ - τ - (t₁ - r)) + ε * (t₁ - τ)) *
            (Real.exp (δ * (t₁ - τ)) * Real.exp (-γ * (t₁ - τ))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc K₀ * Real.exp (a * (t₁ - τ - (t₁ - r)) + ε * (t₁ - τ)) *
            (𝒦 * Real.exp (δ * (t₁ - τ)) * (𝒞 * Real.exp (-γ * (t₁ - τ)))) *
            ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ - τ) t₁‖
        _ = K₀ * 𝒦 * 𝒞 * (Real.exp (a * (t₁ - τ - (t₁ - r)) + ε * (t₁ - τ)) *
              (Real.exp (δ * (t₁ - τ)) * Real.exp (-γ * (t₁ - τ)))) *
              ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ - τ) t₁‖ := by ring
        _ = K₀ * 𝒦 * 𝒞 * (Real.exp (-a * (t₁ - r)) *
              (Real.exp (-(γ - (ε + δ)) * (t₁ - τ)) * Real.exp (a * (t₁ - τ)))) *
              ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ - τ) t₁‖ := by rw [← hexp]
        _ = Real.exp (-a * (t₁ - r)) * (K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * (t₁ - τ)) *
              (Real.exp (a * (t₁ - τ)) *
                ‖transitionMatrix (fun z ↦ A z - K z * C z) (t₁ - τ) t₁‖)) := by ring
    dsimp only [u]
    have hcomb : ‖transitionMatrix (fun s ↦ A s - K s * C s) (t₁ - r) t₁‖ ≤
        K₀ * Real.exp (a * r + ε * t₁) +
          Real.exp (-a * (t₁ - r)) * ∫ τ in (0 : ℝ)..r, w τ * u τ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (a * (t₁ - r))).le
    refine hmul.trans_eq ?_
    rw [mul_add, ← mul_assoc _ K₀, mul_comm (Real.exp (a * (t₁ - r))) K₀, mul_assoc K₀,
      ← Real.exp_add, show a * (t₁ - r) + (a * r + ε * t₁) = (a + ε) * t₁ by ring,
      ← mul_assoc (Real.exp (a * (t₁ - r))), ← Real.exp_add,
      show a * (t₁ - r) + -a * (t₁ - r) = 0 by ring, Real.exp_zero, one_mul]
  have hgron := gronwall_continuous_on_Icc (sub_nonneg.mpr ht) (by positivity) hu_cont hw_cont
    (fun r _ ↦ by dsimp only [w]; positivity) hineq (t₁ - t₂)
    (Set.right_mem_Icc.mpr (sub_nonneg.mpr ht))
  have hw_int : ∫ τ in (0 : ℝ)..(t₁ - t₂), w τ ≤ K₀ * 𝒦 * 𝒞 / (γ - (ε + δ)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s ↦ K₀ * 𝒦 * 𝒞 * Real.exp (-(γ - (ε + δ)) * s)) t₁ (a := 0) (b := t₁ - t₂)
    simp only [sub_zero, sub_sub_cancel] at hcomp
    dsimp only [w]; rw [hcomp, intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_exp_decay_le hged ht₂ ht) (by positivity)).trans_eq
      (by ring)
  have hu_t2 : u (t₁ - t₂) = Real.exp (a * t₂) *
      ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖ := by
    simp [u]
  rw [hu_t2] at hgron
  have hmul2 := mul_le_mul_of_nonneg_left
    (hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_int) (by positivity)))
    (Real.exp_pos (-a * t₂)).le
  calc ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖
    _ = Real.exp (-a * t₂) * (Real.exp (a * t₂) *
          ‖transitionMatrix (fun s ↦ A s - K s * C s) t₂ t₁‖) := by
        rw [← mul_assoc, ← Real.exp_add, show -a * t₂ + a * t₂ = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-a * t₂) *
          (K₀ * Real.exp ((a + ε) * t₁) * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ)))) := hmul2
    _ = K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ))) *
          Real.exp (ε * t₁) * Real.exp (a * (t₁ - t₂)) := by
        rw [show a * (t₁ - t₂) = a * t₁ + -a * t₂ by ring, Real.exp_add,
          show (a + ε) * t₁ = ε * t₁ + a * t₁ by ring, Real.exp_add]; ring

end Lemma41Helpers

section Lemma41

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Quantitative preservation of nonuniform bounded growth under output feedback perturbation
$A \mapsto A - KC$ on $[0, +\infty)$ (Lemma 4.1). -/
theorem hasNonuniformBoundedGrowthWith_sub_gain {A : ℝ → Matrix n n ℝ}
    {K : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ} {K₀ a ε 𝒦 𝒞 δ γ : ℝ}
    (hA : IsLocBoundedMeasurable A) (hK : IsLocBoundedMeasurable K)
    (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) :
    HasNonuniformBoundedGrowthWith (fun t ↦ A t - K t * C t)
      (K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ)))) a ε := by
  obtain ⟨hK₀, ha, hε, _⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  rw [hasNonuniformBoundedGrowthWith_iff]
  refine ⟨by positivity, ha, hε, fun t₂ ht₂ t₁ ht₁ ↦ ?_⟩
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact sub_gain_norm_le_of_le hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged ht₁ h12
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact sub_gain_norm_le_of_ge hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged ht₂ h21

/-- Preservation of nonuniform bounded growth under output feedback perturbation $A \mapsto A - KC$
on $[0, +\infty)$ (Lemma 4.1). -/
theorem hasNonuniformBoundedGrowth_sub_gain {A : ℝ → Matrix n n ℝ}
    {K : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ} {K₀ a ε 𝒦 𝒞 δ γ : ℝ}
    (hA : IsLocBoundedMeasurable A) (hK : IsLocBoundedMeasurable K)
    (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) :
    HasNonuniformBoundedGrowth (fun t ↦ A t - K t * C t) :=
  (hasNonuniformBoundedGrowth_iff _).mpr ⟨_, a, ε,
    hasNonuniformBoundedGrowthWith_sub_gain hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged⟩

end Lemma41

section Theorem41Helpers

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self,
    EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv]

private noncomputable def mulVecCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  let E := (EuclideanSpace.equiv m ℝ).toContinuousLinearMap
  let Es := (EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun v ↦ M *ᵥ v, map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M }
    (‖E‖ * ‖M‖ * ‖Es‖) fun v ↦ by
      have h1 : ‖M *ᵥ v‖ ≤ ‖E‖ * ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ v)‖ := by
        conv_lhs => rw [← (EuclideanSpace.equiv m ℝ).apply_symm_apply (M *ᵥ v)]
        exact E.le_opNorm _
      have h2 : ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ v)‖ ≤
          ‖M‖ * ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
        simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
          Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv n ℝ).symm v)
      have h3 : ‖(EuclideanSpace.equiv n ℝ).symm v‖ ≤ ‖Es‖ * ‖v‖ := by
        simpa [Es] using Es.le_opNorm v
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (norm_nonneg _)).trans_eq
        (by ring))

private noncomputable def toEuclCLM (m : Type*) :
    (m → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
  (EuclideanSpace.equiv m ℝ).symm.toContinuousLinearMap

private lemma intervalIntegral_cauchy_schwarz {u w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : IntervalIntegrable (fun s ↦ u s ^ 2) volume a b)
    (hw : IntervalIntegrable (fun s ↦ w s ^ 2) volume a b)
    (huw : IntervalIntegrable (fun s ↦ u s * w s) volume a b) :
    (∫ s in a..b, u s * w s) ^ 2 ≤
      (∫ s in a..b, u s ^ 2) * (∫ s in a..b, w s ^ 2) := by
  let A : ℝ := ∫ s in a..b, u s ^ 2
  let B : ℝ := ∫ s in a..b, u s * w s
  let C : ℝ := ∫ s in a..b, w s ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B + lam ^ 2 * C := fun lam ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (u s - lam * w s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hid : (fun s ↦ (u s - lam * w s) ^ 2) =
        fun s ↦ u s ^ 2 - 2 * lam * (u s * w s) + lam ^ 2 * w s ^ 2 := by
      ext s; ring
    rw [hid, intervalIntegral.integral_add (hu.sub (huw.const_mul (2 * lam)))
      (hw.const_mul (lam ^ 2)), intervalIntegral.integral_sub hu (huw.const_mul (2 * lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB0
      have hopt := hquad ((A + 1) / (2 * B))
      have hsimp : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp; ring
      rw [← hC0, hsimp] at hopt; linarith
    dsimp only [B, C] at hB0 hC0; rw [hB0, ← hC0]; simp
  · have hopt := hquad (B / C)
    have hsimp : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [hsimp, sub_nonneg] at hopt
    exact (div_le_iff₀ hCpos).mp hopt

private lemma integrableOn_obsEnergy_Icc {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ} (hC : IsLocBoundedMeasurable C)
    {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (v : n → ℝ) :
    IntegrableOn
      (fun s ↦ ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2)
      (Set.Icc t (t + σ)) := by
  have hcont_bil : Continuous (fun p : Matrix m n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2) :=
    continuous_pi fun i ↦ by unfold Matrix.mulVec dotProduct; fun_prop
  have hcont_mul_v : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ v) :=
    continuous_pi fun i ↦ by unfold Matrix.mulVec dotProduct; fun_prop
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2)
      (volume.restrict (Set.Icc t (t + σ))) :=
    (((continuous_norm.comp (EuclideanSpace.equiv m ℝ).symm.continuous).comp_aestronglyMeasurable
      (hcont_bil.comp_aestronglyMeasurable
        ((IsLocBoundedMeasurable.aestronglyMeasurable_Icc hC ht).prodMk
          (hcont_mul_v.comp (continuous_transitionMatrix_fst A t)).aestronglyMeasurable))).pow 2)
  obtain ⟨MC, hMC⟩ := hC.2 t (t + σ) ht (by linarith)
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_transitionMatrix_fst A t).continuousOn
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc]) hmeas
    ((max MC 0 * max MΦ 0) ^ 2 * (v ⬝ᵥ v)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ≤
      max MC 0 * max MΦ 0 * ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
    have hmul1 : ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ≤
        ‖C s‖ * ‖(EuclideanSpace.equiv n ℝ).symm (transitionMatrix A s t *ᵥ v)‖ := by
      simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
        Matrix.l2_opNorm_mulVec (C s)
          ((EuclideanSpace.equiv n ℝ).symm (transitionMatrix A s t *ᵥ v))
    have hmul2 : ‖(EuclideanSpace.equiv n ℝ).symm (transitionMatrix A s t *ᵥ v)‖ ≤
        ‖transitionMatrix A s t‖ * ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
      simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
        Matrix.l2_opNorm_mulVec (transitionMatrix A s t) ((EuclideanSpace.equiv n ℝ).symm v)
    refine hmul1.trans ((mul_le_mul_of_nonneg_left hmul2 (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((hMC s hs).trans (le_max_left _ _))
      ((hMΦ s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
  rw [dotProduct_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma obsGramian_quadForm_sqrt_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ}
    {K₀ a ε 𝒦 𝒞 δ γ : ℝ} (hA : IsLocBoundedMeasurable A)
    (hK : IsLocBoundedMeasurable K) (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ) (v : n → ℝ) :
    v ⬝ᵥ (observabilityGramian A C t (t + σ) *ᵥ v) ≤
      (1 + Real.sqrt (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ *
        Real.exp (2 * |a - ε - δ| * σ) / (2 * (γ - (ε + δ))))) ^ 2 *
        (v ⬝ᵥ (observabilityGramian (fun r ↦ A r - K r * C r) C t (t + σ) *ᵥ v)) := by
  obtain ⟨hK₀, _, _, hΦ⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  set Ã : ℝ → Matrix n n ℝ := fun r ↦ A r - K r * C r
  have hÃ : IsLocBoundedMeasurable Ã := hA.sub (hK.mul hC)
  let f : ℝ → EuclideanSpace ℝ m := fun s ↦
    (EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))
  let g : ℝ → EuclideanSpace ℝ m := fun s ↦
    (EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix Ã s t *ᵥ v))
  let h : ℝ → EuclideanSpace ℝ m := fun s ↦ f s - g s
  have hcont_bil : Continuous (fun p : Matrix m n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2) :=
    continuous_pi fun i ↦ by unfold Matrix.mulVec dotProduct; fun_prop
  have hcont_mul_v : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ v) :=
    continuous_pi fun i ↦ by unfold Matrix.mulVec dotProduct; fun_prop
  have hfm_full : AEStronglyMeasurable f (volume.restrict (Set.Icc t (t + σ))) :=
    (EuclideanSpace.equiv m ℝ).symm.continuous.comp_aestronglyMeasurable
      (hcont_bil.comp_aestronglyMeasurable
        ((IsLocBoundedMeasurable.aestronglyMeasurable_Icc hC ht).prodMk
          (hcont_mul_v.comp (continuous_transitionMatrix_fst A t)).aestronglyMeasurable))
  have hgm_full : AEStronglyMeasurable g (volume.restrict (Set.Icc t (t + σ))) :=
    (EuclideanSpace.equiv m ℝ).symm.continuous.comp_aestronglyMeasurable
      (hcont_bil.comp_aestronglyMeasurable
        ((IsLocBoundedMeasurable.aestronglyMeasurable_Icc hC ht).prodMk
          (hcont_mul_v.comp (continuous_transitionMatrix_fst Ã t)).aestronglyMeasurable))
  have hf_int : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Set.Icc t (t + σ)) :=
    integrableOn_obsEnergy_Icc hC ht hσ.le v
  have hg_int : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Set.Icc t (t + σ)) :=
    integrableOn_obsEnergy_Icc hC ht hσ.le v
  have hh_int : IntegrableOn (fun s ↦ ‖h s‖ ^ 2) (Set.Icc t (t + σ)) := by
    refine ((hf_int.const_mul 2).add (hg_int.const_mul 2)).mono'
      ((continuous_norm.comp_aestronglyMeasurable (hfm_full.sub hgm_full)).pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖h s‖ ≤ ‖f s‖ + ‖g s‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (f s), norm_nonneg (g s), sq_nonneg (‖f s‖ - ‖g s‖),
      pow_le_pow_left₀ (norm_nonneg (h s)) htri 2]
  have hgh_int : IntegrableOn (fun s ↦ ‖g s‖ * ‖h s‖) (Set.Icc t (t + σ)) := by
    refine (hg_int.add hh_int).mono'
      ((continuous_norm.comp_aestronglyMeasurable hgm_full).mul
        (continuous_norm.comp_aestronglyMeasurable (hfm_full.sub hgm_full))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖g s‖ - ‖h s‖)]
  let F₂ : ℝ → ℝ := fun s ↦ ‖f s‖ ^ 2
  let G₂ : ℝ → ℝ := fun s ↦ ‖g s‖ ^ 2
  let H₂ : ℝ → ℝ := fun s ↦ ‖h s‖ ^ 2
  let GH : ℝ → ℝ := fun s ↦ ‖g s‖ * ‖h s‖
  have hF_le : ∫ s in t..(t + σ), F₂ s ≤
      (∫ s in t..(t + σ), G₂ s) + 2 * (∫ s in t..(t + σ), GH s) +
        (∫ s in t..(t + σ), H₂ s) := by
    have hpt : ∀ s ∈ Set.Icc t (t + σ), F₂ s ≤ G₂ s + 2 * GH s + H₂ s := fun s _ ↦ by
      have htri : ‖f s‖ ≤ ‖g s‖ + ‖h s‖ := by
        simpa [h, add_sub_cancel] using norm_add_le (g s) (h s)
      dsimp only [F₂, G₂, H₂, GH]
      nlinarith [norm_nonneg (f s), norm_nonneg (g s), norm_nonneg (h s),
        pow_le_pow_left₀ (norm_nonneg (f s)) htri 2]
    have h1 := intervalIntegral.integral_mono_on (by linarith : t ≤ t + σ)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hf_int)
      (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hg_int).add
        (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hgh_int).const_mul 2)
        |>.add ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hh_int)) hpt
    rwa [intervalIntegral.integral_add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hg_int).add
        (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hgh_int).const_mul 2))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hh_int),
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hg_int)
        (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hgh_int).const_mul 2),
      intervalIntegral.integral_const_mul] at h1
  have hcs := intervalIntegral_cauchy_schwarz (by linarith : t ≤ t + σ)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hg_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hh_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hgh_int)
  have hGH_nn : 0 ≤ ∫ s in t..(t + σ), GH s :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGH_le : ∫ s in t..(t + σ), GH s ≤
      Real.sqrt (∫ s in t..(t + σ), G₂ s) * Real.sqrt (∫ s in t..(t + σ), H₂ s) := by
    rw [← Real.sqrt_mul (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  let φ : ℝ := K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) / (2 * (γ - (ε + δ)))
  have hφ_nn : 0 ≤ φ := by positivity
  have hH_le : ∫ s in t..(t + σ), H₂ s ≤ φ * (∫ s in t..(t + σ), G₂ s) := by
    have hpt_H : ∀ s ∈ Set.Icc t (t + σ), H₂ s ≤
        (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
          Real.exp (-2 * (γ - (ε + δ)) * s)) * (∫ q in t..(t + σ), G₂ q) := by
      intro s hs
      have hs0 : 0 ≤ s := ht.trans hs.1
      have hduh := transitionMatrix_sub_eq_sub_integral hA (hK.mul hC) hs0 ht
      have hdiff_mat : transitionMatrix A s t - transitionMatrix Ã s t =
          ∫ p in t..s, transitionMatrix A s p * (K p * C p) * transitionMatrix Ã p t := by
        dsimp only [Ã]; rw [hduh]; abel
      let E_n := (EuclideanSpace.equiv n ℝ).toContinuousLinearMap
      let L : Matrix n n ℝ →L[ℝ] (m → ℝ) := (mulVecCLM (C s)).comp
        (LinearMap.mkContinuous
          ({ toFun := fun M : Matrix n n ℝ ↦ M *ᵥ v,
             map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v,
             map_smul' := fun c M ↦ Matrix.smul_mulVec c M v } :
            Matrix n n ℝ →ₗ[ℝ] (n → ℝ))
          (‖E_n‖ * ‖(EuclideanSpace.equiv n ℝ).symm v‖) fun M ↦ by
            have h1 : ‖M *ᵥ v‖ ≤ ‖E_n‖ * ‖(EuclideanSpace.equiv n ℝ).symm (M *ᵥ v)‖ := by
              conv_lhs => rw [← (EuclideanSpace.equiv n ℝ).apply_symm_apply (M *ᵥ v)]
              exact E_n.le_opNorm _
            have h2 : ‖(EuclideanSpace.equiv n ℝ).symm (M *ᵥ v)‖ ≤
                ‖M‖ * ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
              simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
                Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv n ℝ).symm v)
            exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring)))
      have hmat : IntegrableOn (fun p ↦ transitionMatrix A s p * (K p * C p) *
          transitionMatrix Ã p t) (Set.Icc t s) :=
        (((IsLocBoundedMeasurable.of_continuous
          (continuous_transitionMatrix_snd A s)).mul (hK.mul hC)).mul
          (IsLocBoundedMeasurable.of_continuous
            (continuous_transitionMatrix_fst Ã t))).integrableOn_Icc ht hs.1
      have hvec : C s *ᵥ (transitionMatrix A s t *ᵥ v) - C s *ᵥ (transitionMatrix Ã s t *ᵥ v) =
          ∫ p in t..s, C s *ᵥ (transitionMatrix A s p *ᵥ (K p *ᵥ (C p *ᵥ
            (transitionMatrix Ã p t *ᵥ v)))) := by
        rw [← Matrix.mulVec_sub, ← Matrix.sub_mulVec, hdiff_mat]
        have hcomm := L.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hmat)
        refine hcomm.symm.trans (intervalIntegral.integral_congr fun p _ ↦ ?_)
        simp only [L, ContinuousLinearMap.comp_apply, mulVecCLM, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hsub_int : IntegrableOn (fun p ↦ C s *ᵥ (transitionMatrix A s p *ᵥ (K p *ᵥ (C p *ᵥ
          (transitionMatrix Ã p t *ᵥ v))))) (Set.Icc t s) := by
        simpa only [IntegrableOn, Function.comp_def, L, ContinuousLinearMap.comp_apply,
          mulVecCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVec_mulVec, Matrix.mul_assoc] using L.integrable_comp hmat
      have hg_norm_sub : IntegrableOn (fun p ↦ ‖g p‖) (Set.Icc t s) := by
        have hg_sub2 := hg_int.mono_set (Set.Icc_subset_Icc_right hs.2)
        refine (hg_sub2.add (integrableOn_const (C := (1 : ℝ))
          (hs := by simp [Real.volume_Icc]))).mono'
          (continuous_norm.comp_aestronglyMeasurable
            (hgm_full.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hs.2) le_rfl)))
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with p _
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        nlinarith [sq_nonneg (‖g p‖ - 1)]
      obtain ⟨MK, hMK⟩ := hK.2 t s ht hs.1
      obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuous_transitionMatrix_snd A s).continuousOn
      let B₀ : ℝ := max MΦ 0 * max MK 0
      have hB₀ : 0 ≤ B₀ := by positivity
      have hu_bnd : ∀ p ∈ Set.Icc t s, ‖transitionMatrix A s p‖ * ‖K p‖ ≤ B₀ := fun p hp ↦
        mul_le_mul ((hMΦ p hp).trans (le_max_left _ _)) ((hMK p hp).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      have hu_meas : AEStronglyMeasurable (fun p ↦ ‖transitionMatrix A s p‖ * ‖K p‖)
          (volume.restrict (Set.Icc t s)) :=
        (continuous_norm.comp (continuous_transitionMatrix_snd A s)).aestronglyMeasurable.mul
          (continuous_norm.comp_aestronglyMeasurable (hK.aestronglyMeasurable_Icc ht))
      have hh_norm : ‖h s‖ ≤ ‖C s‖ * ∫ p in t..s, (‖transitionMatrix A s p‖ * ‖K p‖) * ‖g p‖ := by
        have heq_h : h s = (toEuclCLM m)
            (C s *ᵥ (transitionMatrix A s t *ᵥ v) - C s *ᵥ (transitionMatrix Ã s t *ᵥ v)) := rfl
        rw [heq_h, hvec,
          ← (toEuclCLM m).intervalIntegral_comp_comm
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hsub_int),
          ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
          (intervalIntegral.integral_mono_on hs.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              ((toEuclCLM m).integrable_comp hsub_int).norm)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              ((hg_norm_sub.const_mul (‖C s‖ * B₀)).mono'
                ((hu_meas.mul (continuous_norm.comp_aestronglyMeasurable
                  (hgm_full.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hs.2)
                    le_rfl)))).const_mul ‖C s‖) ?_)) fun p hp ↦ ?_)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))]
          have h1 := mul_le_mul_of_nonneg_right (hu_bnd p hp) (norm_nonneg (g p))
          nlinarith [norm_nonneg (C s)]
        · have h1 : ‖(toEuclCLM m) (C s *ᵥ (transitionMatrix A s p *ᵥ (K p *ᵥ (C p *ᵥ
              (transitionMatrix Ã p t *ᵥ v)))))‖ ≤
              ‖C s‖ * ‖(EuclideanSpace.equiv n ℝ).symm (transitionMatrix A s p *ᵥ (K p *ᵥ
                (C p *ᵥ (transitionMatrix Ã p t *ᵥ v))))‖ := by
            dsimp only [toEuclCLM]
            exact Matrix.l2_opNorm_mulVec (C s) ((EuclideanSpace.equiv n ℝ).symm
              (transitionMatrix A s p *ᵥ (K p *ᵥ (C p *ᵥ (transitionMatrix Ã p t *ᵥ v)))))
          have h2 : ‖(EuclideanSpace.equiv n ℝ).symm (transitionMatrix A s p *ᵥ (K p *ᵥ
              (C p *ᵥ (transitionMatrix Ã p t *ᵥ v))))‖ ≤
              ‖transitionMatrix A s p‖ * ‖(EuclideanSpace.equiv n ℝ).symm (K p *ᵥ
                (C p *ᵥ (transitionMatrix Ã p t *ᵥ v)))‖ := by
            simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
              Matrix.l2_opNorm_mulVec (transitionMatrix A s p) ((EuclideanSpace.equiv n ℝ).symm
                (K p *ᵥ (C p *ᵥ (transitionMatrix Ã p t *ᵥ v))))
          have h3 : ‖(EuclideanSpace.equiv n ℝ).symm (K p *ᵥ
              (C p *ᵥ (transitionMatrix Ã p t *ᵥ v)))‖ ≤ ‖K p‖ * ‖g p‖ := by
            simpa only [g, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
              Matrix.l2_opNorm_mulVec (K p) (g p)
          exact h1.trans ((mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (norm_nonneg _)).trans_eq
            (by ring))
      have hcs_p := intervalIntegral_cauchy_schwarz hs.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (IntegrableOn.of_bound (by simp [Real.volume_Icc]) (hu_meas.pow 2) (B₀ ^ 2) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hu_bnd p hp) 2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hg_int.mono_set (Set.Icc_subset_Icc_right hs.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          ((hg_norm_sub.const_mul B₀).mono' (hu_meas.mul (continuous_norm.comp_aestronglyMeasurable
            (hgm_full.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hs.2)
              le_rfl)))) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hu_bnd p hp) (norm_nonneg _))))
      have hG_sub : ∫ p in t..s, G₂ p ≤ ∫ q in t..(t + σ), G₂ q :=
        intervalIntegral.integral_mono_interval (le_rfl : t ≤ t) hs.1 hs.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hg_int)
      have hKΦ_int : ∫ p in t..s, (‖transitionMatrix A s p‖ * ‖K p‖) ^ 2 ≤
          K₀ ^ 2 * 𝒦 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) * Real.exp (2 * (ε + δ) * s) := by
        have hpt_p : ∀ p ∈ Set.Icc t s, (‖transitionMatrix A s p‖ * ‖K p‖) ^ 2 ≤
            K₀ ^ 2 * 𝒦 ^ 2 * Real.exp (2 * |a - ε - δ| * σ) * Real.exp (2 * (ε + δ) * s) := by
          intro p hp
          have hp0 : 0 ≤ p := ht.trans hp.1
          have hΦp : ‖transitionMatrix A s p‖ ≤ K₀ * Real.exp (a * (s - p) + ε * p) :=
            (hΦ s hs0 p hp0).trans_eq (by
              rw [abs_of_nonneg (sub_nonneg.mpr hp.2), mul_assoc, ← Real.exp_add]; congr 2; ring)
          have hKp : ‖K p‖ ≤ 𝒦 * Real.exp (δ * p) := hKbnd p hp0
          have hmul_p : ‖transitionMatrix A s p‖ * ‖K p‖ ≤
              K₀ * 𝒦 * Real.exp (a * (s - p) + (ε + δ) * p) :=
            (mul_le_mul hΦp hKp (norm_nonneg _) (by positivity)).trans_eq (by
              rw [mul_assoc K₀, mul_left_comm (Real.exp _) 𝒦, ← mul_assoc K₀, ← Real.exp_add]
              congr 2; ring)
          refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmul_p 2).trans ?_
          rw [mul_pow, ← Real.exp_nat_mul]
          have hexp_le : (2 : ℕ) * (a * (s - p) + (ε + δ) * p) ≤
              2 * |a - ε - δ| * σ + 2 * (ε + δ) * s := by
            have hdiff : (2 : ℕ) * (a * (s - p) + (ε + δ) * p) -
                2 * (ε + δ) * s = 2 * (a - ε - δ) * (s - p) := by push_cast; ring
            have habs1 : (a - ε - δ) * (s - p) ≤ |a - ε - δ| * σ :=
              (le_abs_self _).trans (by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2)]
                exact mul_le_mul_of_nonneg_left (by linarith [hp.1, hs.2]) (abs_nonneg _))
            linarith
          refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
            (by positivity)).trans_eq ?_
          rw [Real.exp_add]; ring
        have hconst := intervalIntegral.integral_mono_on hs.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (IntegrableOn.of_bound (by simp [Real.volume_Icc]) (hu_meas.pow 2) (B₀ ^ 2) (by
              filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
              change ‖(‖transitionMatrix A s p‖ * ‖K p‖) ^ 2‖ ≤ B₀ ^ 2
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hu_bnd p hp) 2)))
          intervalIntegrable_const hpt_p
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hconst
        exact hconst.trans ((mul_le_mul_of_nonneg_right (show s - t ≤ σ by linarith [hs.2])
          (by positivity)).trans_eq (by ring))
      have hC_sq : ‖C s‖ ^ 2 ≤ 𝒞 ^ 2 * Real.exp (-2 * γ * s) :=
        (pow_le_pow_left₀ (norm_nonneg _) (hCbnd s hs0) 2).trans_eq (by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
      have hG_nn : 0 ≤ ∫ q in t..(t + σ), G₂ q :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hint_nn : 0 ≤ ∫ p in t..s, (‖transitionMatrix A s p‖ * ‖K p‖) ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
      have hprod_le : (∫ p in t..s, (‖transitionMatrix A s p‖ * ‖K p‖) * ‖g p‖) ^ 2 ≤
          (K₀ ^ 2 * 𝒦 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) * Real.exp (2 * (ε + δ) * s)) *
            (∫ q in t..(t + σ), G₂ q) :=
        hcs_p.trans (mul_le_mul hKΦ_int hG_sub
          (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _) (by positivity))
      dsimp only [H₂]
      refine (pow_le_pow_left₀ (norm_nonneg _) hh_norm 2).trans ?_
      rw [mul_pow]
      refine (mul_le_mul hC_sq hprod_le (sq_nonneg _) (by positivity)).trans_eq ?_
      calc (𝒞 ^ 2 * Real.exp (-2 * γ * s)) *
            ((K₀ ^ 2 * 𝒦 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) * Real.exp (2 * (ε + δ) * s)) *
              (∫ q in t..(t + σ), G₂ q))
        _ = (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
              (Real.exp (-2 * γ * s) * Real.exp (2 * (ε + δ) * s))) *
              (∫ q in t..(t + σ), G₂ q) := by ring
        _ = (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
              Real.exp (-2 * (γ - (ε + δ)) * s)) * (∫ q in t..(t + σ), G₂ q) := by
            rw [← Real.exp_add]; congr 3; ring
    have hmono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + σ)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hh_int)
      (g := fun s ↦ (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
        (∫ q in t..(t + σ), G₂ q)) * Real.exp (-2 * (γ - (ε + δ)) * s))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
          (∫ q in t..(t + σ), G₂ q))).intervalIntegrable t (t + σ))
      (fun s hs ↦ (hpt_H s hs).trans_eq (by ring))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hdec := integral_exp_decay_le (show 0 < 2 * (γ - (ε + δ)) by linarith) ht
      (by linarith : t ≤ t + σ)
    have hG_nn : 0 ≤ ∫ q in t..(t + σ), G₂ q :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    dsimp only [φ]
    calc ∫ s in t..(t + σ), H₂ s
      _ ≤ (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
            (∫ q in t..(t + σ), G₂ q)) *
            ∫ s in t..(t + σ), Real.exp (-(2 * (γ - (ε + δ))) * s) := by
          simpa only [neg_mul] using hmono
      _ ≤ (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) *
            (∫ q in t..(t + σ), G₂ q)) * (1 / (2 * (γ - (ε + δ)))) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * σ * Real.exp (2 * |a - ε - δ| * σ) /
            (2 * (γ - (ε + δ)))) * (∫ s in t..(t + σ), G₂ s) := by ring
  let G : ℝ := ∫ s in t..(t + σ), G₂ s
  let H : ℝ := ∫ s in t..(t + σ), H₂ s
  have hG_nn : 0 ≤ G := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hH_nn : 0 ≤ H := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hsqrtH : Real.sqrt H ≤ Real.sqrt φ * Real.sqrt G := by
    rw [← Real.sqrt_mul hφ_nn]; exact Real.sqrt_le_sqrt hH_le
  rw [dotProduct_observabilityGramian_mulVec hA hC ht (by linarith) v,
    dotProduct_observabilityGramian_mulVec hÃ hC ht (by linarith) v]
  calc ∫ s in t..(t + σ), F₂ s
    _ ≤ G + 2 * Real.sqrt G * Real.sqrt H + H := by
        linarith [mul_le_mul_of_nonneg_left hGH_le (zero_le_two : (0 : ℝ) ≤ 2)]
    _ ≤ G + 2 * Real.sqrt G * (Real.sqrt φ * Real.sqrt G) + φ * G := by
        nlinarith [Real.sqrt_nonneg G]
    _ = (1 + Real.sqrt φ) ^ 2 * G := by
        have hsqG : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG_nn
        have hsqφ : Real.sqrt φ * Real.sqrt φ = φ := Real.mul_self_sqrt hφ_nn
        calc G + 2 * Real.sqrt G * (Real.sqrt φ * Real.sqrt G) + φ * G
          _ = G + 2 * Real.sqrt φ * (Real.sqrt G * Real.sqrt G) + φ * G := by ring
          _ = (1 + 2 * Real.sqrt φ + Real.sqrt φ * Real.sqrt φ) * G := by rw [hsqG, hsqφ]; ring
          _ = (1 + Real.sqrt φ) ^ 2 * G := by ring

private lemma isNUCO_outputFeedback_forward {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ}
    {K₀ a ε 𝒦 𝒞 δ γ : ℝ} (hA : IsLocBoundedMeasurable A)
    (hK : IsLocBoundedMeasurable K) (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) (hobs : IsNUCO A C) :
    IsNUCO (fun t ↦ A t - K t * C t) C := by
  obtain ⟨hK₀, _, _, _⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  set Ã : ℝ → Matrix n n ℝ := fun t ↦ A t - K t * C t
  have hÃ : IsLocBoundedMeasurable Ã := hA.sub (hK.mul hC)
  let K₀' : ℝ := K₀ * Real.exp (K₀ * 𝒦 * 𝒞 / (γ - (ε + δ)))
  have hN' : HasNonuniformBoundedGrowthWith Ã K₀' a ε :=
    hasNonuniformBoundedGrowthWith_sub_gain hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged
  have hKneg : IsLocBoundedMeasurable (fun z ↦ -K z) := hK.neg
  have hKneg_bnd : ∀ z : ℝ, 0 ≤ z → ‖-K z‖ ≤ 𝒦 * Real.exp (δ * z) := fun z hz ↦ by
    rw [norm_neg]; exact hKbnd z hz
  have hA_eq : A = fun r ↦ Ã r - (-K r) * C r := by ext r i j; simp [Ã]
  obtain ⟨ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hhall⟩ := (isNUCO_iff A C).mp hobs
  let c₁ : ℝ → ℝ := fun s ↦ (1 + Real.sqrt (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * s *
    Real.exp (2 * |a - ε - δ| * s) / (2 * (γ - (ε + δ))))) ^ 2
  let c₂ : ℝ → ℝ := fun s ↦ (1 + Real.sqrt (K₀' ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * s *
    Real.exp (2 * |a - ε - δ| * s) / (2 * (γ - (ε + δ))))) ^ 2
  have hc₁_pos : ∀ s : ℝ, 0 ≤ s → 0 < c₁ s := fun s _ ↦ by
    dsimp only [c₁]; positivity [Real.sqrt_nonneg (K₀ ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * s *
      Real.exp (2 * |a - ε - δ| * s) / (2 * (γ - (ε + δ))))]
  have hc₂_pos : ∀ s : ℝ, 0 ≤ s → 0 < c₂ s := fun s _ ↦ by
    dsimp only [c₂]; positivity [Real.sqrt_nonneg (K₀' ^ 2 * 𝒦 ^ 2 * 𝒞 ^ 2 * s *
      Real.exp (2 * |a - ε - δ| * s) / (2 * (γ - (ε + δ))))]
  rw [isNUCO_iff]
  refine ⟨ν₀, ν₁, hν₀, hν₁, fun s ↦ ϑ₀ s / c₁ s, fun s ↦ c₂ s * ϑ₁ s,
    fun s hs ↦ div_pos (hϑ₀ s hs) (hc₁_pos s hs),
    fun s hs ↦ mul_pos (hc₂_pos s hs) (hϑ₁ s hs), fun t ht ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, hbnd⟩ := hhall t ht
  refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := hσ₀.trans_le hσ
  obtain ⟨hlo, hhi⟩ := hbnd σ hσ
  refine ⟨(smul_one_le_observabilityGramian_iff Ã C t (t + σ) _).mpr fun v ↦ ?_,
    (observabilityGramian_le_smul_one_iff Ã C t (t + σ) _).mpr fun v ↦ ?_⟩
  · have h1 := (smul_one_le_observabilityGramian_iff A C t (t + σ) _).mp hlo v
    have h2 := obsGramian_quadForm_sqrt_le hA hK hC hN hKbnd hCbnd hged ht hσ_pos v
    have hc1 := hc₁_pos σ hσ_pos.le
    calc ϑ₀ σ / c₁ σ * Real.exp (-2 * ν₀ * t) * (v ⬝ᵥ v)
      _ = (ϑ₀ σ * Real.exp (-2 * ν₀ * t) * (v ⬝ᵥ v)) / c₁ σ := by ring
      _ ≤ (c₁ σ * (v ⬝ᵥ (observabilityGramian Ã C t (t + σ) *ᵥ v))) / c₁ σ :=
          div_le_div_of_nonneg_right (h1.trans h2) hc1.le
      _ = v ⬝ᵥ (observabilityGramian Ã C t (t + σ) *ᵥ v) :=
          mul_div_cancel_left₀ _ hc1.ne'
  · have h1 := obsGramian_quadForm_sqrt_le hÃ hKneg hC hN' hKneg_bnd hCbnd hged ht hσ_pos v
    rw [← hA_eq] at h1
    have h2 := (observabilityGramian_le_smul_one_iff A C t (t + σ) _).mp hhi v
    have hc2 := hc₂_pos σ hσ_pos.le
    calc v ⬝ᵥ (observabilityGramian Ã C t (t + σ) *ᵥ v)
      _ ≤ c₂ σ * (v ⬝ᵥ (observabilityGramian A C t (t + σ) *ᵥ v)) := h1
      _ ≤ c₂ σ * (ϑ₁ σ * Real.exp (2 * ν₁ * t) * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left h2 hc2.le
      _ = c₂ σ * ϑ₁ σ * Real.exp (2 * ν₁ * t) * (v ⬝ᵥ v) := by ring

end Theorem41Helpers

section Theorem41

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- General preservation of nonuniform complete observability under output feedback
$A \mapsto A - KC$ on $[0, +\infty)$, valid for all $a \in \mathbb{R}$ without requiring
$-a + \varepsilon + \delta > 0$. -/
theorem isNUCO_iff_outputFeedback_of_nubg {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ}
    {C : ℝ → Matrix m n ℝ} {K₀ a ε 𝒦 𝒞 δ γ : ℝ}
    (hA : IsLocBoundedMeasurable A) (hK : IsLocBoundedMeasurable K)
    (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) :
    IsNUCO A C ↔ IsNUCO (fun t ↦ A t - K t * C t) C := by
  refine ⟨isNUCO_outputFeedback_forward hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged, fun hobs ↦ ?_⟩
  set Ã : ℝ → Matrix n n ℝ := fun t ↦ A t - K t * C t
  have hÃ : IsLocBoundedMeasurable Ã := hA.sub (hK.mul hC)
  have hN' := hasNonuniformBoundedGrowthWith_sub_gain hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged
  have hA_eq : A = fun r ↦ Ã r - (-K r) * C r := by ext r i j; simp [Ã]
  rw [hA_eq]
  exact isNUCO_outputFeedback_forward hÃ hK.neg hC hN' h𝒦 h𝒞
    (fun z hz ↦ by rw [norm_neg]; exact hKbnd z hz) hCbnd hged hobs

/-- Preservation of nonuniform complete observability under output feedback $A \mapsto A - KC$
on $[0, +\infty)$ (Theorem 4.1). -/
theorem theorem_observableconK {A : ℝ → Matrix n n ℝ} {K : ℝ → Matrix n m ℝ}
    {C : ℝ → Matrix m n ℝ} {K₀ a ε 𝒦 𝒞 δ γ : ℝ}
    (hA : IsLocBoundedMeasurable A) (hK : IsLocBoundedMeasurable K)
    (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (h𝒦 : 0 ≤ 𝒦) (h𝒞 : 0 ≤ 𝒞)
    (hKbnd : ∀ z : ℝ, 0 ≤ z → ‖K z‖ ≤ 𝒦 * Real.exp (δ * z))
    (hCbnd : ∀ z : ℝ, 0 ≤ z → ‖C z‖ ≤ 𝒞 * Real.exp (-γ * z))
    (hged : 0 < γ - (ε + δ)) (_haed : 0 < -a + ε + δ) :
    IsNUCO A C ↔ IsNUCO (fun t ↦ A t - K t * C t) C :=
  isNUCO_iff_outputFeedback_of_nubg hA hK hC hN h𝒦 h𝒞 hKbnd hCbnd hged

end Theorem41

section Section5Detectability

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Every uniformly exponentially stable linear system is uniformly exponentially detectable
(witnessed by the zero observer gain $P(t) = 0$). -/
theorem IsUniformlyExpStable.isUniformlyExpDetectable [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ} (hstab : IsUniformlyExpStable A) :
    IsUniformlyExpDetectable A C := by
  rw [isUniformlyExpDetectable_iff]
  refine ⟨fun _ ↦ 0, isLocBoundedMeasurable_const 0, ⟨0, fun _ _ ↦ by simp⟩, ?_⟩
  simpa using hstab

/-- Observer estimation error decay (`\eqref{SistError}`, Definition 5.1): if $x$ solves
$\dot{x} = A x + f$, $y = C x$ and $\hat{x}$ solves $\dot{\hat{x}} = A \hat{x} + f +
P (y - C \hat{x})$ in Carathéodory integral form on $[t_0, +\infty)$, then $e := x - \hat{x}$
satisfies $e(t) = \Phi_{A - PC}(t, t_0) e(t_0)$ and decays uniformly exponentially when $(A - PC)$
is uniformly exponentially stable. -/
theorem observer_error_decay_of_expStable [Fintype m] [DecidableEq m] {A : ℝ → Matrix n n ℝ}
    {P : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ} {f : ℝ → n → ℝ}
    (hA : IsLocBoundedMeasurable A) (hP : IsLocBoundedMeasurable P)
    (hC : IsLocBoundedMeasurable C)
    (hstab : IsUniformlyExpStable (fun t ↦ A t - P t * C t))
    {x xhat : ℝ → n → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hx_cont : ∀ T : ℝ, t₀ ≤ T → ContinuousOn x (Set.Icc t₀ T))
    (hxhat_cont : ∀ T : ℝ, t₀ ≤ T → ContinuousOn xhat (Set.Icc t₀ T))
    (hf_int : ∀ T : ℝ, t₀ ≤ T → IntegrableOn f (Set.Icc t₀ T))
    (hx_sol : ∀ t : ℝ, t₀ ≤ t → x t = x t₀ + ∫ s in t₀..t, (A s *ᵥ x s + f s))
    (hxhat_sol : ∀ t : ℝ, t₀ ≤ t →
      xhat t = xhat t₀ + ∫ s in t₀..t,
        (A s *ᵥ xhat s + f s + P s *ᵥ (C s *ᵥ x s - C s *ᵥ xhat s))) :
    ∃ K₀ α : ℝ, 0 < K₀ ∧ 0 < α ∧ ∀ t : ℝ, t₀ ≤ t →
      ‖(EuclideanSpace.equiv n ℝ).symm (x t - xhat t)‖ ≤
        K₀ * Real.exp (-α * (t - t₀)) * ‖(EuclideanSpace.equiv n ℝ).symm (x t₀ - xhat t₀)‖ := by
  obtain ⟨K₀, α, hK₀, hα, hbnd⟩ := (isUniformlyExpStable_iff _).mp hstab
  set Ã : ℝ → Matrix n n ℝ := fun s ↦ A s - P s * C s
  have hÃ : IsLocBoundedMeasurable Ã := hA.sub (hP.mul hC)
  let e : ℝ → n → ℝ := fun t ↦ x t - xhat t
  have he_eq : ∀ t : ℝ, t₀ ≤ t → e t = transitionMatrix Ã t t₀ *ᵥ e t₀ := by
    intro t ht
    refine eq_transitionMatrix_mulVec_of_integral hÃ ht₀ ht (Set.left_mem_Icc.mpr ht)
      ((hx_cont t ht).sub (hxhat_cont t ht)) (fun s hs ↦ ?_) t (Set.right_mem_Icc.mpr ht)
    have hs0 : t₀ ≤ s := hs.1
    have hmul_int : ∀ {M : ℝ → Matrix n n ℝ} {y : ℝ → n → ℝ},
        IsLocBoundedMeasurable M → ContinuousOn y (Set.Icc t₀ s) →
        IntegrableOn (fun r ↦ M r *ᵥ y r) (Set.Icc t₀ s) := by
      intro M y hM hy
      obtain ⟨CM, hCM⟩ := hM.2 t₀ s ht₀ hs0
      obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
      let E := (EuclideanSpace.equiv n ℝ).toContinuousLinearMap
      let Es := (EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap
      have hcont_bil : Continuous (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2) :=
        continuous_pi fun i ↦ by unfold Matrix.mulVec dotProduct; fun_prop
      refine IntegrableOn.of_bound (by simp [Real.volume_Icc])
        (hcont_bil.comp_aestronglyMeasurable
          ((IsLocBoundedMeasurable.aestronglyMeasurable_Icc hM ht₀).prodMk
            (hy.aestronglyMeasurable measurableSet_Icc)))
        (‖E‖ * (max CM 0 * (‖Es‖ * max Cy 0))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have h1 : ‖M r *ᵥ y r‖ ≤ ‖E‖ * ‖(EuclideanSpace.equiv n ℝ).symm (M r *ᵥ y r)‖ := by
        conv_lhs => rw [← (EuclideanSpace.equiv n ℝ).apply_symm_apply (M r *ᵥ y r)]
        exact E.le_opNorm _
      have h2 : ‖(EuclideanSpace.equiv n ℝ).symm (M r *ᵥ y r)‖ ≤
          ‖M r‖ * ‖(EuclideanSpace.equiv n ℝ).symm (y r)‖ := by
        simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
          Matrix.l2_opNorm_mulVec (M r) ((EuclideanSpace.equiv n ℝ).symm (y r))
      have h3 : ‖(EuclideanSpace.equiv n ℝ).symm (y r)‖ ≤ ‖Es‖ * ‖y r‖ := by
        simpa [Es] using Es.le_opNorm (y r)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul ((hCM r hr).trans (le_max_left _ _))
          (h3.trans (mul_le_mul_of_nonneg_left ((hCy r hr).trans (le_max_left _ _))
            (norm_nonneg _))) (norm_nonneg _) (le_max_right _ _))) (norm_nonneg _))
    have hAx : IntegrableOn (fun r ↦ A r *ᵥ x r) (Set.Icc t₀ s) :=
      hmul_int hA (hx_cont s hs0)
    have hAxh : IntegrableOn (fun r ↦ A r *ᵥ xhat r) (Set.Icc t₀ s) :=
      hmul_int hA (hxhat_cont s hs0)
    have hPCe : IntegrableOn (fun r ↦ P r *ᵥ (C r *ᵥ x r - C r *ᵥ xhat r)) (Set.Icc t₀ s) := by
      have heq : (fun r ↦ P r *ᵥ (C r *ᵥ x r - C r *ᵥ xhat r)) =
          fun r ↦ (P r * C r) *ᵥ (x r - xhat r) := by
        ext r i; simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      rw [heq]
      exact hmul_int (hP.mul hC) ((hx_cont s hs0).sub (hxhat_cont s hs0))
    have hint_sub : (∫ r in t₀..s, (A r *ᵥ x r + f r)) -
        (∫ r in t₀..s, (A r *ᵥ xhat r + f r + P r *ᵥ (C r *ᵥ x r - C r *ᵥ xhat r))) =
        ∫ r in t₀..s, Ã r *ᵥ e r := by
      have hsub := intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr (hAx.add (hf_int s hs0)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr
          ((hAxh.add (hf_int s hs0)).add hPCe))
      refine hsub.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
      dsimp only [Pi.add_apply, Ã, e]
      have hterm : P r *ᵥ (C r *ᵥ x r - C r *ᵥ xhat r) =
          (P r * C r) *ᵥ (x r - xhat r) := by
        rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      rw [hterm, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    calc e s
      _ = (x t₀ + ∫ r in t₀..s, (A r *ᵥ x r + f r)) -
            (xhat t₀ + ∫ r in t₀..s,
              (A r *ᵥ xhat r + f r + P r *ᵥ (C r *ᵥ x r - C r *ᵥ xhat r))) := by
          dsimp only [e]; rw [hx_sol s hs0, hxhat_sol s hs0]
      _ = e t₀ + ((∫ r in t₀..s, (A r *ᵥ x r + f r)) -
            (∫ r in t₀..s,
              (A r *ᵥ xhat r + f r + P r *ᵥ (C r *ᵥ x r - C r *ᵥ xhat r)))) := by
          dsimp only [e]; abel
      _ = e t₀ + ∫ r in t₀..s, Ã r *ᵥ e r := by rw [hint_sub]
  refine ⟨K₀, α, hK₀, hα, fun t ht ↦ ?_⟩
  rw [show x t - xhat t = e t from rfl, he_eq t ht]
  have hmul : ‖(EuclideanSpace.equiv n ℝ).symm (transitionMatrix Ã t t₀ *ᵥ e t₀)‖ ≤
      ‖transitionMatrix Ã t t₀‖ * ‖(EuclideanSpace.equiv n ℝ).symm (e t₀)‖ := by
    simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
      Matrix.l2_opNorm_mulVec (transitionMatrix Ã t t₀) ((EuclideanSpace.equiv n ℝ).symm (e t₀))
  exact hmul.trans (mul_le_mul_of_nonneg_right (hbnd t t₀ ht₀ ht) (norm_nonneg _))

/-- Preservation of nonuniform complete observability under uniformly bounded observer
injection $A \mapsto A - PC$ when $A$ has nonuniform bounded growth with exponent $\varepsilon$
and $\|C(t)\| \le \mathcal{C} e^{-\gamma t}$ with $\gamma > \varepsilon$. -/
theorem isNUCO_iff_observerGain_of_nubg [Fintype m] [DecidableEq m] {A : ℝ → Matrix n n ℝ}
    {P : ℝ → Matrix n m ℝ} {C : ℝ → Matrix m n ℝ} {K₀ a ε M_P 𝒞 γ : ℝ}
    (hA : IsLocBoundedMeasurable A) (hP : IsLocBoundedMeasurable P)
    (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (hMP : 0 ≤ M_P) (h𝒞 : 0 ≤ 𝒞)
    (hPbnd : ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ M_P)
    (hCbnd : ∀ t : ℝ, 0 ≤ t → ‖C t‖ ≤ 𝒞 * Real.exp (-γ * t))
    (hγε : ε < γ) :
    IsNUCO A C ↔ IsNUCO (fun t ↦ A t - P t * C t) C := by
  let δ : ℝ := (γ - ε) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hged : 0 < γ - (ε + δ) := by dsimp only [δ]; linarith
  refine isNUCO_iff_outputFeedback_of_nubg hA hP hC hN hMP h𝒞 (fun z hz ↦ ?_) hCbnd hged
  exact (hPbnd z hz).trans (le_mul_of_one_le_right hMP (Real.one_le_exp (by positivity)))

end Section5Detectability

end Papers.arxiv_2410_04656
