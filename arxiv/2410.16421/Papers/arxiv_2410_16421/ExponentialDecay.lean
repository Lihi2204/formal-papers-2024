/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16421.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentially Decaying Perturbations of Scalar Linear ODEs

Characterisation of exponential decay of solutions of $x'(t) = -\alpha x(t) + f(t)$ ($\alpha > 0$)
on $[0, \infty)$ via convergence and exponential decay of the tail integral
$L - \int_0^t f(s)\,ds$.

## Main declarations

- `Papers.«arxiv-2410.16421».exponential_decay_equiv`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- Section 3.2 Theorem (`main.tex`, lines 372–384, `\eqref{eq.xalpha}`): `exponential_decay_equiv`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_16421

private noncomputable def zeroExtExp {E : Type*} (f : ℝ → E) (t : ℝ) : E :=
  f (max t 0)

private lemma continuous_zeroExtExp {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) : Continuous (zeroExtExp f) :=
  hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

/-- For $\alpha > 0$, a continuous forcing $f$ on $[0, \infty)$, and a solution $x$ of
$x'(t) = -\alpha x(t) + f(t)$ on $[0, \infty)$, the improper integral $\int_0^t f(s)\,ds$ converges
to a finite limit $L$ with exponentially decaying tail $|L - \int_0^t f(s)\,ds| \le C e^{-\eta t}$
if and only if $|x(t)| \le K e^{-\beta t}$ for all $t \ge 0$ and some $\beta, K > 0$. -/
theorem exponential_decay_equiv {α : ℝ} (hα : 0 < α) {f x : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hx : IsScalarSol α f x) :
    (∃ L : ℝ, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 L) ∧
      ∃ C > 0, ∃ η > 0, ∀ t ≥ 0, |L - ∫ s in (0 : ℝ)..t, f s| ≤ C * Real.exp (-η * t)) ↔
    (∃ β > 0, ∃ K > 0, ∀ t ≥ 0, |x t| ≤ K * Real.exp (-β * t)) := by
  constructor
  · rintro ⟨L, _, C, hC, η, hη, hF_bound⟩
    let F : ℝ → ℝ := fun s ↦ L - ∫ u in (0 : ℝ)..s, f u
    let f₀ : ℝ → ℝ := zeroExtExp f
    have hf₀ : Continuous f₀ := continuous_zeroExtExp hf
    let F₀ : ℝ → ℝ := fun s ↦ L - ∫ u in (0 : ℝ)..s, f₀ u
    have hF₀_eq : ∀ s ≥ 0, F₀ s = F s := fun s hs ↦ by
      dsimp only [F₀, F]
      congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs] at hu
      simp [f₀, zeroExtExp, max_eq_left hu.1]
    have hF₀_deriv : ∀ s : ℝ, HasDerivAt F₀ (-f₀ s) s := fun s ↦
      ((hf₀.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub L).congr_deriv (by ring)
    have hvoc_ibp : ∀ t ≥ 0, x t = (x 0 + L) * Real.exp (-α * t) - F t +
        α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s := by
      intro t ht
      have hderiv_prod : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ Real.exp (α * r) * F₀ r)
            (α * Real.exp (α * s) * F₀ s - Real.exp (α * s) * f₀ s) s := by
        intro s _
        have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul α)
        refine (de.mul (hF₀_deriv s)).congr_deriv ?_
        simp only [Function.comp_def, id_eq]; ring
      have hcont_prod : Continuous fun s ↦ α * Real.exp (α * s) * F₀ s - Real.exp (α * s) * f₀ s :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (continuous_const.sub (continuous_iff_continuousAt.mpr fun s ↦
            (hf₀.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt))).sub
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf₀)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
        (hcont_prod.intervalIntegrable 0 t)
      have h1 : IntervalIntegrable (fun s ↦ α * Real.exp (α * s) * F₀ s) volume 0 t :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (continuous_const.sub (continuous_iff_continuousAt.mpr fun s ↦
            (hf₀.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt))).intervalIntegrable 0 t
      have h2 : IntervalIntegrable (fun s ↦ Real.exp (α * s) * f₀ s) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf₀).intervalIntegrable
          0 t
      rw [intervalIntegral.integral_sub h1 h2] at hftc
      simp only [mul_zero, Real.exp_zero, one_mul, F₀, intervalIntegral.integral_same,
        sub_zero] at hftc
      have hc1 : ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f₀ s =
          ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; simp [f₀, zeroExtExp, max_eq_left hs.1]
      have hc2 : ∫ s in (0 : ℝ)..t, α * Real.exp (α * s) * F₀ s =
          ∫ s in (0 : ℝ)..t, α * Real.exp (α * s) * F s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; simp only [hF₀_eq s hs.1]
      have hF₀t : L - ∫ u in (0 : ℝ)..t, f₀ u = F t := hF₀_eq t ht
      rw [hc1, hc2, hF₀t] at hftc
      have hx_eq := hx.eq_variationOfConstants ht
      have hmul := congrArg (fun v ↦ Real.exp (-α * t) * v) hftc
      have hrewrite1 : Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * f s =
          ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * f s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hrewrite2 : Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, α * Real.exp (α * s) * F s =
          α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        calc Real.exp (-α * t) * (α * Real.exp (α * s) * F s)
          _ = α * ((Real.exp (-α * t) * Real.exp (α * s)) * F s) := by ring
          _ = α * (Real.exp (-α * (t - s)) * F s) := by
              rw [← Real.exp_add]; congr 3; ring
      have hexp_inv : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [mul_sub, mul_sub, hrewrite1, hrewrite2, ← mul_assoc, hexp_inv, one_mul] at hmul
      linarith
    have hxt_bound : ∀ t ≥ 0, |x t| ≤ (|x 0| + |L|) * Real.exp (-α * t) + C * Real.exp (-η * t) +
        C * α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := by
      intro t ht
      have hint : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * F s) volume 0 t := by
        have hF_cont : ContinuousOn F (Ici 0) :=
          continuousOn_const.sub (continuousOn_primitive_Ici hf)
        exact (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          continuous_id))).continuousOn.mul hF_cont).mono fun _ (h : _ ∈ uIcc 0 t) ↦
            (uIcc_of_le ht ▸ h).1).intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun s ↦ C * (Real.exp (-α * (t - s) - η * s))) volume 0 t :=
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).sub
            (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
      have h_int_le : |∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s| ≤
          C * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := by
        calc |∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s|
          _ ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-α * (t - s)) * F s| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ s in (0 : ℝ)..t, C * Real.exp (-α * (t - s) - η * s) := by
              refine intervalIntegral.integral_mono_on ht hint.abs hint2 fun s hs ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_sub, div_eq_mul_inv,
                ← Real.exp_neg, ← neg_mul]
              calc Real.exp (-α * (t - s)) * |F s|
                _ ≤ Real.exp (-α * (t - s)) * (C * Real.exp (-η * s)) :=
                    mul_le_mul_of_nonneg_left (hF_bound s hs.1) (Real.exp_pos _).le
                _ = C * (Real.exp (-α * (t - s)) * Real.exp (-η * s)) := by ring
          _ = C * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) :=
              intervalIntegral.integral_const_mul _ _
      calc |x t| = |(x 0 + L) * Real.exp (-α * t) - F t +
              α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s| := by rw [hvoc_ibp t ht]
        _ ≤ |(x 0 + L) * Real.exp (-α * t) - F t| +
              |α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s| := abs_add_le _ _
        _ ≤ (|(x 0 + L) * Real.exp (-α * t)| + |F t|) +
              |α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (|x 0| + |L|) * Real.exp (-α * t) + C * Real.exp (-η * t) +
              C * α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hα]
            have h1 : |x 0 + L| * Real.exp (-α * t) ≤ (|x 0| + |L|) * Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
            have h2 := hF_bound t ht
            have h3 : α * |∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s| ≤
                C * α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := by
              calc α * |∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * F s|
                _ ≤ α * (C * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s)) :=
                    mul_le_mul_of_nonneg_left h_int_le hα.le
                _ = C * α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := by ring
            linarith
    rcases lt_trichotomy α η with hlt | heq | hgt
    · refine ⟨α, hα, |x 0| + |L| + C + C * α / (η - α), by positivity, fun t ht ↦ ?_⟩
      have h_int_bound : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) ≤
          Real.exp (-α * t) / (η - α) := by
        have hrw : (fun s ↦ Real.exp (-α * (t - s) - η * s)) =
            fun s ↦ Real.exp (-α * t) * Real.exp (-(η - α) * s) := by
          ext s; rw [← Real.exp_add]; congr 1; ring
        rw [hrw, intervalIntegral.integral_const_mul]
        have h_prim : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt
            (fun r ↦ -(η - α)⁻¹ * Real.exp (-(η - α) * r)) (Real.exp (-(η - α) * s)) s := by
          intro s _
          have d := ((Real.hasDerivAt_exp _).comp s
            ((hasDerivAt_id s).const_mul (-(η - α)))).const_mul (-(η - α)⁻¹)
          refine d.congr_deriv ?_
          simp only [id_eq]
          field_simp [(sub_pos.mpr hlt).ne']
        have hc : Continuous fun s ↦ Real.exp (-(η - α) * s) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim (hc.intervalIntegrable 0 t)]
        simp only [mul_zero, Real.exp_zero, mul_one]
        have hle1 : -(η - α)⁻¹ * Real.exp (-(η - α) * t) - -(η - α)⁻¹ ≤ (η - α)⁻¹ := by
          have : 0 ≤ (η - α)⁻¹ * Real.exp (-(η - α) * t) := by positivity
          linarith
        calc Real.exp (-α * t) * (-(η - α)⁻¹ * Real.exp (-(η - α) * t) - -(η - α)⁻¹)
          _ ≤ Real.exp (-α * t) * (η - α)⁻¹ :=
              mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
          _ = Real.exp (-α * t) / (η - α) := div_eq_mul_inv _ _ |>.symm
      have hexp_η : Real.exp (-η * t) ≤ Real.exp (-α * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |x t| ≤ (|x 0| + |L|) * Real.exp (-α * t) + C * Real.exp (-η * t) +
              C * α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := hxt_bound t ht
        _ ≤ (|x 0| + |L|) * Real.exp (-α * t) + C * Real.exp (-α * t) +
              C * α * (Real.exp (-α * t) / (η - α)) := by
            gcongr
        _ = (|x 0| + |L| + C + C * α / (η - α)) * Real.exp (-α * t) := by ring
    · subst heq
      refine ⟨α / 2, half_pos hα, |x 0| + |L| + C + C * α * (2 / α), by positivity, fun t ht ↦ ?_⟩
      have h_int_eq :
          ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - α * s) = t * Real.exp (-α * t) := by
        have hconst :
            (fun s : ℝ ↦ Real.exp (-α * (t - s) - α * s)) = fun _ ↦ Real.exp (-α * t) := by
          ext s; congr 1; ring
        rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have ht_le : t * Real.exp (-α * t) ≤ (2 / α) * Real.exp (-(α / 2) * t) := by
        have hlin : (α / 2) * t ≤ Real.exp ((α / 2) * t) := by
          linarith [Real.add_one_le_exp ((α / 2) * t)]
        have h1 : t * Real.exp (-(α / 2) * t) ≤ 2 / α := by
          have : t * Real.exp (-(α / 2) * t) * (α / 2) =
              ((α / 2) * t) * Real.exp (-(α / 2) * t) := by ring
          have h2 : ((α / 2) * t) * Real.exp (-(α / 2) * t) ≤ 1 := by
            rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
            exact hlin
          rw [le_div_iff₀ hα]
          calc t * Real.exp (-(α / 2) * t) * α =
                2 * (((α / 2) * t) * Real.exp (-(α / 2) * t)) := by ring
            _ ≤ 2 * 1 := by linarith
            _ = 2 := by ring
        calc t * Real.exp (-α * t)
          _ = (t * Real.exp (-(α / 2) * t)) * Real.exp (-(α / 2) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (2 / α) * Real.exp (-(α / 2) * t) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hexp_α : Real.exp (-α * t) ≤ Real.exp (-(α / 2) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |x t| ≤ (|x 0| + |L|) * Real.exp (-α * t) + C * Real.exp (-α * t) +
              C * α * (t * Real.exp (-α * t)) := by
            simpa only [h_int_eq] using hxt_bound t ht
        _ ≤ (|x 0| + |L|) * Real.exp (-(α / 2) * t) + C * Real.exp (-(α / 2) * t) +
              C * α * ((2 / α) * Real.exp (-(α / 2) * t)) := by
            gcongr
        _ = (|x 0| + |L| + C + C * α * (2 / α)) * Real.exp (-(α / 2) * t) := by ring
    · refine ⟨η, hη, |x 0| + |L| + C + C * α / (α - η), by positivity, fun t ht ↦ ?_⟩
      have h_int_bound : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) ≤
          Real.exp (-η * t) / (α - η) := by
        have hrw : (fun s ↦ Real.exp (-α * (t - s) - η * s)) =
            fun s ↦ Real.exp (-α * t) * Real.exp ((α - η) * s) := by
          ext s; rw [← Real.exp_add]; congr 1; ring
        rw [hrw, intervalIntegral.integral_const_mul]
        have h_prim : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt
            (fun r ↦ (α - η)⁻¹ * Real.exp ((α - η) * r)) (Real.exp ((α - η) * s)) s := by
          intro s _
          have d := ((Real.hasDerivAt_exp _).comp s
            ((hasDerivAt_id s).const_mul (α - η))).const_mul (α - η)⁻¹
          refine d.congr_deriv ?_
          simp only [id_eq]
          field_simp [(sub_pos.mpr hgt).ne']
        have hc : Continuous fun s ↦ Real.exp ((α - η) * s) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim (hc.intervalIntegrable 0 t)]
        simp only [mul_zero, Real.exp_zero, mul_one]
        have hpos_inv : 0 ≤ (α - η)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hgt).le
        calc Real.exp (-α * t) * ((α - η)⁻¹ * Real.exp ((α - η) * t) - (α - η)⁻¹)
          _ ≤ Real.exp (-α * t) * ((α - η)⁻¹ * Real.exp ((α - η) * t)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = (Real.exp (-α * t) * Real.exp ((α - η) * t)) * (α - η)⁻¹ := by ring
          _ = Real.exp (-η * t) / (α - η) := by
              rw [← Real.exp_add, show -α * t + (α - η) * t = -η * t by ring, div_eq_mul_inv]
      have hexp_α : Real.exp (-α * t) ≤ Real.exp (-η * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |x t| ≤ (|x 0| + |L|) * Real.exp (-α * t) + C * Real.exp (-η * t) +
              C * α * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s) - η * s) := hxt_bound t ht
        _ ≤ (|x 0| + |L|) * Real.exp (-η * t) + C * Real.exp (-η * t) +
              C * α * (Real.exp (-η * t) / (α - η)) := by
            gcongr
        _ = (|x 0| + |L| + C + C * α / (α - η)) * Real.exp (-η * t) := by ring
  · rintro ⟨β, hβ, K, hK, hx_bound⟩
    have hx_int_Ioi : IntegrableOn x (Ioi (0 : ℝ)) := by
      have hexp_int : IntegrableOn (fun s : ℝ ↦ K * Real.exp (-β * s)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).const_mul K
      refine hexp_int.mono'
        ((hx.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hx_bound s hs.le
    let L : ℝ := -(x 0) + α * ∫ s in Ioi (0 : ℝ), x s
    have hint_lim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, x s) atTop
        (𝓝 (∫ s in Ioi (0 : ℝ), x s)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hx_int_Ioi tendsto_id
    have hx_lim : Tendsto x atTop (𝓝 0) := by
      refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
        (squeeze_zero' (g := fun t ↦ K * Real.exp (-β * t))
          (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hx_bound t ht
      · simpa only [mul_zero, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))).const_mul K
    have hf_eq : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, f s = x t - x 0 + α * ∫ s in (0 : ℝ)..t, x s := by
      intro t ht
      have h := IsScalarSol.movingAvg_eq hx ht ht
      rw [movingAvg_eq_zero_left f le_rfl, sub_self, max_self] at h
      linarith
    have hL_lim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 L) := by
      have hlim : Tendsto (fun t ↦ x t - x 0 + α * ∫ s in (0 : ℝ)..t, x s) atTop
          (𝓝 (0 - x 0 + α * ∫ s in Ioi (0 : ℝ), x s)) :=
        ((hx_lim.sub_const (x 0)).add (hint_lim.const_mul α))
      rw [show (0 : ℝ) - x 0 + α * ∫ s in Ioi (0 : ℝ), x s = L by dsimp [L]; ring] at hlim
      exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hf_eq t ht).symm)
    refine ⟨L, hL_lim, K * (1 + α / β), by positivity, β, hβ, fun t ht ↦ ?_⟩
    have hdiff_eq : ∀ T ≥ t, L - ∫ s in (0 : ℝ)..t, f s =
        (L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t) + α * ∫ s in t..T, x s := by
      intro T hT
      have hT0 : 0 ≤ T := ht.trans hT
      have hf1 : IntervalIntegrable f volume 0 t :=
        intervalIntegrable_of_continuousOn_Ici hf le_rfl ht
      have hf2 : IntervalIntegrable f volume t T := intervalIntegrable_of_continuousOn_Ici hf ht hT0
      have hx1 : IntervalIntegrable x volume 0 t :=
        intervalIntegrable_of_continuousOn_Ici hx.continuousOn le_rfl ht
      have hx2 : IntervalIntegrable x volume t T :=
        intervalIntegrable_of_continuousOn_Ici hx.continuousOn ht hT0
      have hf_split := intervalIntegral.integral_add_adjacent_intervals hf1 hf2
      have hx_split := intervalIntegral.integral_add_adjacent_intervals hx1 hx2
      have hax := congrArg (α * ·) hx_split
      rw [mul_add] at hax
      have ht_eq := hf_eq t ht
      have hT_eq := hf_eq T hT0
      linarith
    have h_tail_lim : Tendsto (fun T ↦ (L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t)) atTop
        (𝓝 (-x t)) := by
      have h1 : Tendsto (fun T ↦ L - ∫ s in (0 : ℝ)..T, f s) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := L)).sub hL_lim
      have h2 : Tendsto (fun T ↦ x T - x t) atTop (𝓝 (0 - x t)) := hx_lim.sub_const (x t)
      simpa only [zero_add, zero_sub] using h1.add h2
    have h_int_le : ∀ T ≥ t, |∫ s in t..T, x s| ≤ (K / β) * Real.exp (-β * t) := by
      intro T hT
      have hx2 : IntervalIntegrable x volume t T :=
        intervalIntegrable_of_continuousOn_Ici hx.continuousOn ht (ht.trans hT)
      have he2 : IntervalIntegrable (fun s ↦ K * Real.exp (-β * s)) volume t T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable t T
      have h1 : |∫ s in t..T, x s| ≤ ∫ s in t..T, K * Real.exp (-β * s) :=
        (intervalIntegral.abs_integral_le_integral_abs hT).trans
          (intervalIntegral.integral_mono_on hT hx2.abs he2 fun s hs ↦ hx_bound s (ht.trans hs.1))
      have hprim : ∀ s ∈ uIcc t T, HasDerivAt (fun r ↦ -(K / β) * Real.exp (-β * r))
          (K * Real.exp (-β * s)) s := fun s _ ↦ by
        have d := ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-β))).const_mul
          (-(K / β))
        refine d.congr_deriv ?_
        simp only [id_eq]; field_simp [hβ.ne']
      have h2 : ∫ s in t..T, K * Real.exp (-β * s) =
          -(K / β) * Real.exp (-β * T) - -(K / β) * Real.exp (-β * t) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hprim he2
      have hnn : 0 ≤ (K / β) * Real.exp (-β * T) := by positivity
      linarith
    have h_abs_le : ∀ T ≥ t, |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t) +
        α * ∫ s in t..T, x s| ≤
        |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t)| + (K * (α / β)) * Real.exp (-β * t) := by
      intro T hT
      calc |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t) + α * ∫ s in t..T, x s|
        _ ≤ |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t)| + |α * ∫ s in t..T, x s| :=
            abs_add_le _ _
        _ ≤ |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t)| +
              α * ((K / β) * Real.exp (-β * t)) := by
            gcongr; rw [abs_mul, abs_of_pos hα]
            exact mul_le_mul_of_nonneg_left (h_int_le T hT) hα.le
        _ = |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t)| +
              (K * (α / β)) * Real.exp (-β * t) := by ring
    have hconst_lim : Tendsto
        (fun T ↦ |(L - ∫ s in (0 : ℝ)..T, f s) + (x T - x t)| + (K * (α / β)) * Real.exp (-β * t))
        atTop (𝓝 (|x t| + (K * (α / β)) * Real.exp (-β * t))) := by
      simpa only [abs_neg] using h_tail_lim.abs.add_const _
    have hle_lim : |L - ∫ s in (0 : ℝ)..t, f s| ≤ |x t| + (K * (α / β)) * Real.exp (-β * t) :=
      ge_of_tendsto hconst_lim (by
        filter_upwards [eventually_ge_atTop t] with T hT
        have hstep := h_abs_le T hT
        rw [← hdiff_eq T hT] at hstep
        exact hstep)
    calc |L - ∫ s in (0 : ℝ)..t, f s|
      _ ≤ |x t| + (K * (α / β)) * Real.exp (-β * t) := hle_lim
      _ ≤ K * Real.exp (-β * t) + (K * (α / β)) * Real.exp (-β * t) :=
          add_le_add (hx_bound t ht) le_rfl
      _ = K * (1 + α / β) * Real.exp (-β * t) := by ring

end Papers.arxiv_2410_16421
