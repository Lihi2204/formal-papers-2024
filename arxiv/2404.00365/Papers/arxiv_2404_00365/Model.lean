module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samiran Ghosh, Malay Banerjee, Vitaly
   Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination
   decision", arXiv:2404.00365 (v1), https://arxiv.org/abs/2404.00365. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall

/-!
# Age-Distributed Immuno-Epidemiological Model: Formulation and Positivity

This module formalizes Section 2 (model formulation) and Sections 3.1–3.2 (preliminary Banach
fixed-point framework, integrating-factor representations, population conservation laws, and
non-circular Grönwall positivity and a priori bounds) of Ghosh, Banerjee, and Volpert,
*"An age-distributed immuno-epidemiological model with information-based vaccination decision"*
(`arXiv:2404.00365v1`).

## Main declarations

* Parametric integral, triangular Fubini, and calculus helpers:
  `continuousOn_integral_left`, `continuousOn_integral_left_of_nonneg`,
  `continuousOn_integral_right`, `continuousOn_volterraConv`, `integral_integral_sub_swap`,
  `integral_sub_left_eq`, `abs_exp_neg_sub_exp_neg_le`, `eq_of_hasDerivWithinAt_zero_Icc`.
* Model formulation:
  `SubunitaryRecoveryDeath`, `subunitaryRecoveryDeath_def`, `subunitaryRecoveryDeath_iff`,
  `subunitaryRecoveryDeath_shifted_iff`, `newlyInfected`, `newlyInfected_def`,
  `newlyInfected_apply`, `continuousOn_newlyInfected`, `IsAgeEpidemicSolution`,
  `isAgeEpidemicSolution_def`, `isAgeEpidemicSolution_iff`, and projection/conservation results
  `IsAgeEpidemicSolution.integral_newlyInfected_eq`, `IsAgeEpidemicSolution.total_population_eq`,
  `IsAgeEpidemicSolution.total_population_eq_of_zero`.
* Contraction fixed-point framework:
  `IsBanachContraction`, `isBanachContraction_def`, `isBanachContraction_iff`,
  `banach_contraction_fixedPoint`.
* Integrating-factor identities, positivity, and a priori bounds:
  `one_sub_rho_eq_of_hasDerivWithinAt`, `susceptible_eq_of_hasDerivWithinAt`,
  `IsAgeEpidemicSolution.rho_bounds`, `IsAgeEpidemicSolution.susceptible_nonneg`,
  `IsAgeEpidemicSolution.infected_nonneg`, `IsAgeEpidemicSolution.bounds_of_zero_recovered_dead`,
  `IsAgeEpidemicSolution.bounds_general`.

## Source correspondence

* Section 2 (`\label{model_formulation}`, `\label{s0}`–`\label{cond}`):
  `newlyInfected`, `IsAgeEpidemicSolution`, `SubunitaryRecoveryDeath`,
  `IsAgeEpidemicSolution.integral_newlyInfected_eq`, `IsAgeEpidemicSolution.total_population_eq`.
* Section 3.1:
  `IsBanachContraction`, `banach_contraction_fixedPoint`.
* Section 3.2:
  `one_sub_rho_eq_of_hasDerivWithinAt`, `susceptible_eq_of_hasDerivWithinAt`,
  `IsAgeEpidemicSolution.rho_bounds`, `IsAgeEpidemicSolution.susceptible_nonneg`,
  `IsAgeEpidemicSolution.infected_nonneg`, `IsAgeEpidemicSolution.bounds_of_zero_recovered_dead`,
  `IsAgeEpidemicSolution.bounds_general`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2404_00365

/-! ### Parametric Integral, Fubini, and Calculus Helpers -/

section ParametricHelpers

/-- Continuity in the outer parameter `t ∈ [0, T]` of `∫ y in 0..A, g y t` when `g` is jointly
continuous on `[0, A] × [0, T]` (using the unordered interval `Set.uIcc 0 A` so both `0 ≤ A` and
`A < 0` are covered). -/
theorem continuousOn_integral_left {A T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry (Set.uIcc 0 A ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..A, g y t) (Set.Icc 0 T) := by
  rcases Set.eq_empty_or_nonempty (Set.Icc (0 : ℝ) T) with hT_empty | ⟨t₀, ht₀⟩
  · rw [hT_empty]
    exact continuousOn_empty _
  · have hT : 0 ≤ T := ht₀.1.trans ht₀.2
    let projA := Set.projIcc (min 0 A) (max 0 A) inf_le_sup
    let projT := Set.projIcc 0 T hT
    let G : ℝ → ℝ → ℝ := fun t y ↦ g (projA y) (projT t)
    have hmap : Continuous fun p : ℝ × ℝ ↦ ((projA p.2 : ℝ), (projT p.1 : ℝ)) :=
      (continuous_subtype_val.comp continuous_projIcc).comp continuous_snd |>.prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst)
    have hG : Continuous G.uncurry :=
      hg.comp_continuous hmap fun p ↦ ⟨(projA p.2).2, (projT p.1).2⟩
    have hcont : Continuous fun t ↦ ∫ y in (0 : ℝ)..A, G t y :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 A
    refine hcont.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
    simp [G, projA, projT, Set.projIcc_of_mem inf_le_sup hy, Set.projIcc_of_mem hT ht]

/-- Continuity in `t ∈ [0, T]` of `∫ y in 0..A, g y t` when `0 ≤ A` and `g` is jointly continuous
on `[0, A] × [0, T]`. -/
theorem continuousOn_integral_left_of_nonneg {A T : ℝ} (hA : 0 ≤ A) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry (Set.Icc 0 A ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..A, g y t) (Set.Icc 0 T) :=
  continuousOn_integral_left (by rwa [Set.uIcc_of_le hA])

/-- Joint continuity on `[0, A] × [0, T]` of the running integral `(a, t) ↦ ∫ ζ in 0..t, g a ζ`
when `g` is jointly continuous on `[0, A] × [0, T]`. -/
theorem continuousOn_integral_right {A T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry (Set.Icc 0 A ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun a t ↦ ∫ ζ in (0 : ℝ)..t, g a ζ)
      (Set.Icc 0 A ×ˢ Set.Icc 0 T) := by
  rcases Set.eq_empty_or_nonempty (Set.Icc (0 : ℝ) A ×ˢ Set.Icc (0 : ℝ) T) with
    h_empty | ⟨⟨a₀, t₀⟩, ha₀, ht₀⟩
  · rw [h_empty]
    exact continuousOn_empty _
  · have hA : 0 ≤ A := ha₀.1.trans ha₀.2
    have hT : 0 ≤ T := ht₀.1.trans ht₀.2
    let projA := Set.projIcc 0 A hA
    let projT := Set.projIcc 0 T hT
    let G : (ℝ × ℝ) → ℝ → ℝ := fun p ζ ↦ g (projA p.1) (projT ζ)
    have hmap : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ((projA q.1.1 : ℝ), (projT q.2 : ℝ)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
    have hG : Continuous G.uncurry :=
      hg.comp_continuous hmap fun q ↦ ⟨(projA q.1.1).2, (projT q.2).2⟩
    have hcont : Continuous fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, G p ζ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_snd
    refine hcont.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    have hζT : ζ ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hp.2 hζ
    simp [G, projA, projT, Set.projIcc_of_mem hA hp.1, Set.projIcc_of_mem hT hζT]

/-- Joint continuity on `[0, A] × [0, T]` of the Volterra convolution integral
`(a, t) ↦ ∫ ξ in 0..t, k a (t - ξ) * f a ξ` for kernels `k` and inputs `f` jointly continuous
on `[0, A] × [0, T]`. -/
theorem continuousOn_volterraConv {A T : ℝ} {k f : ℝ → ℝ → ℝ}
    (hk : ContinuousOn k.uncurry (Set.Icc 0 A ×ˢ Set.Icc 0 T))
    (hf : ContinuousOn f.uncurry (Set.Icc 0 A ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun a t ↦ ∫ ξ in (0 : ℝ)..t, k a (t - ξ) * f a ξ)
      (Set.Icc 0 A ×ˢ Set.Icc 0 T) := by
  rcases Set.eq_empty_or_nonempty (Set.Icc (0 : ℝ) A ×ˢ Set.Icc (0 : ℝ) T) with
    h_empty | ⟨⟨a₀, t₀⟩, ha₀, ht₀⟩
  · rw [h_empty]
    exact continuousOn_empty _
  · have hA : 0 ≤ A := ha₀.1.trans ha₀.2
    have hT : 0 ≤ T := ht₀.1.trans ht₀.2
    let projA := Set.projIcc 0 A hA
    let projT := Set.projIcc 0 T hT
    let H : (ℝ × ℝ) → ℝ → ℝ :=
      fun p ξ ↦ k (projA p.1) (projT (p.2 - ξ)) * f (projA p.1) (projT ξ)
    have hmap1 : Continuous fun q : (ℝ × ℝ) × ℝ ↦
        ((projA q.1.1 : ℝ), (projT (q.1.2 - q.2) : ℝ)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp
          ((continuous_snd.comp continuous_fst).sub continuous_snd))
    have hmap2 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ((projA q.1.1 : ℝ), (projT q.2 : ℝ)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
    have hH : Continuous H.uncurry :=
      (hk.comp_continuous hmap1 fun q ↦ ⟨(projA q.1.1).2, (projT (q.1.2 - q.2)).2⟩).mul
        (hf.comp_continuous hmap2 fun q ↦ ⟨(projA q.1.1).2, (projT q.2).2⟩)
    have hcont : Continuous fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..p.2, H p ξ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_snd
    refine hcont.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hp.2.1] at hξ
    have hξT : ξ ∈ Set.Icc 0 T := ⟨hξ.1, hξ.2.trans hp.2.2⟩
    have hsubT : p.2 - ξ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hp.2.2]⟩
    simp [H, projA, projT, Set.projIcc_of_mem hA hp.1, Set.projIcc_of_mem hT hξT,
      Set.projIcc_of_mem hT hsubT]

private lemma intervalIntegral_triangular_swap {t : ℝ} (ht : 0 ≤ t) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G.uncurry (Set.Icc 0 t ×ˢ Set.Icc 0 t)) :
    (∫ τ in (0 : ℝ)..t, ∫ ζ in (0 : ℝ)..τ, G τ ζ) =
      ∫ ζ in (0 : ℝ)..t, ∫ τ in ζ..t, G τ ζ := by
  classical
  let H : ℝ → ℝ → ℝ := fun τ ζ ↦ if ζ ≤ τ then G τ ζ else 0
  have hsub : Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t ⊆ Set.Icc 0 t ×ˢ Set.Icc 0 t := by
    rw [Set.uIoc_of_le ht]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hG_int : IntegrableOn G.uncurry (Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t) volume :=
    (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hH_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} G.uncurry := by
    ext ⟨τ, ζ⟩
    simp [H, Set.indicator_apply]
  have hH_int : IntegrableOn H.uncurry (Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t) volume := by
    rw [hH_eq]
    exact hG_int.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := t) (c := 0) (d := t)
    hH_int
  have hL : (∫ τ in (0 : ℝ)..t, ∫ ζ in (0 : ℝ)..t, H τ ζ) =
      ∫ τ in (0 : ℝ)..t, ∫ ζ in (0 : ℝ)..τ, G τ ζ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [Set.uIoc_of_le ht] at hτ
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hτ.1.le,
      ← Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hτ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun ζ hζ ↦ ?_)
    simp only [H, Set.indicator_apply, Set.mem_Ioc]
    by_cases hle : ζ ≤ τ <;> simp [hle, hζ.1]
  have hR : (∫ ζ in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..t, H τ ζ) =
      ∫ ζ in (0 : ℝ)..t, ∫ τ in ζ..t, G τ ζ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ζ hζ ↦ ?_)
    rw [Set.uIoc_of_le ht] at hζ
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hζ.2,
      ← Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hζ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {τ : ℝ | ¬ τ ≠ ζ} = 0 by simp)] with τ hτne hτ
    simp only [H, Set.indicator_apply, Set.mem_Ioc]
    by_cases hle : ζ ≤ τ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hτne), hτ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  rw [← hL, ← hR, hswap]

/-- Triangular Fubini exchange for Volterra convolution integrals on `[0, t]`:
`∫ τ in 0..t, ∫ ζ in 0..τ, h (τ - ζ) * g ζ = ∫ ζ in 0..t, (∫ τ in ζ..t, h (τ - ζ)) * g ζ`. -/
theorem integral_integral_sub_swap {t : ℝ} (ht : 0 ≤ t) {h g : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 t)) (hg : ContinuousOn g (Set.Icc 0 t)) :
    (∫ τ in (0 : ℝ)..t, ∫ ζ in (0 : ℝ)..τ, h (τ - ζ) * g ζ) =
      ∫ ζ in (0 : ℝ)..t, (∫ τ in ζ..t, h (τ - ζ)) * g ζ := by
  let proj := Set.projIcc 0 t ht
  let hExt : ℝ → ℝ := fun x ↦ h (proj x)
  have hhExt : Continuous hExt :=
    hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (proj x).2
  let G : ℝ → ℝ → ℝ := fun τ ζ ↦ hExt (τ - ζ) * g ζ
  have hG : ContinuousOn G.uncurry (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
    (hhExt.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
      (hg.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hswap := intervalIntegral_triangular_swap ht hG
  have hL : (∫ τ in (0 : ℝ)..t, ∫ ζ in (0 : ℝ)..τ, G τ ζ) =
      ∫ τ in (0 : ℝ)..t, ∫ ζ in (0 : ℝ)..τ, h (τ - ζ) * g ζ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [Set.uIcc_of_le hτ.1] at hζ
    have hsub : τ - ζ ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hζ.2, by linarith [hζ.1, hτ.2]⟩
    simp [G, hExt, proj, Set.projIcc_of_mem ht hsub]
  have hR : (∫ ζ in (0 : ℝ)..t, ∫ τ in ζ..t, G τ ζ) =
      ∫ ζ in (0 : ℝ)..t, (∫ τ in ζ..t, h (τ - ζ)) * g ζ := by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le ht] at hζ
    have hin : (∫ τ in ζ..t, G τ ζ) = ∫ τ in ζ..t, h (τ - ζ) * g ζ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hζ.2] at hτ
      have hsub : τ - ζ ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hτ.1, by linarith [hζ.1, hτ.2]⟩
      simp [G, hExt, proj, Set.projIcc_of_mem ht hsub]
    rw [hin, intervalIntegral.integral_mul_const]
  rw [← hL, ← hR, hswap]

/-- Change of variables `s = ξ - ζ` in `∫ ξ in ζ..t, f (ξ - ζ)`. -/
theorem integral_sub_left_eq (ζ t : ℝ) (f : ℝ → ℝ) :
    (∫ ξ in ζ..t, f (ξ - ζ)) = ∫ s in (0 : ℝ)..(t - ζ), f s := by
  simp [sub_self]

/-- Lipschitz contraction of `x ↦ exp (-x)` on `[0, ∞)`: `|exp (-p) - exp (-q)| ≤ |p - q|` for
`0 ≤ p` and `0 ≤ q`. -/
theorem abs_exp_neg_sub_exp_neg_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |Real.exp (-p) - Real.exp (-q)| ≤ |p - q| := by
  have hderiv : ∀ x ∈ Set.Iic (0 : ℝ), HasDerivWithinAt Real.exp (Real.exp x) (Set.Iic 0) x :=
    fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Iic (0 : ℝ), ‖Real.exp x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_one_iff.mpr hx
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (neg_nonpos.mpr hp) (neg_nonpos.mpr hq)
  have habs : ‖(-q : ℝ) - -p‖ = |p - q| := by
    rw [Real.norm_eq_abs, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
  rw [Real.norm_eq_abs, one_mul, habs, abs_sub_comm (Real.exp (-q))] at h
  exact h

/-- A continuous function on `[0, T]` with zero derivative within `[0, T]` at every point of
`[0, T]` equals its initial value `f 0` throughout `[0, T]`. -/
theorem eq_of_hasDerivWithinAt_zero_Icc {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, f t = f 0 := by
  have hmono : MonotoneOn f (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hf
      (fun x hx ↦ (hderiv x (interior_subset hx)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn f (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hf
      (fun x hx ↦ (hderiv x (interior_subset hx)).mono interior_subset) (fun _ _ ↦ le_rfl)
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  exact le_antisymm (hanti h0 ht ht.1) (hmono h0 ht ht.1)

private lemma continuousOn_primitive_Icc {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Set.Icc 0 T) := by
  have hint : IntegrableOn g (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT]
    exact hg.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rwa [Set.uIcc_of_le hT] at hprim

private lemma integral_hasDerivWithinAt_right_Icc {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (g τ) (Set.Icc 0 T) τ := by
  have : Fact (τ ∈ Set.Icc 0 T) := ⟨hτ⟩
  have hsub : Set.uIcc 0 τ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hτ
  exact intervalIntegral.integral_hasDerivWithinAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ hτ)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (g τ) (Set.Icc 0 T) τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ τ in (0 : ℝ)..t, g τ) = f t - f 0 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..τ, g x
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := continuousOn_primitive_Icc hT hg
  have hdiff : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun x ↦ F x - f x) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    simpa [sub_self] using (integral_hasDerivWithinAt_right_Icc hT hg hτ).fun_sub (hderiv τ hτ)
  have hconst := eq_of_hasDerivWithinAt_zero_Icc (hF_cont.sub hf) hdiff t ht
  simp only [F, Pi.sub_apply, intervalIntegral.integral_same] at hconst
  linarith

end ParametricHelpers

/-! ### Section 2: Model Formulation and Conservation Laws -/

section ModelFormulation

/-- Epidemiological subunitarity condition on time-post-infection recovery and death rates:
for every age `a ∈ [0, A_max]` and `0 ≤ ζ < t₀ ≤ T`, the cumulative recovery plus death
proportion `∫ ξ in ζ..t₀, (r a (ξ - ζ) + d a (ξ - ζ))` does not exceed `1`. -/
def SubunitaryRecoveryDeath (r d : ℝ → ℝ → ℝ) (A_max T : ℝ) : Prop :=
  ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T, ∀ t₀ ∈ Set.Ioc ζ T,
    ∫ ξ in ζ..t₀, (r a (ξ - ζ) + d a (ξ - ζ)) ≤ 1

/-- Definitional equality for `SubunitaryRecoveryDeath`. -/
theorem subunitaryRecoveryDeath_def (r d : ℝ → ℝ → ℝ) (A_max T : ℝ) :
    SubunitaryRecoveryDeath r d A_max T ↔
      ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T, ∀ t₀ ∈ Set.Ioc ζ T,
        ∫ ξ in ζ..t₀, (r a (ξ - ζ) + d a (ξ - ζ)) ≤ 1 :=
  Iff.rfl

/-- Unfolding lemma for `SubunitaryRecoveryDeath`. -/
@[simp, grind =]
theorem subunitaryRecoveryDeath_iff (r d : ℝ → ℝ → ℝ) (A_max T : ℝ) :
    SubunitaryRecoveryDeath r d A_max T ↔
      ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T, ∀ t₀ ∈ Set.Ioc ζ T,
        ∫ ξ in ζ..t₀, (r a (ξ - ζ) + d a (ξ - ζ)) ≤ 1 :=
  Iff.rfl

/-- Shifted-variable equivalence for `SubunitaryRecoveryDeath`:
`SubunitaryRecoveryDeath r d A_max T` holds if and only if `∫ τ in 0..s, (r a τ + d a τ) ≤ 1`
for all `a ∈ [0, A_max]` and `s ∈ (0, T]`. -/
theorem subunitaryRecoveryDeath_shifted_iff (r d : ℝ → ℝ → ℝ) (A_max T : ℝ) :
    SubunitaryRecoveryDeath r d A_max T ↔
      ∀ a ∈ Set.Icc 0 A_max, ∀ s ∈ Set.Ioc 0 T,
        ∫ τ in (0 : ℝ)..s, (r a τ + d a τ) ≤ 1 := by
  constructor
  · intro h a ha s hs
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hs.1.le.trans hs.2⟩
    simpa [sub_zero] using h a ha 0 h0 s hs
  · intro h a ha ζ hζ t₀ ht₀
    rw [integral_sub_left_eq ζ t₀ (fun τ ↦ r a τ + d a τ)]
    exact h a ha (t₀ - ζ) ⟨sub_pos.mpr ht₀.1, by linarith [hζ.1, ht₀.2]⟩

/-- Rate `J(a, t)` of newly infected individuals of age `a` at time `t`:
`α(a) * S(a, t) * (1 - ρ(a, t)) * ∫ y in 0..A_max, V(y) * I(y, t)`. -/
noncomputable def newlyInfected (α V : ℝ → ℝ) (A_max : ℝ) (S I ρ : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  α a * S a t * (1 - ρ a t) * ∫ y in (0 : ℝ)..A_max, V y * I y t

/-- Definitional equality for `newlyInfected`. -/
theorem newlyInfected_def (α V : ℝ → ℝ) (A_max : ℝ) (S I ρ : ℝ → ℝ → ℝ) :
    newlyInfected α V A_max S I ρ =
      fun a t ↦ α a * S a t * (1 - ρ a t) * ∫ y in (0 : ℝ)..A_max, V y * I y t :=
  rfl

/-- Pointwise evaluation lemma for `newlyInfected`. -/
@[grind =]
theorem newlyInfected_apply (α V : ℝ → ℝ) (A_max : ℝ) (S I ρ : ℝ → ℝ → ℝ) (a t : ℝ) :
    newlyInfected α V A_max S I ρ a t =
      α a * S a t * (1 - ρ a t) * ∫ y in (0 : ℝ)..A_max, V y * I y t :=
  rfl

/-- Joint continuity on `[0, A_max] × [0, T]` of the newly infected rate `newlyInfected`. -/
theorem continuousOn_newlyInfected {A_max T : ℝ} {α V : ℝ → ℝ} {S I ρ : ℝ → ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc 0 A_max))
    (hV : ContinuousOn V (Set.Icc 0 A_max))
    (hS : ContinuousOn S.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hI : ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hρ : ContinuousOn ρ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (newlyInfected α V A_max S I ρ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
  rcases Set.eq_empty_or_nonempty (Set.Icc (0 : ℝ) A_max ×ˢ Set.Icc (0 : ℝ) T) with
    h_empty | ⟨⟨a₀, _⟩, ha₀, _⟩
  · rw [h_empty]
    exact continuousOn_empty _
  · have hA : 0 ≤ A_max := ha₀.1.trans ha₀.2
    have hVI : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 * I p.1 p.2)
        (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
      (hV.comp continuousOn_fst (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 T)
        fun _ hp ↦ hp.1).mul hI
    have hint_t : ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..A_max, V y * I y t) (Set.Icc 0 T) :=
      continuousOn_integral_left_of_nonneg hA hVI
    have hint : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..A_max, V y * I y p.2)
        (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
      hint_t.comp continuousOn_snd (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 T) fun _ hp ↦ hp.2
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ α p.1 * S p.1 p.2 * (1 - ρ p.1 p.2))
        (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
      ((hα.comp continuousOn_fst (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 T)
        fun _ hp ↦ hp.1).mul hS).mul (continuousOn_const.sub hρ)
    exact h1.mul hint

/-- Classical solution predicate on `[0, A_max] × [0, T]` for the age-distributed
immuno-epidemiological integro-differential system with information-based vaccination decision. -/
def IsAgeEpidemicSolution (A_max T : ℝ) (α V S₀ I₀ R₀ D₀ ρ₀ : ℝ → ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (S I R D ρ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn S.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
  ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
  ContinuousOn R.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
  ContinuousOn D.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
  ContinuousOn ρ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
  (∀ a ∈ Set.Icc 0 A_max, S a 0 = S₀ a) ∧
  (∀ a ∈ Set.Icc 0 A_max, I a 0 = I₀ a) ∧
  (∀ a ∈ Set.Icc 0 A_max, R a 0 = R₀ a) ∧
  (∀ a ∈ Set.Icc 0 A_max, D a 0 = D₀ a) ∧
  (∀ a ∈ Set.Icc 0 A_max, ρ a 0 = ρ₀ a) ∧
  (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun τ ↦ S a τ) (-newlyInfected α V A_max S I ρ a t) (Set.Icc 0 T) t) ∧
  (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun τ ↦ I a τ)
      (newlyInfected α V A_max S I ρ a t -
        (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ) -
        (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ))
      (Set.Icc 0 T) t) ∧
  (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun τ ↦ R a τ)
      (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
      (Set.Icc 0 T) t) ∧
  (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun τ ↦ D a τ)
      (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
      (Set.Icc 0 T) t) ∧
  (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun τ ↦ ρ a τ) (P (m I a t) * (1 - ρ a t)) (Set.Icc 0 T) t)

/-- Definitional equality for `IsAgeEpidemicSolution`. -/
theorem isAgeEpidemicSolution_def (A_max T : ℝ) (α V S₀ I₀ R₀ D₀ ρ₀ : ℝ → ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (S I R D ρ : ℝ → ℝ → ℝ) :
    IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn R.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn D.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn ρ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      (∀ a ∈ Set.Icc 0 A_max, S a 0 = S₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, I a 0 = I₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, R a 0 = R₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, D a 0 = D₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, ρ a 0 = ρ₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ S a τ) (-newlyInfected α V A_max S I ρ a t) (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ I a τ)
          (newlyInfected α V A_max S I ρ a t -
            (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ) -
            (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ))
          (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ R a τ)
          (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
          (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ D a τ)
          (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
          (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ ρ a τ) (P (m I a t) * (1 - ρ a t)) (Set.Icc 0 T) t) :=
  Iff.rfl

/-- Unfolding lemma for `IsAgeEpidemicSolution`. -/
theorem isAgeEpidemicSolution_iff (A_max T : ℝ) (α V S₀ I₀ R₀ D₀ ρ₀ : ℝ → ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (S I R D ρ : ℝ → ℝ → ℝ) :
    IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ ↔
      ContinuousOn S.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn R.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn D.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      ContinuousOn ρ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) ∧
      (∀ a ∈ Set.Icc 0 A_max, S a 0 = S₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, I a 0 = I₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, R a 0 = R₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, D a 0 = D₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, ρ a 0 = ρ₀ a) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ S a τ) (-newlyInfected α V A_max S I ρ a t) (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ I a τ)
          (newlyInfected α V A_max S I ρ a t -
            (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ) -
            (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ))
          (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ R a τ)
          (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
          (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ D a τ)
          (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
          (Set.Icc 0 T) t) ∧
      (∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ ρ a τ) (P (m I a t) * (1 - ρ a t)) (Set.Icc 0 T) t) :=
  Iff.rfl

section Projections

variable {A_max T : ℝ} {α V S₀ I₀ R₀ D₀ ρ₀ : ℝ → ℝ}
  {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ}
  {S I R D ρ : ℝ → ℝ → ℝ}

/-- Joint continuity of `S` on `[0, A_max] × [0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.continuousOn_S
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn S.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hsol.1

/-- Joint continuity of `I` on `[0, A_max] × [0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.continuousOn_I
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn I.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hsol.2.1

/-- Joint continuity of `R` on `[0, A_max] × [0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.continuousOn_R
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn R.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hsol.2.2.1

/-- Joint continuity of `D` on `[0, A_max] × [0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.continuousOn_D
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn D.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hsol.2.2.2.1

/-- Joint continuity of `ρ` on `[0, A_max] × [0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.continuousOn_ρ
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ) :
    ContinuousOn ρ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hsol.2.2.2.2.1

/-- Initial condition `S a 0 = S₀ a` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.S_init
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) : S a 0 = S₀ a :=
  hsol.2.2.2.2.2.1 a ha

/-- Initial condition `I a 0 = I₀ a` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.I_init
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) : I a 0 = I₀ a :=
  hsol.2.2.2.2.2.2.1 a ha

/-- Initial condition `R a 0 = R₀ a` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.R_init
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) : R a 0 = R₀ a :=
  hsol.2.2.2.2.2.2.2.1 a ha

/-- Initial condition `D a 0 = D₀ a` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.D_init
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) : D a 0 = D₀ a :=
  hsol.2.2.2.2.2.2.2.2.1 a ha

/-- Initial condition `ρ a 0 = ρ₀ a` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.ρ_init
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) : ρ a 0 = ρ₀ a :=
  hsol.2.2.2.2.2.2.2.2.2.1 a ha

/-- Time derivative of `S a` within `[0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.hasDeriv_S
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ S a τ) (-newlyInfected α V A_max S I ρ a t) (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.1 a ha t ht

/-- Time derivative of `I a` within `[0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.hasDeriv_I
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ I a τ)
      (newlyInfected α V A_max S I ρ a t -
        (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ) -
        (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ))
      (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.1 a ha t ht

/-- Time derivative of `R a` within `[0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.hasDeriv_R
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ R a τ)
      (∫ ζ in (0 : ℝ)..t, r a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
      (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha t ht

/-- Time derivative of `D a` within `[0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.hasDeriv_D
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ D a τ)
      (∫ ζ in (0 : ℝ)..t, d a (t - ζ) * newlyInfected α V A_max S I ρ a ζ)
      (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha t ht

/-- Time derivative of `ρ a` within `[0, T]` from `IsAgeEpidemicSolution`. -/
theorem IsAgeEpidemicSolution.hasDeriv_ρ
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ρ a τ) (P (m I a t) * (1 - ρ a t)) (Set.Icc 0 T) t :=
  hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ha t ht

/-- Joint continuity on `[0, A_max] × [0, T]` of `newlyInfected` along a solution. -/
theorem IsAgeEpidemicSolution.continuousOn_newlyInfected
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max)) :
    ContinuousOn (Function.uncurry (newlyInfected α V A_max S I ρ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  Papers.arxiv_2404_00365.continuousOn_newlyInfected hα_cont hV_cont
    hsol.continuousOn_S hsol.continuousOn_I hsol.continuousOn_ρ

private lemma continuousOn_slice_right {A_max T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) :
    ContinuousOn (fun τ ↦ F a τ) (Set.Icc 0 T) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _τ hτ ↦ ⟨ha, hτ⟩

private lemma volterra_sub_init_eq {A_max T : ℝ} {F k : ℝ → ℝ → ℝ} {F₀ : ℝ → ℝ}
    (hF_cont : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hF_init : ∀ a ∈ Set.Icc 0 A_max, F a 0 = F₀ a)
    (hk_cont : ContinuousOn k.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {J : ℝ → ℝ → ℝ} (hJ_cont : ContinuousOn J.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hF_deriv : ∀ a ∈ Set.Icc 0 A_max, ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun x ↦ F a x) (∫ ζ in (0 : ℝ)..τ, k a (τ - ζ) * J a ζ)
        (Set.Icc 0 T) τ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    F a t - F₀ a = ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, k a (ζ - ξ) * J a ξ := by
  have hconv := continuousOn_volterraConv hk_cont hJ_cont
  have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc (continuousOn_slice_right hF_cont ha)
    (continuousOn_slice_right hconv ha) (hF_deriv a ha) ht
  rw [hF_init a ha] at h1
  exact h1.symm

/-- Cumulative newly infected integral identity:
`∫ ζ in 0..t, newlyInfected α V A_max S I ρ a ζ =`
`(I a t - I₀ a) + (R a t - R₀ a) + (D a t - D₀ a)`. -/
theorem IsAgeEpidemicSolution.integral_newlyInfected_eq
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ ζ in (0 : ℝ)..t, newlyInfected α V A_max S I ρ a ζ) =
      (I a t - I₀ a) + (R a t - R₀ a) + (D a t - D₀ a) := by
  have hJ_cont := hsol.continuousOn_newlyInfected hα_cont hV_cont
  have hR := volterra_sub_init_eq hsol.continuousOn_R (fun _ h ↦ hsol.R_init h) hr_cont hJ_cont
    (fun _ h1 _ h2 ↦ hsol.hasDeriv_R h1 h2) ha ht
  have hD := volterra_sub_init_eq hsol.continuousOn_D (fun _ h ↦ hsol.D_init h) hd_cont hJ_cont
    (fun _ h1 _ h2 ↦ hsol.hasDeriv_D h1 h2) ha ht
  have hconv_r := continuousOn_slice_right (continuousOn_volterraConv hr_cont hJ_cont) ha
  have hconv_d := continuousOn_slice_right (continuousOn_volterraConv hd_cont hJ_cont) ha
  have hJ_slice := continuousOn_slice_right hJ_cont ha
  have hI_rhs_cont : ContinuousOn (fun ζ ↦
      newlyInfected α V A_max S I ρ a ζ -
        (∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ) -
        (∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ))
      (Set.Icc 0 T) :=
    (hJ_slice.sub hconv_r).sub hconv_d
  have hI := integral_eq_sub_of_hasDerivWithinAt_Icc
    (continuousOn_slice_right hsol.continuousOn_I ha) hI_rhs_cont
    (fun _ hτ ↦ hsol.hasDeriv_I ha hτ) ht
  rw [hsol.I_init ha] at hI
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hiJ : IntervalIntegrable (fun ζ ↦ newlyInfected α V A_max S I ρ a ζ) volume 0 t :=
    (hJ_slice.mono hsub_uIcc).intervalIntegrable
  have hiR : IntervalIntegrable
      (fun ζ ↦ ∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ) volume 0 t :=
    (hconv_r.mono hsub_uIcc).intervalIntegrable
  have hiD : IntervalIntegrable
      (fun ζ ↦ ∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ) volume 0 t :=
    (hconv_d.mono hsub_uIcc).intervalIntegrable
  rw [intervalIntegral.integral_sub (hiJ.sub hiR) hiD, intervalIntegral.integral_sub hiJ hiR,
    ← hR, ← hD] at hI
  linarith

/-- Conservation of total population within each age group `a ∈ [0, A_max]` for `t ∈ [0, T]`:
`S a t + I a t + R a t + D a t = S₀ a + I₀ a + R₀ a + D₀ a`. -/
theorem IsAgeEpidemicSolution.total_population_eq
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S a t + I a t + R a t + D a t = S₀ a + I₀ a + R₀ a + D₀ a := by
  let N : ℝ → ℝ := fun τ ↦ S a τ + I a τ + R a τ + D a τ
  have hN_cont : ContinuousOn N (Set.Icc 0 T) :=
    (((continuousOn_slice_right hsol.continuousOn_S ha).add
      (continuousOn_slice_right hsol.continuousOn_I ha)).add
      (continuousOn_slice_right hsol.continuousOn_R ha)).add
      (continuousOn_slice_right hsol.continuousOn_D ha)
  have hN_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt N 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    have hsum := (((hsol.hasDeriv_S ha hτ).fun_add (hsol.hasDeriv_I ha hτ)).fun_add
      (hsol.hasDeriv_R ha hτ)).fun_add (hsol.hasDeriv_D ha hτ)
    convert hsum using 1
    ring
  have hconst := eq_of_hasDerivWithinAt_zero_Icc hN_cont hN_deriv t ht
  dsimp only [N] at hconst
  rw [hsol.S_init ha, hsol.I_init ha, hsol.R_init ha, hsol.D_init ha] at hconst
  exact hconst

/-- Conservation of total population when initial recovered and dead compartments vanish:
`S a t + I a t + R a t + D a t = S₀ a + I₀ a`. -/
theorem IsAgeEpidemicSolution.total_population_eq_of_zero
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hR₀ : R₀ a = 0) (hD₀ : D₀ a = 0) :
    S a t + I a t + R a t + D a t = S₀ a + I₀ a := by
  rw [hsol.total_population_eq ha ht, hR₀, hD₀, add_zero, add_zero]

end Projections

end ModelFormulation

/-! ### Section 3.1: Banach Contraction Fixed-Point Framework -/

section BanachContraction

/-- Contraction mapping predicate on a metric space `M` with contraction factor `r ∈ [0, 1)`. -/
def IsBanachContraction {M : Type*} [MetricSpace M] (r : ℝ) (f : M → M) : Prop :=
  0 ≤ r ∧ r < 1 ∧ ∀ x y : M, dist (f x) (f y) ≤ r * dist x y

/-- Definitional equality for `IsBanachContraction`. -/
theorem isBanachContraction_def {M : Type*} [MetricSpace M] (r : ℝ) (f : M → M) :
    IsBanachContraction r f ↔ 0 ≤ r ∧ r < 1 ∧ ∀ x y : M, dist (f x) (f y) ≤ r * dist x y :=
  Iff.rfl

/-- Unfolding lemma for `IsBanachContraction`. -/
@[simp, grind =]
theorem isBanachContraction_iff {M : Type*} [MetricSpace M] (r : ℝ) (f : M → M) :
    IsBanachContraction r f ↔ 0 ≤ r ∧ r < 1 ∧ ∀ x y : M, dist (f x) (f y) ≤ r * dist x y :=
  Iff.rfl

/-- Banach fixed-point theorem: every contraction mapping on a nonempty complete metric space
admits a unique fixed point. -/
theorem banach_contraction_fixedPoint {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {r : ℝ} {f : M → M} (hf : IsBanachContraction r f) :
    ∃! x : M, f x = x := by
  rcases hf with ⟨hr0, hr1, hlip⟩
  let k : NNReal := ⟨r, hr0⟩
  have hk1 : k < 1 := hr1
  have hcontr : ContractingWith k f := ⟨hk1, lipschitzWith_iff_dist_le_mul.mpr hlip⟩
  exact ⟨ContractingWith.fixedPoint f hcontr, hcontr.fixedPoint_isFixedPt,
    fun y hy ↦ hcontr.fixedPoint_unique hy⟩

end BanachContraction

/-! ### Section 3.2: Integrating-Factor Formulas, Positivity, and A Priori Bounds -/

section PositivityAndBounds

/-- Integrating-factor representation for the unvaccinated proportion `1 - g`:
if `g' = q * (1 - g)` within `[0, T]`, then `1 - g t = (1 - g 0) * exp (-∫ ζ in 0..t, q ζ)`. -/
theorem one_sub_rho_eq_of_hasDerivWithinAt {T : ℝ} {g q : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hq : ContinuousOn q (Set.Icc 0 T))
    (hg_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (q t * (1 - g t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, 1 - g t = (1 - g 0) * Real.exp (-∫ ζ in (0 : ℝ)..t, q ζ) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Q : ℝ → ℝ := fun τ ↦ ∫ ζ in (0 : ℝ)..τ, q ζ
  have hQ_cont : ContinuousOn Q (Set.Icc 0 T) := continuousOn_primitive_Icc hT hq
  let F : ℝ → ℝ := fun τ ↦ (1 - g τ) * Real.exp (Q τ)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    (continuousOn_const.sub hg).mul (Real.continuous_exp.comp_continuousOn hQ_cont)
  have hF_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt (fun x ↦ 1 - g x) (-(q τ * (1 - g τ))) (Set.Icc 0 T) τ := by
      convert (hasDerivWithinAt_const τ (Set.Icc 0 T) (1 : ℝ)).sub (hg_deriv τ hτ) using 1
      ring
    have h2 : HasDerivWithinAt (fun x ↦ Real.exp (Q x)) (Real.exp (Q τ) * q τ)
        (Set.Icc 0 T) τ :=
      (integral_hasDerivWithinAt_right_Icc hT hq hτ).exp
    convert h1.mul h2 using 1
    ring
  have hconst := eq_of_hasDerivWithinAt_zero_Icc hF_cont hF_deriv t ht
  have hQ0 : Q 0 = 0 := intervalIntegral.integral_same
  have h1 : (1 - g t) * Real.exp (Q t) = 1 - g 0 := by simpa [F, hQ0] using hconst
  calc
    1 - g t = ((1 - g t) * Real.exp (Q t)) * Real.exp (-Q t) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (1 - g 0) * Real.exp (-∫ ζ in (0 : ℝ)..t, q ζ) := by rw [h1]

/-- Integrating-factor representation for the linear homogeneous equation `s' = -h * s` within
`[0, T]`: `s t = s 0 * exp (-∫ ζ in 0..t, h ζ)`. -/
theorem susceptible_eq_of_hasDerivWithinAt {T : ℝ} {s h : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 T)) (hh : ContinuousOn h (Set.Icc 0 T))
    (hs_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt s (-h t * s t) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, s t = s 0 * Real.exp (-∫ ζ in (0 : ℝ)..t, h ζ) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let H : ℝ → ℝ := fun τ ↦ ∫ ζ in (0 : ℝ)..τ, h ζ
  have hH_cont : ContinuousOn H (Set.Icc 0 T) := continuousOn_primitive_Icc hT hh
  let F : ℝ → ℝ := fun τ ↦ s τ * Real.exp (H τ)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    hs.mul (Real.continuous_exp.comp_continuousOn hH_cont)
  have hF_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    have h2 : HasDerivWithinAt (fun x ↦ Real.exp (H x)) (Real.exp (H τ) * h τ)
        (Set.Icc 0 T) τ :=
      (integral_hasDerivWithinAt_right_Icc hT hh hτ).exp
    convert (hs_deriv τ hτ).mul h2 using 1
    ring
  have hconst := eq_of_hasDerivWithinAt_zero_Icc hF_cont hF_deriv t ht
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have h1 : s t * Real.exp (H t) = s 0 := by simpa [F, hH0] using hconst
  calc
    s t = (s t * Real.exp (H t)) * Real.exp (-H t) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = s 0 * Real.exp (-∫ ζ in (0 : ℝ)..t, h ζ) := by rw [h1]

variable {A_max T : ℝ} {α V S₀ I₀ R₀ D₀ ρ₀ : ℝ → ℝ}
  {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ}
  {S I R D ρ : ℝ → ℝ → ℝ}

/-- Invariance of `[0, 1]` for the vaccinated proportion `ρ(a, t)` when `P(m(I)(a, t)) ≥ 0`
and `ρ₀(a) ∈ [0, 1]`. -/
theorem IsAgeEpidemicSolution.rho_bounds
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hPm_cont : ContinuousOn (Function.uncurry fun a t ↦ P (m I a t))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hPm_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ P (m I a t))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1) :
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ ρ a t ∧ ρ a t ≤ 1 := by
  intro a ha t ht
  have hrep := one_sub_rho_eq_of_hasDerivWithinAt
    (continuousOn_slice_right hsol.continuousOn_ρ ha)
    (continuousOn_slice_right hPm_cont ha)
    (fun _ hτ ↦ hsol.hasDeriv_ρ ha hτ) t ht
  rw [hsol.ρ_init ha] at hrep
  have h01 := hρ₀ a ha
  have hexp_pos : 0 < Real.exp (-∫ ζ in (0 : ℝ)..t, P (m I a ζ)) := Real.exp_pos _
  have hint_nonneg : 0 ≤ ∫ ζ in (0 : ℝ)..t, P (m I a ζ) :=
    intervalIntegral.integral_nonneg ht.1 fun ζ hζ ↦
      hPm_nonneg a ha ζ ⟨hζ.1, hζ.2.trans ht.2⟩
  have hexp_le : Real.exp (-∫ ζ in (0 : ℝ)..t, P (m I a ζ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nonneg)
  have hsub_nonneg : 0 ≤ 1 - ρ a t := by
    rw [hrep]
    exact mul_nonneg (sub_nonneg.mpr h01.2) hexp_pos.le
  have hsub_le : 1 - ρ a t ≤ 1 := by
    rw [hrep]
    calc
      (1 - ρ₀ a) * Real.exp (-∫ ζ in (0 : ℝ)..t, P (m I a ζ))
          ≤ 1 * 1 := mul_le_mul (by linarith [h01.1]) hexp_le hexp_pos.le zero_le_one
      _ = 1 := one_mul 1
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of the susceptible compartment `S(a, t)` on `[0, A_max] × [0, T]` when
`S₀(a) ≥ 0`. -/
theorem IsAgeEpidemicSolution.susceptible_nonneg
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a) :
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ S a t := by
  intro a ha t ht
  have hA : 0 ≤ A_max := ha.1.trans ha.2
  have hVI : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 * I p.1 p.2)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    (hV_cont.comp continuousOn_fst (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 T)
      fun _ hp ↦ hp.1).mul hsol.continuousOn_I
  have hint_cont : ContinuousOn (fun τ ↦ ∫ y in (0 : ℝ)..A_max, V y * I y τ) (Set.Icc 0 T) :=
    continuousOn_integral_left_of_nonneg hA hVI
  let h : ℝ → ℝ := fun τ ↦ α a * (1 - ρ a τ) * ∫ y in (0 : ℝ)..A_max, V y * I y τ
  have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_slice_right hsol.continuousOn_ρ ha))).mul hint_cont
  have hs_deriv : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun x ↦ S a x) (-h τ * S a τ) (Set.Icc 0 T) τ := by
    intro τ hτ
    convert hsol.hasDeriv_S ha hτ using 1
    simp only [h, newlyInfected_apply]
    ring
  have hrep := susceptible_eq_of_hasDerivWithinAt
    (continuousOn_slice_right hsol.continuousOn_S ha) hh_cont hs_deriv t ht
  rw [hrep, hsol.S_init ha]
  exact mul_nonneg (hS₀_nonneg a ha) (Real.exp_pos _).le

private lemma infected_eq_of_sub_eq
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hR_sub : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      R a t - R₀ a =
        ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ)
    (hD_sub : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      D a t - D₀ a =
        ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    I a t = I₀ a + ∫ ζ in (0 : ℝ)..t,
      (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) * newlyInfected α V A_max S I ρ a ζ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hJ_cont := hsol.continuousOn_newlyInfected hα_cont hV_cont
  have hJ_slice := continuousOn_slice_right hJ_cont ha
  have hr_slice := continuousOn_slice_right hr_cont ha
  have hd_slice := continuousOn_slice_right hd_cont ha
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hswap_r := integral_integral_sub_swap ht.1 (hr_slice.mono hsub_t) (hJ_slice.mono hsub_t)
  have hswap_d := integral_integral_sub_swap ht.1 (hd_slice.mono hsub_t) (hJ_slice.mono hsub_t)
  have hcons := hsol.integral_newlyInfected_eq hα_cont hV_cont hr_cont hd_cont ha ht
  have hR_eq : R a t - R₀ a =
      ∫ ζ in (0 : ℝ)..t, (∫ τ in ζ..t, r a (τ - ζ)) * newlyInfected α V A_max S I ρ a ζ :=
    (hR_sub a ha t ht).trans hswap_r
  have hD_eq : D a t - D₀ a =
      ∫ ζ in (0 : ℝ)..t, (∫ τ in ζ..t, d a (τ - ζ)) * newlyInfected α V A_max S I ρ a ζ :=
    (hD_sub a ha t ht).trans hswap_d
  have hprim_cont : ∀ {k : ℝ → ℝ}, ContinuousOn k (Set.Icc 0 T) →
      ContinuousOn (fun ζ ↦ ∫ τ in ζ..t, k (τ - ζ)) (Set.Icc 0 t) := by
    intro k hk
    let projT := Set.projIcc 0 T hT
    let kExt : ℝ → ℝ := fun s ↦ k (projT s)
    have hkExt : Continuous kExt :=
      hk.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projT s).2
    have hprim : Continuous fun ζ ↦ ∫ s in (0 : ℝ)..(t - ζ), kExt s := by
      have h1 : Continuous fun u ↦ ∫ s in (0 : ℝ)..u, kExt s :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (_ : ℝ) s ↦ kExt s)
          (hkExt.comp continuous_snd : Continuous (Function.uncurry fun (_ : ℝ) s ↦ kExt s))
          continuous_id
      exact h1.comp (continuous_const.sub continuous_id)
    refine hprim.continuousOn.congr fun ζ hζ ↦ ?_
    rw [integral_sub_left_eq ζ t k]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (sub_nonneg.mpr hζ.2)] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, by linarith [hζ.1, hs.2, ht.2]⟩
    simp [kExt, projT, Set.projIcc_of_mem hT hsT]
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 t := by rw [Set.uIcc_of_le ht.1]
  have hiJ : IntervalIntegrable (fun ζ ↦ newlyInfected α V A_max S I ρ a ζ) volume 0 t :=
    (hJ_slice.mono (hsub_uIcc.trans hsub_t)).intervalIntegrable
  have hir : IntervalIntegrable
      (fun ζ ↦ (∫ τ in ζ..t, r a (τ - ζ)) * newlyInfected α V A_max S I ρ a ζ) volume 0 t :=
    (((hprim_cont hr_slice).mul (hJ_slice.mono hsub_t)).mono hsub_uIcc).intervalIntegrable
  have hid : IntervalIntegrable
      (fun ζ ↦ (∫ τ in ζ..t, d a (τ - ζ)) * newlyInfected α V A_max S I ρ a ζ) volume 0 t :=
    (((hprim_cont hd_slice).mul (hJ_slice.mono hsub_t)).mono hsub_uIcc).intervalIntegrable
  have hcongr_integrand :
      (∫ ζ in (0 : ℝ)..t,
        (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) * newlyInfected α V A_max S I ρ a ζ) =
      ∫ ζ in (0 : ℝ)..t,
        (newlyInfected α V A_max S I ρ a ζ -
          (∫ τ in ζ..t, r a (τ - ζ)) * newlyInfected α V A_max S I ρ a ζ -
          (∫ τ in ζ..t, d a (τ - ζ)) * newlyInfected α V A_max S I ρ a ζ) := by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hζ
    have hir_ζ : IntervalIntegrable (fun τ ↦ r a (τ - ζ)) volume ζ t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hr_slice.comp (continuousOn_id.sub continuousOn_const) fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hζ.2] at hτ
      exact ⟨sub_nonneg.mpr hτ.1, by linarith [hζ.1, hτ.2, ht.2]⟩
    have hid_ζ : IntervalIntegrable (fun τ ↦ d a (τ - ζ)) volume ζ t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hd_slice.comp (continuousOn_id.sub continuousOn_const) fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hζ.2] at hτ
      exact ⟨sub_nonneg.mpr hτ.1, by linarith [hζ.1, hτ.2, ht.2]⟩
    rw [intervalIntegral.integral_add hir_ζ hid_ζ]
    ring
  rw [hcongr_integrand, intervalIntegral.integral_sub (hiJ.sub hir) hid,
    intervalIntegral.integral_sub hiJ hir, ← hR_eq, ← hD_eq, hcons]
  ring

private lemma infected_nonneg_of_kernel_rep (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hPm_cont : ContinuousOn (Function.uncurry fun a t ↦ P (m I a t))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hPm_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ P (m I a t))
    (hrep : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      I a t = I₀ a + ∫ ζ in (0 : ℝ)..t,
        (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) * newlyInfected α V A_max S I ρ a ζ) :
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ I a t := by
  have hS_nonneg := hsol.susceptible_nonneg hV_cont hS₀_nonneg
  have hρ_bounds := hsol.rho_bounds hPm_cont hPm_nonneg hρ₀
  let Ineg : ℝ → ℝ → ℝ := fun a t ↦ max (-I a t) 0
  let ψ : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..A_max, V y * Ineg y t
  have hIneg_cont : ContinuousOn Ineg.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hsol.continuousOn_I.neg.sup continuousOn_const
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    continuousOn_integral_left_of_nonneg hA
      ((hV_cont.comp continuousOn_fst (s := Set.Icc 0 A_max ×ˢ Set.Icc 0 T)
        fun _ hp ↦ hp.1).mul hIneg_cont)
  have hψ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ t := fun t _ht ↦
    intervalIntegral.integral_nonneg hA fun y hy ↦
      mul_nonneg (hV_nonneg y hy) (le_max_right _ _)
  have hnegJ_le : ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T,
      -newlyInfected α V A_max S I ρ a ζ ≤ α a * S a ζ * (1 - ρ a ζ) * ψ ζ := by
    intro a ha ζ hζ
    have hc_nonneg : 0 ≤ α a * S a ζ * (1 - ρ a ζ) :=
      mul_nonneg (mul_nonneg (hα_nonneg a ha) (hS_nonneg a ha ζ hζ))
        (sub_nonneg.mpr (hρ_bounds a ha ζ hζ).2)
    have hsubA : Set.uIcc 0 A_max ⊆ Set.Icc 0 A_max := by rw [Set.uIcc_of_le hA]
    have hI_slice : ContinuousOn (fun y ↦ I y ζ) (Set.Icc 0 A_max) :=
      hsol.continuousOn_I.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, hζ⟩
    have hi1 : IntervalIntegrable (fun y ↦ V y * (-I y ζ)) volume 0 A_max :=
      ((hV_cont.mul hI_slice.neg).mono hsubA).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y ↦ V y * Ineg y ζ) volume 0 A_max :=
      ((hV_cont.mul (hI_slice.neg.sup continuousOn_const)).mono hsubA).intervalIntegrable
    have hint_le : -(∫ y in (0 : ℝ)..A_max, V y * I y ζ) ≤ ψ ζ := by
      calc
        -(∫ y in (0 : ℝ)..A_max, V y * I y ζ)
            = ∫ y in (0 : ℝ)..A_max, -(V y * I y ζ) := intervalIntegral.integral_neg.symm
        _ = ∫ y in (0 : ℝ)..A_max, V y * (-I y ζ) := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          ring
        _ ≤ ∫ y in (0 : ℝ)..A_max, V y * Ineg y ζ :=
          intervalIntegral.integral_mono_on hA hi1 hi2 fun y hy ↦
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hV_nonneg y hy)
    calc
      -newlyInfected α V A_max S I ρ a ζ
          = (α a * S a ζ * (1 - ρ a ζ)) * (-(∫ y in (0 : ℝ)..A_max, V y * I y ζ)) := by
            rw [newlyInfected_apply]
            ring
      _ ≤ α a * S a ζ * (1 - ρ a ζ) * ψ ζ := mul_le_mul_of_nonneg_left hint_le hc_nonneg
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  obtain ⟨MS, hMS⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hsol.continuousOn_S
  have h0A : (0 : ℝ) ∈ Set.Icc 0 A_max := ⟨le_rfl, hA⟩
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hMα0 : 0 ≤ Mα := (norm_nonneg (α 0)).trans (hMα 0 h0A)
  have hMS0 : 0 ≤ MS := (norm_nonneg (S.uncurry (0, 0))).trans (hMS (0, 0) ⟨h0A, h0T⟩)
  have hJ_cont := hsol.continuousOn_newlyInfected hα_cont hV_cont
  have hIneg_bound : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      Ineg a t ≤ (Mα * MS) * ∫ ζ in (0 : ℝ)..t, ψ ζ := by
    intro a ha t ht
    have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 t := by rw [Set.uIcc_of_le ht.1]
    have hK_bounds : ∀ ζ ∈ Set.Icc 0 t,
        0 ≤ 1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ)) ∧
        1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ)) ≤ 1 := by
      intro ζ hζ
      have hnonneg : 0 ≤ ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ)) := by
        refine intervalIntegral.integral_nonneg hζ.2 fun τ hτ ↦ ?_
        have hsubT : τ - ζ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hτ.1, by linarith [hζ.1, hτ.2, ht.2]⟩
        exact add_nonneg (hr_nonneg a ha (τ - ζ) hsubT) (hd_nonneg a ha (τ - ζ) hsubT)
      have hle1 : ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ)) ≤ 1 := by
        rcases hζ.2.eq_or_lt with rfl | hlt
        · simp
        · exact hcond a ha ζ (hsub_t hζ) t ⟨hlt, ht.2⟩
      exact ⟨sub_nonneg.mpr hle1, by linarith⟩
    have hi1 : IntervalIntegrable
        (fun ζ ↦ (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) *
          (-newlyInfected α V A_max S I ρ a ζ)) volume 0 t := by
      have hker : ContinuousOn
          (fun ζ ↦ 1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) (Set.Icc 0 t) := by
        let projT := Set.projIcc 0 T hT
        let rd : ℝ → ℝ := fun s ↦ r a (projT s) + d a (projT s)
        have hrd : Continuous rd :=
          ((continuousOn_slice_right hr_cont ha).add
            (continuousOn_slice_right hd_cont ha)).comp_continuous
              (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projT s).2
        have hprim : Continuous fun ζ ↦ ∫ s in (0 : ℝ)..(t - ζ), rd s :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (f := fun (_ : ℝ) s ↦ rd s)
            (hrd.comp continuous_snd : Continuous (Function.uncurry fun (_ : ℝ) s ↦ rd s))
            continuous_id).comp (continuous_const.sub continuous_id)
        refine continuousOn_const.sub (hprim.continuousOn.congr fun ζ hζ ↦ ?_)
        rw [integral_sub_left_eq ζ t (fun s ↦ r a s + d a s)]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (sub_nonneg.mpr hζ.2)] at hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, by linarith [hζ.1, hs.2, ht.2]⟩
        simp [rd, projT, Set.projIcc_of_mem hT hsT]
      exact ((hker.mul ((continuousOn_slice_right hJ_cont ha).neg.mono hsub_t)).mono
        hsub_uIcc).intervalIntegrable
    have hi2 : IntervalIntegrable (fun ζ ↦ (Mα * MS) * ψ ζ) volume 0 t :=
      ((continuousOn_const.mul (hψ_cont.mono hsub_t)).mono hsub_uIcc).intervalIntegrable
    have hpoint : ∀ ζ ∈ Set.Icc 0 t,
        (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) *
          (-newlyInfected α V A_max S I ρ a ζ) ≤ (Mα * MS) * ψ ζ := by
      intro ζ hζ
      have hζT : ζ ∈ Set.Icc 0 T := hsub_t hζ
      have hK := hK_bounds ζ hζ
      have hψζ := hψ_nonneg ζ hζT
      have h1subρ : 1 - ρ a ζ ≤ 1 := by linarith [(hρ_bounds a ha ζ hζT).1]
      have hα_le : α a ≤ Mα := (Real.norm_eq_abs (α a) ▸ le_abs_self (α a)).trans (hMα a ha)
      have hS_le : S a ζ ≤ MS :=
        (Real.norm_eq_abs (S a ζ) ▸ le_abs_self (S a ζ)).trans (hMS (a, ζ) ⟨ha, hζT⟩)
      have hc0 : 0 ≤ α a * S a ζ * (1 - ρ a ζ) * ψ ζ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hα_nonneg a ha) (hS_nonneg a ha ζ hζT))
          (sub_nonneg.mpr (hρ_bounds a ha ζ hζT).2)) hψζ
      have hprod_le : α a * S a ζ * (1 - ρ a ζ) * ψ ζ ≤ (Mα * MS) * ψ ζ := by
        have h1 : α a * S a ζ ≤ Mα * MS :=
          mul_le_mul hα_le hS_le (hS_nonneg a ha ζ hζT) hMα0
        have h2 : α a * S a ζ * (1 - ρ a ζ) ≤ Mα * MS :=
          calc
            α a * S a ζ * (1 - ρ a ζ)
                ≤ (Mα * MS) * 1 :=
                  mul_le_mul h1 h1subρ (sub_nonneg.mpr (hρ_bounds a ha ζ hζT).2)
                    (mul_nonneg hMα0 hMS0)
            _ = Mα * MS := mul_one _
        exact mul_le_mul_of_nonneg_right h2 hψζ
      calc
        (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) * (-newlyInfected α V A_max S I ρ a ζ)
            ≤ (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) *
                (α a * S a ζ * (1 - ρ a ζ) * ψ ζ) :=
              mul_le_mul_of_nonneg_left (hnegJ_le a ha ζ hζT) hK.1
        _ ≤ 1 * (α a * S a ζ * (1 - ρ a ζ) * ψ ζ) :=
              mul_le_mul_of_nonneg_right hK.2 hc0
        _ = α a * S a ζ * (1 - ρ a ζ) * ψ ζ := one_mul _
        _ ≤ (Mα * MS) * ψ ζ := hprod_le
    have hnegI_le : -I a t ≤ (Mα * MS) * ∫ ζ in (0 : ℝ)..t, ψ ζ := by
      have hrep_neg : -I a t = -I₀ a + ∫ ζ in (0 : ℝ)..t,
          (1 - ∫ τ in ζ..t, (r a (τ - ζ) + d a (τ - ζ))) *
            (-newlyInfected α V A_max S I ρ a ζ) := by
        rw [hrep a ha t ht, neg_add, ← intervalIntegral.integral_neg]
        congr 1
        refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
        ring
      have hint_mono := intervalIntegral.integral_mono_on ht.1 hi1 hi2 hpoint
      rw [intervalIntegral.integral_const_mul] at hint_mono
      linarith [hI₀_nonneg a ha]
    have hrhs_nonneg : 0 ≤ (Mα * MS) * ∫ ζ in (0 : ℝ)..t, ψ ζ :=
      mul_nonneg (mul_nonneg hMα0 hMS0)
        (intervalIntegral.integral_nonneg ht.1 fun ζ hζ ↦ hψ_nonneg ζ (hsub_t hζ))
    exact max_le hnegI_le hrhs_nonneg
  let L : ℝ := (Mα * MS) * ∫ y in (0 : ℝ)..A_max, V y
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hMα0 hMS0)
    (intervalIntegral.integral_nonneg hA fun y hy ↦ hV_nonneg y hy)
  have hgronwall_hyp : ∀ t ∈ Set.Icc 0 T, ψ t ≤ 0 + L * ∫ ζ in (0 : ℝ)..t, ψ ζ := by
    intro t ht
    have hsubA : Set.uIcc 0 A_max ⊆ Set.Icc 0 A_max := by rw [Set.uIcc_of_le hA]
    have hI_slice : ContinuousOn (fun y ↦ I y t) (Set.Icc 0 A_max) :=
      hsol.continuousOn_I.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩
    have hi1 : IntervalIntegrable (fun y ↦ V y * Ineg y t) volume 0 A_max :=
      ((hV_cont.mul (hI_slice.neg.sup continuousOn_const)).mono hsubA).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun y ↦ V y * ((Mα * MS) * ∫ ζ in (0 : ℝ)..t, ψ ζ)) volume 0 A_max :=
      ((hV_cont.mul continuousOn_const).mono hsubA).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hA hi1 hi2 fun y hy ↦
      mul_le_mul_of_nonneg_left (hIneg_bound y hy t ht) (hV_nonneg y hy)
    rw [intervalIntegral.integral_mul_const] at hmono
    calc
      ψ t ≤ (∫ y in (0 : ℝ)..A_max, V y) * ((Mα * MS) * ∫ ζ in (0 : ℝ)..t, ψ ζ) := hmono
      _ = 0 + L * ∫ ζ in (0 : ℝ)..t, ψ ζ := by simp only [L]; ring
  have hψ_le_zero := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont hL0 hgronwall_hyp
  have hψ_eq_zero : ∀ t ∈ Set.Icc 0 T, ψ t = 0 := fun t ht ↦
    le_antisymm (by simpa using hψ_le_zero t ht) (hψ_nonneg t ht)
  intro a ha t ht
  have hint0 : (∫ ζ in (0 : ℝ)..t, ψ ζ) = 0 := by
    have hcongr : (∫ ζ in (0 : ℝ)..t, ψ ζ) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun ζ hζ ↦ by
        rw [Set.uIcc_of_le ht.1] at hζ
        exact hψ_eq_zero ζ ⟨hζ.1, hζ.2.trans ht.2⟩
    simpa using hcongr
  have hIneg0 : Ineg a t ≤ 0 := by
    have h := hIneg_bound a ha t ht
    rwa [hint0, mul_zero] at h
  linarith [le_max_left (-I a t) 0]

/-- Nonnegativity of the infected compartment `I(a, t)` on `[0, A_max] × [0, T]` under
`SubunitaryRecoveryDeath` and zero initial recovered/dead counts (via Grönwall's inequality on
`max (-I(a, t)) 0`). -/
theorem IsAgeEpidemicSolution.infected_nonneg (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hPm_cont : ContinuousOn (Function.uncurry fun a t ↦ P (m I a t))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hPm_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ P (m I a t))
    (hR₀ : ∀ a ∈ Set.Icc 0 A_max, R₀ a = 0)
    (hD₀ : ∀ a ∈ Set.Icc 0 A_max, D₀ a = 0) :
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ I a t := by
  have hJ_cont := hsol.continuousOn_newlyInfected hα_cont hV_cont
  have hR_sub : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      R a t - R₀ a =
        ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ :=
    fun a ha t ht ↦ by
      have h := volterra_sub_init_eq hsol.continuousOn_R (fun _ h ↦ hsol.R_init h) hr_cont hJ_cont
        (fun _ h1 _ h2 ↦ hsol.hasDeriv_R h1 h2) ha ht
      simpa [hR₀ a ha] using h
  have hD_sub : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      D a t - D₀ a =
        ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ :=
    fun a ha t ht ↦ by
      have h := volterra_sub_init_eq hsol.continuousOn_D (fun _ h ↦ hsol.D_init h) hd_cont hJ_cont
        (fun _ h1 _ h2 ↦ hsol.hasDeriv_D h1 h2) ha ht
      simpa [hD₀ a ha] using h
  refine infected_nonneg_of_kernel_rep hA hT hsol hα_cont hα_nonneg hV_cont hV_nonneg
    hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_nonneg hI₀_nonneg hρ₀ hPm_cont hPm_nonneg ?_
  intro a ha t ht
  exact infected_eq_of_sub_eq hsol hα_cont hV_cont hr_cont hd_cont hR_sub hD_sub ha ht

/-- Positivity and uniform a priori bounds for general nonnegative initial data `R₀, D₀ ≥ 0`:
each of `S, I, R, D` remains in `[0, S₀(a) + I₀(a) + R₀(a) + D₀(a)]` and `ρ` remains in
`[0, 1]`. -/
theorem IsAgeEpidemicSolution.bounds_general (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hRD₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ R₀ a ∧ 0 ≤ D₀ a)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hPm_cont : ContinuousOn (Function.uncurry fun a t ↦ P (m I a t))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hPm_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ P (m I a t)) :
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      (0 ≤ S a t ∧ S a t ≤ S₀ a + I₀ a + R₀ a + D₀ a) ∧
      (0 ≤ I a t ∧ I a t ≤ S₀ a + I₀ a + R₀ a + D₀ a) ∧
      (0 ≤ R a t ∧ R a t ≤ S₀ a + I₀ a + R₀ a + D₀ a) ∧
      (0 ≤ D a t ∧ D a t ≤ S₀ a + I₀ a + R₀ a + D₀ a) ∧
      (0 ≤ ρ a t ∧ ρ a t ≤ 1) := by
  have hJ_cont := hsol.continuousOn_newlyInfected hα_cont hV_cont
  have hR_sub : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      R a t - R₀ a =
        ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ :=
    fun a ha t ht ↦ volterra_sub_init_eq hsol.continuousOn_R (fun _ h ↦ hsol.R_init h)
      hr_cont hJ_cont (fun _ h1 _ h2 ↦ hsol.hasDeriv_R h1 h2) ha ht
  have hD_sub : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      D a t - D₀ a =
        ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ :=
    fun a ha t ht ↦ volterra_sub_init_eq hsol.continuousOn_D (fun _ h ↦ hsol.D_init h)
      hd_cont hJ_cont (fun _ h1 _ h2 ↦ hsol.hasDeriv_D h1 h2) ha ht
  have hS_nonneg := hsol.susceptible_nonneg hV_cont hS₀_nonneg
  have hρ := hsol.rho_bounds hPm_cont hPm_nonneg hρ₀
  have hI_nonneg := infected_nonneg_of_kernel_rep hA hT hsol hα_cont hα_nonneg hV_cont hV_nonneg
    hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_nonneg hI₀_nonneg hρ₀ hPm_cont hPm_nonneg
    fun a ha t ht ↦ infected_eq_of_sub_eq hsol hα_cont hV_cont hr_cont hd_cont hR_sub hD_sub ha ht
  have hJ_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      0 ≤ newlyInfected α V A_max S I ρ a t := by
    intro a ha t ht
    rw [newlyInfected_apply]
    refine mul_nonneg (mul_nonneg (mul_nonneg (hα_nonneg a ha) (hS_nonneg a ha t ht))
      (sub_nonneg.mpr (hρ a ha t ht).2)) ?_
    exact intervalIntegral.integral_nonneg hA fun y hy ↦
      mul_nonneg (hV_nonneg y hy) (hI_nonneg y hy t ht)
  intro a ha t ht
  have hR_nonneg : 0 ≤ R a t := by
    have hint : 0 ≤ ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
        r a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ := by
      refine intervalIntegral.integral_nonneg ht.1 fun ζ hζ ↦
        intervalIntegral.integral_nonneg hζ.1 fun ξ hξ ↦ ?_
      have hsubT : ζ - ξ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hζ.2, ht.2]⟩
      exact mul_nonneg (hr_nonneg a ha (ζ - ξ) hsubT)
        (hJ_nonneg a ha ξ ⟨hξ.1, hξ.2.trans (hζ.2.trans ht.2)⟩)
    linarith [hR_sub a ha t ht, (hRD₀_nonneg a ha).1]
  have hD_nonneg : 0 ≤ D a t := by
    have hint : 0 ≤ ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ,
        d a (ζ - ξ) * newlyInfected α V A_max S I ρ a ξ := by
      refine intervalIntegral.integral_nonneg ht.1 fun ζ hζ ↦
        intervalIntegral.integral_nonneg hζ.1 fun ξ hξ ↦ ?_
      have hsubT : ζ - ξ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1, hζ.2, ht.2]⟩
      exact mul_nonneg (hd_nonneg a ha (ζ - ξ) hsubT)
        (hJ_nonneg a ha ξ ⟨hξ.1, hξ.2.trans (hζ.2.trans ht.2)⟩)
    linarith [hD_sub a ha t ht, (hRD₀_nonneg a ha).2]
  have hS := hS_nonneg a ha t ht
  have hI := hI_nonneg a ha t ht
  have hcons := hsol.total_population_eq ha ht
  refine ⟨⟨hS, by linarith⟩, ⟨hI, by linarith⟩, ⟨hR_nonneg, by linarith⟩,
    ⟨hD_nonneg, by linarith⟩, hρ a ha t ht⟩

/-- Positivity and uniform a priori bounds when initial recovered and dead counts vanish:
each of `S, I, R, D` lies in `[0, S₀(a) + I₀(a)]` and `ρ` lies in `[0, 1]`. -/
theorem IsAgeEpidemicSolution.bounds_of_zero_recovered_dead (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (hsol : IsAgeEpidemicSolution A_max T α V S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hPm_cont : ContinuousOn (Function.uncurry fun a t ↦ P (m I a t))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hPm_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ P (m I a t))
    (hR₀ : ∀ a ∈ Set.Icc 0 A_max, R₀ a = 0)
    (hD₀ : ∀ a ∈ Set.Icc 0 A_max, D₀ a = 0) :
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      (0 ≤ S a t ∧ S a t ≤ S₀ a + I₀ a) ∧
      (0 ≤ I a t ∧ I a t ≤ S₀ a + I₀ a) ∧
      (0 ≤ R a t ∧ R a t ≤ S₀ a + I₀ a) ∧
      (0 ≤ D a t ∧ D a t ≤ S₀ a + I₀ a) ∧
      (0 ≤ ρ a t ∧ ρ a t ≤ 1) := by
  have hRD₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ R₀ a ∧ 0 ≤ D₀ a := fun a ha ↦
    ⟨by rw [hR₀ a ha], by rw [hD₀ a ha]⟩
  have hgen := hsol.bounds_general hA hT hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
    hd_cont hd_nonneg hcond hS₀_nonneg hI₀_nonneg hRD₀ hρ₀ hPm_cont hPm_nonneg
  intro a ha t ht
  simpa [hR₀ a ha, hD₀ a ha] using hgen a ha t ht

end PositivityAndBounds

end Papers.arxiv_2404_00365
