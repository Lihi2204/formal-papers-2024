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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_00365.BieleckiSpace
public import Papers.arxiv_2404_00365.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Age-Distributed Immuno-Epidemiological Model: Fixed-Point Operator

This module formalizes the decoupled integrating-factor fixed-point operator `F` and its
self-mapping invariance on the closed nonnegative epidemic domain (`\label{define_L}` in
Section 3.3) of Ghosh, Banerjee, and Volpert, *"An age-distributed immuno-epidemiological model
with information-based vaccination decision"* (`arXiv:2404.00365v1`).

## Main declarations

* Decoupled vaccinated and susceptible approximations:
  `rhoApprox`, `rhoApprox_def`, `rhoApprox_apply`, `rhoApprox_zero`, `one_sub_rhoApprox`,
  `rhoApprox_bounds`, `continuousOn_rhoApprox`, `hasDerivWithinAt_rhoApprox`,
  `effectiveInfectionApprox`, `effectiveInfectionApprox_def`, `effectiveInfectionApprox_apply`,
  `continuousOn_effectiveInfectionApprox`, `susceptibleApprox`, `susceptibleApprox_def`,
  `susceptibleApprox_apply`, `susceptibleApprox_zero`, `susceptibleApprox_nonneg`,
  `susceptibleApprox_le`, `continuousOn_susceptibleApprox`, `hasDerivWithinAt_susceptibleApprox`.
* Decoupled incidence, Volterra kernel operator, and fixed-point map:
  `newlyInfectedApprox`, `newlyInfectedApprox_def`, `newlyInfectedApprox_apply`,
  `newlyInfectedApprox_nonneg`, `continuousOn_newlyInfectedApprox`,
  `infectedKernelOp`, `infectedKernelOp_def`, `infectedKernelOp_apply`,
  `continuousOn_infectedKernelOp`, `fixedPointMapFun`, `fixedPointMapFun_def`,
  `fixedPointMapFun_apply`, `fixedPointMapFun_zero`, `continuousOn_fixedPointMapFun`,
  `hasDerivWithinAt_fixedPointMapFun`, `fixedPointMapFun_mem_bounds`,
  `fixedPointMap`, `fixedPointMap_eval`.

## Source correspondence

* Section 3.3 (`\eqref{eqn_mt}`–`\eqref{eqn_G}`, Lemma `\label{define_L}`):
  `rhoApprox`, `effectiveInfectionApprox`, `susceptibleApprox`, `newlyInfectedApprox`,
  `infectedKernelOp`, `fixedPointMapFun`, `fixedPointMapFun_mem_bounds`,
  `fixedPointMap`, `fixedPointMap_eval`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2404_00365

/-! ### Private Calculus and Volterra Helpers -/

section LocalHelpers

private lemma continuousOn_prod_fst_comp {A_max T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 A_max)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hf.comp continuousOn_fst fun _ hp ↦ hp.1

private lemma continuousOn_slice_right {A_max T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) :
    ContinuousOn (fun τ ↦ F a τ) (Set.Icc 0 T) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _τ hτ ↦ ⟨ha, hτ⟩

private lemma intervalIntegrable_on_sub_Icc {T b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable f volume 0 b :=
  (hf.mono (Set.uIcc_subset_Icc ⟨le_rfl, hb.1.trans hb.2⟩ hb)).intervalIntegrable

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

private lemma continuousOn_volterra_tail {T t : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun ξ ↦ ∫ ζ in ξ..t, k (ζ - ξ)) (Set.Icc 0 t) := by
  let projT := Set.projIcc 0 T hT
  let kExt : ℝ → ℝ := fun s ↦ k (projT s)
  have hkExt : Continuous kExt :=
    hk.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projT s).2
  have hprim : Continuous fun ξ ↦ ∫ s in (0 : ℝ)..(t - ξ), kExt s :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) s ↦ kExt s)
      (hkExt.comp continuous_snd : Continuous (Function.uncurry fun (_ : ℝ) s ↦ kExt s))
      continuous_id).comp (continuous_const.sub continuous_id)
  refine hprim.continuousOn.congr fun ξ hξ ↦ ?_
  rw [integral_sub_left_eq ξ t k]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (sub_nonneg.mpr hξ.2)] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, by linarith [hξ.1, hs.2, ht.2]⟩
  simp [kExt, projT, Set.projIcc_of_mem hT hsT]

private lemma integral_recovery_add_death_Icc_le_one {r d : ℝ → ℝ → ℝ} {A_max T : ℝ}
    (hcond : SubunitaryRecoveryDeath r d A_max T) {a : ℝ} (ha : a ∈ Set.Icc 0 A_max)
    {ξ t : ℝ} (hξ : ξ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hξt : ξ ≤ t) :
    ∫ τ in ξ..t, (r a (τ - ξ) + d a (τ - ξ)) ≤ 1 := by
  rcases hξt.eq_or_lt with rfl | hlt
  · simp
  · exact (subunitaryRecoveryDeath_iff r d A_max T).mp hcond a ha ξ hξ t ⟨hlt, ht.2⟩

end LocalHelpers

/-! ### Decoupled Integrating-Factor Approximations and Fixed-Point Operator -/

section FixedPointOperator

/-- Integrating-factor vaccinated proportion `ρ_Φ(a, t)` associated with an infected trajectory
`Φ`: `ρ_Φ(a, t) = 1 - (1 - ρ₀(a)) * exp (-∫ ζ in 0..t, P(m(Φ)(a, ζ)))`. -/
noncomputable def rhoApprox (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  1 - (1 - ρ₀ a) * Real.exp (-∫ ζ in (0 : ℝ)..t, P (m Φ a ζ))

/-- Definitional equality for `rhoApprox`. -/
theorem rhoApprox_def (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) :
    rhoApprox ρ₀ m P Φ =
      fun a t ↦ 1 - (1 - ρ₀ a) * Real.exp (-∫ ζ in (0 : ℝ)..t, P (m Φ a ζ)) :=
  rfl

/-- Pointwise evaluation lemma for `rhoApprox`. -/
@[simp, grind =]
theorem rhoApprox_apply (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    rhoApprox ρ₀ m P Φ a t =
      1 - (1 - ρ₀ a) * Real.exp (-∫ ζ in (0 : ℝ)..t, P (m Φ a ζ)) :=
  rfl

/-- Initial value `rhoApprox ρ₀ m P Φ a 0 = ρ₀ a` at `t = 0`. -/
theorem rhoApprox_zero (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a : ℝ) :
    rhoApprox ρ₀ m P Φ a 0 = ρ₀ a := by
  simp

/-- Closed-form exponential expression for the unvaccinated fraction `1 - rhoApprox`. -/
theorem one_sub_rhoApprox (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    1 - rhoApprox ρ₀ m P Φ a t =
      (1 - ρ₀ a) * Real.exp (-∫ ζ in (0 : ℝ)..t, P (m Φ a ζ)) := by
  simp [sub_sub_cancel]

/-- Bounds `0 ≤ ρ_Φ(a, t) ≤ 1` when `ρ₀(a) ∈ [0, 1]` and `P ≥ 0`. -/
theorem rhoApprox_bounds {A_max T : ℝ} {ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ rhoApprox ρ₀ m P Φ a t ∧ rhoApprox ρ₀ m P Φ a t ≤ 1 := by
  have h1sub := one_sub_rhoApprox ρ₀ m P Φ a t
  have hint_nonneg : 0 ≤ ∫ ζ in (0 : ℝ)..t, P (m Φ a ζ) :=
    intervalIntegral.integral_nonneg ht.1 fun ζ _ ↦ hP_nonneg _
  have hexp_pos : 0 < Real.exp (-∫ ζ in (0 : ℝ)..t, P (m Φ a ζ)) := Real.exp_pos _
  have hexp_le : Real.exp (-∫ ζ in (0 : ℝ)..t, P (m Φ a ζ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nonneg)
  have h01 := hρ₀ a ha
  have hsub0 : 0 ≤ 1 - rhoApprox ρ₀ m P Φ a t := by
    rw [h1sub]
    exact mul_nonneg (sub_nonneg.mpr h01.2) hexp_pos.le
  have hsub1 : 1 - rhoApprox ρ₀ m P Φ a t ≤ 1 := by
    rw [h1sub]
    exact (mul_le_mul (by linarith [h01.1]) hexp_le hexp_pos.le zero_le_one).trans_eq (one_mul 1)
  exact ⟨by linarith, by linarith⟩

/-- Joint continuity on `[0, A_max] × [0, T]` of `rhoApprox`. -/
theorem continuousOn_rhoApprox {A_max T : ℝ} {ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P) :
    ContinuousOn (Function.uncurry (rhoApprox ρ₀ m P Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
  have hPm : ContinuousOn (Function.uncurry fun a ζ ↦ P (m Φ a ζ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hP_cont.comp_continuousOn hmΦ
  have hint : ContinuousOn (Function.uncurry fun a t ↦ ∫ ζ in (0 : ℝ)..t, P (m Φ a ζ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_integral_right hPm
  exact continuousOn_const.sub ((continuousOn_const.sub (continuousOn_prod_fst_comp hρ₀_cont)).mul
    (Real.continuous_exp.comp_continuousOn hint.neg))

/-- Time derivative of `rhoApprox` within `[0, T]`. -/
theorem hasDerivWithinAt_rhoApprox {A_max T : ℝ} (hT : 0 ≤ T) {ρ₀ : ℝ → ℝ}
    {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ rhoApprox ρ₀ m P Φ a τ)
      (P (m Φ a t) * (1 - rhoApprox ρ₀ m P Φ a t)) (Set.Icc 0 T) t := by
  have hPm : ContinuousOn (Function.uncurry fun a τ ↦ P (m Φ a τ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hP_cont.comp_continuousOn hmΦ
  have hq : ContinuousOn (fun τ ↦ P (m Φ a τ)) (Set.Icc 0 T) :=
    continuousOn_slice_right hPm ha
  have hQ := (integral_hasDerivWithinAt_right_Icc hT hq ht).neg.exp.const_mul (1 - ρ₀ a)
  refine ((hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ)).fun_sub hQ).congr_deriv ?_
  simp only [rhoApprox_apply, Pi.neg_apply]
  ring

/-- Effective unvaccinated force factor `(1 - ρ_Φ(a, ξ)) * ∫_0^{A_max} V(y) Φ(y, ξ) dy` appearing
inside the integrating-factor exponent of `susceptibleApprox`. -/
noncomputable def effectiveInfectionApprox (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (V : ℝ → ℝ) (A_max : ℝ) (Φ : ℝ → ℝ → ℝ) (a ξ : ℝ) : ℝ :=
  (1 - rhoApprox ρ₀ m P Φ a ξ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ξ

/-- Definitional equality for `effectiveInfectionApprox`. -/
theorem effectiveInfectionApprox_def (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (V : ℝ → ℝ) (A_max : ℝ) (Φ : ℝ → ℝ → ℝ) :
    effectiveInfectionApprox ρ₀ m P V A_max Φ =
      fun a ξ ↦ (1 - rhoApprox ρ₀ m P Φ a ξ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ξ :=
  rfl

/-- Pointwise evaluation lemma for `effectiveInfectionApprox`. -/
@[simp, grind =]
theorem effectiveInfectionApprox_apply (ρ₀ : ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (V : ℝ → ℝ) (A_max : ℝ) (Φ : ℝ → ℝ → ℝ) (a ξ : ℝ) :
    effectiveInfectionApprox ρ₀ m P V A_max Φ a ξ =
      (1 - rhoApprox ρ₀ m P Φ a ξ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ξ :=
  rfl

/-- Joint continuity on `[0, A_max] × [0, T]` of `effectiveInfectionApprox`. -/
theorem continuousOn_effectiveInfectionApprox {A_max T : ℝ} (hA : 0 ≤ A_max)
    {V ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P) :
    ContinuousOn (Function.uncurry (effectiveInfectionApprox ρ₀ m P V A_max Φ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
  have hVΦ : ContinuousOn (Function.uncurry fun y ξ ↦ V y * Φ y ξ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    (continuousOn_prod_fst_comp hV_cont).mul hΦ_cont
  have hint : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..A_max, V y * Φ y p.2)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    (continuousOn_integral_left_of_nonneg hA hVΦ).comp continuousOn_snd fun _ hp ↦ hp.2
  exact (continuousOn_const.sub (continuousOn_rhoApprox hρ₀_cont hmΦ hP_cont)).mul hint

/-- Integrating-factor susceptible compartment `S_Φ(a, t)` associated with `Φ`. -/
noncomputable def susceptibleApprox (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  S₀ a * Real.exp (-α a * ∫ ζ in (0 : ℝ)..t,
    (1 - rhoApprox ρ₀ m P Φ a ζ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ζ)

/-- Definitional equality for `susceptibleApprox`. -/
theorem susceptibleApprox_def (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) :
    susceptibleApprox α V S₀ ρ₀ A_max m P Φ =
      fun a t ↦ S₀ a * Real.exp (-α a * ∫ ζ in (0 : ℝ)..t,
        (1 - rhoApprox ρ₀ m P Φ a ζ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ζ) :=
  rfl

/-- Pointwise evaluation lemma for `susceptibleApprox`. -/
@[simp, grind =]
theorem susceptibleApprox_apply (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t =
      S₀ a * Real.exp (-α a * ∫ ζ in (0 : ℝ)..t,
        (1 - rhoApprox ρ₀ m P Φ a ζ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ζ) :=
  rfl

/-- Initial value `susceptibleApprox α V S₀ ρ₀ A_max m P Φ a 0 = S₀ a` at `t = 0`. -/
theorem susceptibleApprox_zero (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a : ℝ) :
    susceptibleApprox α V S₀ ρ₀ A_max m P Φ a 0 = S₀ a := by
  simp

private lemma susceptibleApprox_eq_effective (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t =
      S₀ a * Real.exp (-α a * ∫ ζ in (0 : ℝ)..t,
        effectiveInfectionApprox ρ₀ m P V A_max Φ a ζ) :=
  rfl

/-- Nonnegativity of `susceptibleApprox` when `S₀(a) ≥ 0`. -/
theorem susceptibleApprox_nonneg {A_max : ℝ} {α V S₀ ρ₀ : ℝ → ℝ}
    {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A_max) (t : ℝ) :
    0 ≤ susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t :=
  mul_nonneg (hS₀_nonneg a ha) (Real.exp_pos _).le

/-- Upper bound `S_Φ(a, t) ≤ S₀(a)` under nonnegative parameters and `Φ ≥ 0`. -/
theorem susceptibleApprox_le {A_max T : ℝ} (hA : 0 ≤ A_max)
    {α V S₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (hΦ_nonneg : ∀ y ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T, 0 ≤ Φ y ζ)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t ≤ S₀ a := by
  have hint_nonneg : 0 ≤ ∫ ζ in (0 : ℝ)..t,
      (1 - rhoApprox ρ₀ m P Φ a ζ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ζ := by
    refine intervalIntegral.integral_nonneg ht.1 fun ζ hζ ↦ ?_
    have hζT : ζ ∈ Set.Icc 0 T := ⟨hζ.1, hζ.2.trans ht.2⟩
    exact mul_nonneg (sub_nonneg.mpr (rhoApprox_bounds hρ₀ hP_nonneg ha hζT).2)
      (intervalIntegral.integral_nonneg hA fun y hy ↦ mul_nonneg (hV_nonneg y hy)
        (hΦ_nonneg y hy ζ hζT))
  have hexp_le : Real.exp (-α a * ∫ ζ in (0 : ℝ)..t,
      (1 - rhoApprox ρ₀ m P Φ a ζ) * ∫ y in (0 : ℝ)..A_max, V y * Φ y ζ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα_nonneg a ha))
      hint_nonneg)
  simpa [susceptibleApprox_apply] using mul_le_of_le_one_right (hS₀_nonneg a ha) hexp_le

/-- Joint continuity on `[0, A_max] × [0, T]` of `susceptibleApprox`. -/
theorem continuousOn_susceptibleApprox {A_max T : ℝ} (hA : 0 ≤ A_max)
    {α V S₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P) :
    ContinuousOn (Function.uncurry (susceptibleApprox α V S₀ ρ₀ A_max m P Φ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
  have heff := continuousOn_effectiveInfectionApprox hA hV_cont hρ₀_cont hΦ_cont hmΦ hP_cont
  have hint : ContinuousOn (Function.uncurry fun a t ↦
      ∫ ζ in (0 : ℝ)..t, effectiveInfectionApprox ρ₀ m P V A_max Φ a ζ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_integral_right heff
  exact (continuousOn_prod_fst_comp hS₀_cont).mul
    (Real.continuous_exp.comp_continuousOn ((continuousOn_prod_fst_comp hα_cont).neg.mul hint))

/-- Newly infected rate `J_Φ(a, t)` associated with an infected trajectory `Φ`. -/
noncomputable def newlyInfectedApprox (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  newlyInfected α V A_max (susceptibleApprox α V S₀ ρ₀ A_max m P Φ) Φ
    (rhoApprox ρ₀ m P Φ) a t

/-- Definitional equality for `newlyInfectedApprox`. -/
theorem newlyInfectedApprox_def (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) :
    newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ =
      newlyInfected α V A_max (susceptibleApprox α V S₀ ρ₀ A_max m P Φ) Φ
        (rhoApprox ρ₀ m P Φ) :=
  rfl

/-- Pointwise evaluation lemma for `newlyInfectedApprox`. -/
@[simp, grind =]
theorem newlyInfectedApprox_apply (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a t =
      α a * susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t *
        (1 - rhoApprox ρ₀ m P Φ a t) * ∫ y in (0 : ℝ)..A_max, V y * Φ y t :=
  newlyInfected_apply _ _ _ _ _ _ _ _

private lemma newlyInfectedApprox_eq_effective (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a t =
      α a * S₀ a *
        (Real.exp (-α a * ∫ ζ in (0 : ℝ)..t, effectiveInfectionApprox ρ₀ m P V A_max Φ a ζ) *
          effectiveInfectionApprox ρ₀ m P V A_max Φ a t) := by
  rw [newlyInfectedApprox_apply, susceptibleApprox_eq_effective, effectiveInfectionApprox_apply]
  ring

/-- Time derivative of `susceptibleApprox` within `[0, T]`. -/
theorem hasDerivWithinAt_susceptibleApprox {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {α V S₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ susceptibleApprox α V S₀ ρ₀ A_max m P Φ a τ)
      (-newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a t) (Set.Icc 0 T) t := by
  have hg : ContinuousOn (fun τ ↦ effectiveInfectionApprox ρ₀ m P V A_max Φ a τ) (Set.Icc 0 T) :=
    continuousOn_slice_right
      (continuousOn_effectiveInfectionApprox hA hV_cont hρ₀_cont hΦ_cont hmΦ hP_cont) ha
  have hG :=
    ((integral_hasDerivWithinAt_right_Icc hT hg ht).const_mul (-α a)).exp.const_mul (S₀ a)
  refine hG.congr_deriv ?_
  rw [newlyInfectedApprox_eq_effective]
  ring

/-- Nonnegativity of `newlyInfectedApprox`. -/
theorem newlyInfectedApprox_nonneg {A_max T : ℝ} (hA : 0 ≤ A_max)
    {α V S₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (hΦ_nonneg : ∀ y ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ y t)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a t := by
  rw [newlyInfectedApprox_apply]
  refine mul_nonneg (mul_nonneg (mul_nonneg (hα_nonneg a ha)
    (susceptibleApprox_nonneg hS₀_nonneg ha t))
    (sub_nonneg.mpr (rhoApprox_bounds hρ₀ hP_nonneg ha ht).2)) ?_
  exact intervalIntegral.integral_nonneg hA fun y hy ↦
    mul_nonneg (hV_nonneg y hy) (hΦ_nonneg y hy t ht)

/-- Joint continuity on `[0, A_max] × [0, T]` of `newlyInfectedApprox`. -/
theorem continuousOn_newlyInfectedApprox {A_max T : ℝ} (hA : 0 ≤ A_max)
    {α V S₀ ρ₀ : ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P) :
    ContinuousOn (Function.uncurry (newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  continuousOn_newlyInfected hα_cont hV_cont
    (continuousOn_susceptibleApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont hΦ_cont hmΦ hP_cont)
    hΦ_cont (continuousOn_rhoApprox hρ₀_cont hmΦ hP_cont)

/-- Volterra kernel operator `A(a, ζ, Φ) = J_Φ(a, ζ) - ∫₀^ζ (r + d)(a, ζ - ξ) J_Φ(a, ξ) dξ`. -/
noncomputable def infectedKernelOp (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a ζ : ℝ) : ℝ :=
  newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ζ -
    ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) *
      newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ξ

/-- Definitional equality for `infectedKernelOp`. -/
theorem infectedKernelOp_def (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) :
    infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ =
      fun a ζ ↦ newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ζ -
        ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) *
          newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ξ :=
  rfl

/-- Pointwise evaluation lemma for `infectedKernelOp`. -/
@[simp, grind =]
theorem infectedKernelOp_apply (α V S₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a ζ : ℝ) :
    infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ =
      newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ζ -
        ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) *
          newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ξ :=
  rfl

/-- Joint continuity on `[0, A_max] × [0, T]` of `infectedKernelOp`. -/
theorem continuousOn_infectedKernelOp {A_max T : ℝ} (hA : 0 ≤ A_max)
    {α V S₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P) :
    ContinuousOn (Function.uncurry (infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
  have hJ := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    hΦ_cont hmΦ hP_cont
  have hrd : ContinuousOn (Function.uncurry fun a s ↦ r a s + d a s)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hr_cont.add hd_cont
  have hconv : ContinuousOn (Function.uncurry fun a ζ ↦
      ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) *
        newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ a ξ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_volterraConv (k := fun a s ↦ r a s + d a s)
      (f := newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ) hrd hJ
  exact hJ.sub hconv

/-- Fixed-point operator `F(Φ)(a, t) = I₀(a) + ∫₀^t A(a, ζ, Φ) dζ`. -/
noncomputable def fixedPointMapFun (α V S₀ I₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  I₀ a + ∫ ζ in (0 : ℝ)..t, infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ

/-- Definitional equality for `fixedPointMapFun`. -/
theorem fixedPointMapFun_def (α V S₀ I₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) :
    fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ =
      fun a t ↦ I₀ a + ∫ ζ in (0 : ℝ)..t, infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ :=
  rfl

/-- Pointwise evaluation lemma for `fixedPointMapFun`. -/
@[simp, grind =]
theorem fixedPointMapFun_apply (α V S₀ I₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a t : ℝ) :
    fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a t =
      I₀ a + ∫ ζ in (0 : ℝ)..t, infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ :=
  rfl

/-- Initial value `fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a 0 = I₀ a` at `t = 0`. -/
theorem fixedPointMapFun_zero (α V S₀ I₀ ρ₀ : ℝ → ℝ) (A_max : ℝ)
    (r d : ℝ → ℝ → ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (a : ℝ) :
    fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a 0 = I₀ a := by
  simp

/-- Joint continuity on `[0, A_max] × [0, T]` of `fixedPointMapFun`. -/
theorem continuousOn_fixedPointMapFun {A_max T : ℝ} (hA : 0 ≤ A_max)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P) :
    ContinuousOn (Function.uncurry (fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ))
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) := by
  have hint : ContinuousOn (Function.uncurry fun a t ↦
      ∫ ζ in (0 : ℝ)..t, infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_integral_right
      (continuousOn_infectedKernelOp hA hα_cont hV_cont hr_cont hd_cont hS₀_cont hρ₀_cont
        hΦ_cont hmΦ hP_cont)
  exact (continuousOn_prod_fst_comp hI₀_cont).add hint

/-- Time derivative of `fixedPointMapFun` within `[0, T]`. -/
theorem hasDerivWithinAt_fixedPointMapFun {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a τ)
      (infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a t) (Set.Icc 0 T) t := by
  have hker := continuousOn_slice_right (continuousOn_infectedKernelOp hA hα_cont hV_cont
    hr_cont hd_cont hS₀_cont hρ₀_cont hΦ_cont hmΦ hP_cont) ha
  simpa only [fixedPointMapFun_apply, zero_add] using
    (hasDerivWithinAt_const t (Set.Icc 0 T) (I₀ a)).fun_add
      (integral_hasDerivWithinAt_right_Icc hT hker ht)

/-- Invariance bounds: for any nonnegative continuous `Φ` on `[0, A_max] × [0, T]`,
`0 ≤ F(Φ)(a, t) ≤ S₀(a) + I₀(a)`. -/
theorem fixedPointMapFun_mem_bounds {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hΦ_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ a t)
    (hmΦ : ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a t ∧
      fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a t ≤ S₀ a + I₀ a := by
  let J := newlyInfectedApprox α V S₀ ρ₀ A_max m P Φ
  have hJ_cont := continuousOn_newlyInfectedApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    hΦ_cont hmΦ hP_cont
  have hS_cont := continuousOn_susceptibleApprox hA hα_cont hV_cont hS₀_cont hρ₀_cont
    hΦ_cont hmΦ hP_cont
  have hJ_int_eq : (∫ ζ in (0 : ℝ)..t, J a ζ) =
      S₀ a - susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t := by
    have hnegJ : ContinuousOn (fun τ ↦ -J a τ) (Set.Icc 0 T) :=
      (continuousOn_slice_right hJ_cont ha).neg
    have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc
      (continuousOn_slice_right hS_cont ha) hnegJ
      (fun τ hτ ↦ hasDerivWithinAt_susceptibleApprox hA hT hV_cont hρ₀_cont hΦ_cont hmΦ
        hP_cont ha hτ) ht
    rw [intervalIntegral.integral_neg, susceptibleApprox_zero] at h1
    linarith
  have hrd_cont : ContinuousOn (Function.uncurry fun a s ↦ r a s + d a s)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    hr_cont.add hd_cont
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hswap := integral_integral_sub_swap ht.1
    ((continuousOn_slice_right hrd_cont ha).mono hsub_t)
    ((continuousOn_slice_right hJ_cont ha).mono hsub_t)
  have hvol_cont : ContinuousOn (Function.uncurry fun a ζ ↦
      ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) * J a ξ)
      (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
    continuousOn_volterraConv (k := fun a s ↦ r a s + d a s) (f := J) hrd_cont hJ_cont
  have htail_cont := continuousOn_volterra_tail hT (continuousOn_slice_right hrd_cont ha) ht
  have hiJ := intervalIntegrable_on_sub_Icc (continuousOn_slice_right hJ_cont ha) ht
  have hi_tail : IntervalIntegrable
      (fun ξ ↦ (∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ) volume 0 t :=
    ((htail_cont.mul ((continuousOn_slice_right hJ_cont ha).mono hsub_t)).mono
      (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable
  have hF_repr : fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P Φ a t =
      I₀ a + ∫ ξ in (0 : ℝ)..t,
        (1 - ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ := by
    rw [fixedPointMapFun_apply]
    have hsplit : (∫ ζ in (0 : ℝ)..t, infectedKernelOp α V S₀ ρ₀ A_max r d m P Φ a ζ) =
        (∫ ζ in (0 : ℝ)..t, J a ζ) -
          ∫ ζ in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..ζ, (r a (ζ - ξ) + d a (ζ - ξ)) * J a ξ :=
      intervalIntegral.integral_sub hiJ
        (intervalIntegrable_on_sub_Icc (continuousOn_slice_right hvol_cont ha) ht)
    rw [hsplit, hswap, ← intervalIntegral.integral_sub hiJ hi_tail]
    congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    ring
  have hK_bounds : ∀ ξ ∈ Set.Icc 0 t,
      0 ≤ (1 - ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ ∧
      (1 - ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ ≤ J a ξ := by
    intro ξ hξ
    have hξT : ξ ∈ Set.Icc 0 T := hsub_t hξ
    have hJ0 : 0 ≤ J a ξ := newlyInfectedApprox_nonneg hA hα_nonneg hV_nonneg hS₀_nonneg
      hρ₀ hP_nonneg hΦ_nonneg ha hξT
    have hint0 : 0 ≤ ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ)) := by
      refine intervalIntegral.integral_nonneg hξ.2 fun ζ hζ ↦ ?_
      have hsubT : ζ - ξ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hζ.1, by linarith [hξ.1, hζ.2, ht.2]⟩
      exact add_nonneg (hr_nonneg a ha (ζ - ξ) hsubT) (hd_nonneg a ha (ζ - ξ) hsubT)
    have hint1 : ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ)) ≤ 1 :=
      integral_recovery_add_death_Icc_le_one hcond ha hξT ht hξ.2
    exact ⟨mul_nonneg (sub_nonneg.mpr hint1) hJ0, mul_le_of_le_one_left hJ0 (by linarith)⟩
  have hlow : 0 ≤ ∫ ξ in (0 : ℝ)..t,
      (1 - ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ :=
    intervalIntegral.integral_nonneg ht.1 fun ξ hξ ↦ (hK_bounds ξ hξ).1
  have hi_ker : IntervalIntegrable (fun ξ ↦
      (1 - ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ) volume 0 t := by
    have hker_eq : ∀ ξ, (1 - ∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ =
        J a ξ - (∫ ζ in ξ..t, (r a (ζ - ξ) + d a (ζ - ξ))) * J a ξ := fun ξ ↦ by ring
    simp_rw [hker_eq]
    exact hiJ.sub hi_tail
  have hhigh := intervalIntegral.integral_mono_on ht.1 hi_ker hiJ fun ξ hξ ↦ (hK_bounds ξ hξ).2
  rw [hF_repr]
  dsimp only [J] at hJ_int_eq
  have hS0 : 0 ≤ susceptibleApprox α V S₀ ρ₀ A_max m P Φ a t :=
    susceptibleApprox_nonneg hS₀_nonneg ha t
  exact ⟨add_nonneg (hI₀_nonneg a ha) hlow, by linarith⟩

/-- Self-map `F : EpidemicDomain → EpidemicDomain` on the complete metric space `(M, d)`. -/
noncomputable def fixedPointMap {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hm_cont : ∀ Φ : ℝ → ℝ → ℝ, ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
      ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (Φ : EpidemicDomain hA hT δ S₀ I₀) :
    EpidemicDomain hA hT δ S₀ I₀ :=
  ⟨WeightedContinuousMap.ofContinuousOn δ
    (continuousOn_fixedPointMapFun hA hα_cont hV_cont hr_cont hd_cont hS₀_cont hI₀_cont
      hρ₀_cont (Φ.1.continuousOn_eval hA hT) (hm_cont _ (Φ.1.continuousOn_eval hA hT)) hP_cont),
    fun a ha t ht ↦ by
      rw [WeightedContinuousMap.ofContinuousOn_eval hA hT δ _ ha ht]
      exact fixedPointMapFun_mem_bounds hA hT hα_cont hα_nonneg hV_cont hV_nonneg hr_cont
        hr_nonneg hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_nonneg hρ₀_cont hρ₀
        (Φ.1.continuousOn_eval hA hT) (fun y hy ξ hξ ↦ (Φ.2 y hy ξ hξ).1)
        (hm_cont _ (Φ.1.continuousOn_eval hA hT)) hP_cont hP_nonneg ha ht⟩

/-- Pointwise evaluation of `fixedPointMap` on `[0, A_max] × [0, T]` equals `fixedPointMapFun`. -/
theorem fixedPointMap_eval {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    {α V S₀ I₀ ρ₀ : ℝ → ℝ} {r d : ℝ → ℝ → ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {P : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 A_max))
    (hα_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ α a)
    (hV_cont : ContinuousOn V (Set.Icc 0 A_max))
    (hV_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ V a)
    (hr_cont : ContinuousOn r.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hr_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ r a t)
    (hd_cont : ContinuousOn d.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hd_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, 0 ≤ d a t)
    (hcond : SubunitaryRecoveryDeath r d A_max T)
    (hS₀_cont : ContinuousOn S₀ (Set.Icc 0 A_max))
    (hS₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀_cont : ContinuousOn I₀ (Set.Icc 0 A_max))
    (hI₀_nonneg : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 A_max))
    (hρ₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ ρ₀ a ∧ ρ₀ a ≤ 1)
    (hm_cont : ∀ Φ : ℝ → ℝ → ℝ, ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
      ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hP_cont : Continuous P)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P x)
    (Φ : EpidemicDomain hA hT δ S₀ I₀)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    (fixedPointMap hA hT δ hα_cont hα_nonneg hV_cont hV_nonneg hr_cont hr_nonneg
      hd_cont hd_nonneg hcond hS₀_cont hS₀_nonneg hI₀_cont hI₀_nonneg hρ₀_cont hρ₀
      hm_cont hP_cont hP_nonneg Φ).1.eval hA hT a t =
      fixedPointMapFun α V S₀ I₀ ρ₀ A_max r d m P (Φ.1.eval hA hT) a t := by
  dsimp only [fixedPointMap]
  exact WeightedContinuousMap.ofContinuousOn_eval hA hT δ _ ha ht

end FixedPointOperator

end Papers.arxiv_2404_00365
