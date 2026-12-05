module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.IntegratingFactor
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_01671.Defs
public import Papers.arxiv_2411_01671.ReheatingFormulas

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boltzmann Decay Dynamics, Quartic Viability, and Appendix A Equivalence

Formalization of the quartic `n = 2` non-redomination remark, the coupled Boltzmann decay ODE
system via integrating factors, the inhomogeneous Boltzmann production ODE from Section V, and the
Appendix A Gamma-function decay evaluation, equivalence with Eq. `(27)`, and decay-rate
admissibility window from `arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds in
oscillating backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), under standard Lean axioms.

## Main declarations

* Quartic `n = 2` case: `quartic_bgEnergy_eq`, `quartic_energyRatio_invariant`,
  `quartic_no_redomination`, `quartic_preDecay_overtake`, `quartic_viability_after_domination`.
* Boltzmann ODEs & static approximation: `boltzmannParticleSol`, `boltzmannRadSol`,
  `boltzmannProductionSol`, `hasDerivWithinAt_boltzmannParticleSol`, `boltzmannParticleSol_unique`,
  `hasDerivWithinAt_boltzmannRadSol`, `boltzmannRadSol_unique`, `boltzmann_coupled_unique`,
  `boltzmannProductionSol_unique`, `boltzmannRadSol_static`, `boltzmannRadSol_staticApprox`.
* Appendix A Gamma-function decay & equivalence: `oscScaleFactor`, `hasDerivAt_oscScaleFactor`,
  `appendixA_decay_integral_eq`, `appendixA_shifted_integral_eq`,
  `appendixA_decay_integral_gt_scaledUpperGamma`, `appendixA_decay_integral_gt_shifted`,
  `appendixA_decay_integral_tendsto_ratio`, `appendixA_radEnergyDensity_eq`,
  `appendixAReheatingTemp`, `appendixA_theta1_eq_at_reheating`,
  `appendixA_radEnergyDensity_at_reheating`, `appendixAReheatingTemp_eq_stefanBoltzmann`,
  `reheatingTempBefore_leadingRoot_eq_appendixA`, `reheatingTempBefore_div_appendixA_eq`,
  `tendsto_reheatingTempBefore_div_appendixA`, `appendixA_decayRate_lower_bound_iff`,
  `appendixA_decayRate_window_iff`, `appendixAReheatingTemp_eq_reheatingTempMax`.

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`):
  - Quartic `n = 2` remark (`main.tex:151-157`),
  - Coupled Boltzmann equations and static approximation (`main.tex:255-275`),
  - Born-to-Boltzmann remark & production ODE (`main.tex:1066-1072,1120-1127`),
  - Appendix A (`main.tex:1215-1334`), Eqs. `(114)`–`(124)`.
-/

public section

namespace Papers.arxiv_2411_01671

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

/-! ### 1. Remark on the `n = 2` Quartic Case (`main.tex:151-157`) -/

section QuarticCase

/-- At `n = 2`, the background energy density scales with exponent `4`, matching radiation. -/
theorem quartic_bgEnergy_eq (ρBDec aDec a : ℝ) :
    ρBDec * (aDec / a) ^ bgScalingExponent 2 = ρBDec * (aDec / a) ^ (4 : ℝ) := by
  rw [bgScalingExponent_two]

/-- In the quartic `n = 2` post-decay regime, the ratio `ρ_B(t) / ρ_r(t)` remains constant
whenever `0 < a t` and `ρrDec ≠ 0`. -/
theorem quartic_energyRatio_invariant {ρBDec ρrDec aDec : ℝ} {a ρB ρr : ℝ → ℝ} {t : ℝ}
    (haDec : 0 < aDec) (hat : 0 < a t) (hρrDec : ρrDec ≠ 0)
    (hB : ρB t = ρBDec * (aDec / a t) ^ bgScalingExponent 2)
    (hr : ρr t = ρrDec * (aDec / a t) ^ (4 : ℝ)) :
    ρB t / ρr t = ρBDec / ρrDec := by
  have hrpow : (aDec / a t) ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (div_pos haDec hat) 4).ne'
  rw [hB, quartic_bgEnergy_eq, hr]
  field_simp [hρrDec, hrpow]

/-- In the quartic `n = 2` regime, if both densities dilute as `a(t)⁻⁴` for `t ≥ t_dec` and
`ρ_{B,dec} < ρ_{r,dec}`, then the inflaton energy density never re-dominates for any `t ≥ t_dec`. -/
theorem quartic_no_redomination {ρBDec ρrDec aDec t_dec : ℝ} {a ρB ρr : ℝ → ℝ}
    (haDec : 0 < aDec) (ha_pos : ∀ t, t_dec ≤ t → 0 < a t)
    (hB : ∀ t, t_dec ≤ t → ρB t = ρBDec * (aDec / a t) ^ bgScalingExponent 2)
    (hr : ∀ t, t_dec ≤ t → ρr t = ρrDec * (aDec / a t) ^ (4 : ℝ))
    (hinit : ρBDec < ρrDec) :
    ∀ t, t_dec ≤ t → ρB t < ρr t := by
  intro t ht
  have hrpow : 0 < (aDec / a t) ^ (4 : ℝ) := Real.rpow_pos_of_pos (div_pos haDec (ha_pos t ht)) 4
  rw [hB t ht, quartic_bgEnergy_eq, hr t ht]
  exact mul_lt_mul_of_pos_right hinit hrpow

/-- Before decay in the quartic `n = 2` case, `ρ_B ∝ a⁻⁴` dilutes strictly faster than
nonrelativistic heavy particles `⟨ρ⟩ ∝ a⁻³`, so `ρ_{B,dec} < ⟨ρ_dec⟩` once `a_end < a_dec`. -/
theorem quartic_preDecay_overtake {ρEnd aEnd aDec : ℝ} (hρ : 0 < ρEnd) (haEnd : 0 < aEnd)
    (ha : aEnd < aDec) :
    ρEnd * (aEnd / aDec) ^ bgScalingExponent 2 < ρEnd * (aEnd / aDec) ^ (3 : ℝ) := by
  have haDec : 0 < aDec := lt_trans haEnd ha
  have hr_pos : 0 < aEnd / aDec := div_pos haEnd haDec
  have hr_lt : aEnd / aDec < 1 := (div_lt_one haDec).mpr ha
  rw [bgScalingExponent_two]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt hr_pos hr_lt (by norm_num)) hρ

/-- Full quartic `n = 2` viability theorem: if heavy particles decay well after inflaton domination
(`a_end < a_dec`) into radiation (`ρ_{r,dec} = ⟨ρ_dec⟩`), then `ρ_B(t) < ρ_r(t)` persists for all
future times `t ≥ t_dec`. -/
theorem quartic_viability_after_domination {ρEnd ρBDec ρDec ρrDec aEnd aDec t_dec : ℝ}
    {a ρB ρr : ℝ → ℝ} (hρ : 0 < ρEnd) (haEnd : 0 < aEnd) (ha : aEnd < aDec)
    (hBDec : ρBDec = ρEnd * (aEnd / aDec) ^ bgScalingExponent 2)
    (hDec : ρDec = ρEnd * (aEnd / aDec) ^ (3 : ℝ)) (hrDec : ρrDec = ρDec)
    (ha_pos : ∀ t, t_dec ≤ t → 0 < a t)
    (hB : ∀ t, t_dec ≤ t → ρB t = ρBDec * (aDec / a t) ^ bgScalingExponent 2)
    (hr : ∀ t, t_dec ≤ t → ρr t = ρrDec * (aDec / a t) ^ (4 : ℝ)) :
    ∀ t, t_dec ≤ t → ρB t < ρr t := by
  have hlt : ρBDec < ρrDec := by
    rw [hBDec, hrDec, hDec]
    exact quartic_preDecay_overtake hρ haEnd ha
  exact quartic_no_redomination (lt_trans haEnd ha) ha_pos hB hr hlt

end QuarticCase

/-! ### 2. Coupled Boltzmann ODEs via Integrating Factor (`main.tex:255-275,1120-1127`) -/

section BoltzmannODEs

/-- Analytic solution `⟨ρ(t)⟩ = ρ_st * (a(t_st) / a(t)) ^ 3 * exp (-Γ * (t - t_st))` of the
homogeneous massive-particle Boltzmann decay equation for `t ≥ t_st`. -/
@[expose]
noncomputable def boltzmannParticleSol (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st t : ℝ) : ℝ :=
  ρ_st * (a t_st / a t) ^ 3 * Real.exp (-Γ * (t - t_st))

/-- Function-level unfolding of `boltzmannParticleSol`. -/
lemma boltzmannParticleSol_def (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st : ℝ) :
    boltzmannParticleSol ρ_st Γ a t_st =
      fun t ↦ ρ_st * (a t_st / a t) ^ 3 * Real.exp (-Γ * (t - t_st)) := rfl

/-- Pointwise evaluation of `boltzmannParticleSol`. -/
@[simp, grind =]
lemma boltzmannParticleSol_apply (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st t : ℝ) :
    boltzmannParticleSol ρ_st Γ a t_st t =
      ρ_st * (a t_st / a t) ^ 3 * Real.exp (-Γ * (t - t_st)) := rfl

/-- Analytic variation-of-parameters solution `⟨ρ_r(t)⟩` of the inhomogeneous radiation Boltzmann
equation starting from `ρ_r(t_st) = 0`. -/
@[expose]
noncomputable def boltzmannRadSol (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st t : ℝ) : ℝ :=
  ρ_st * (a t_st / a t) ^ 4 *
    ∫ s in t_st..t, (a s / a t_st) * Γ * Real.exp (-Γ * (s - t_st))

/-- Function-level unfolding of `boltzmannRadSol`. -/
lemma boltzmannRadSol_def (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st : ℝ) :
    boltzmannRadSol ρ_st Γ a t_st = fun t ↦
      ρ_st * (a t_st / a t) ^ 4 *
        ∫ s in t_st..t, (a s / a t_st) * Γ * Real.exp (-Γ * (s - t_st)) := rfl

/-- Pointwise evaluation of `boltzmannRadSol`. -/
@[simp, grind =]
lemma boltzmannRadSol_apply (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st t : ℝ) :
    boltzmannRadSol ρ_st Γ a t_st t =
      ρ_st * (a t_st / a t) ^ 4 *
        ∫ s in t_st..t, (a s / a t_st) * Γ * Real.exp (-Γ * (s - t_st)) := rfl

/-- Analytic solution of the inhomogeneous particle-production Boltzmann equation
`d⟨ρ⟩/dt + 3 H(t) ⟨ρ⟩ = Γχ(t) ρ_B(t)` starting from `ρ(t₀) = 0` (`main.tex:1120-1122`). -/
@[expose]
noncomputable def boltzmannProductionSol (Γχ ρ_B a : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (a t₀ / a t) ^ 3 * ∫ s in t₀..t, (a s / a t₀) ^ 3 * (Γχ s * ρ_B s)

/-- Function-level unfolding of `boltzmannProductionSol`. -/
lemma boltzmannProductionSol_def (Γχ ρ_B a : ℝ → ℝ) (t₀ : ℝ) :
    boltzmannProductionSol Γχ ρ_B a t₀ =
      fun t ↦ (a t₀ / a t) ^ 3 * ∫ s in t₀..t, (a s / a t₀) ^ 3 * (Γχ s * ρ_B s) := rfl

/-- Pointwise evaluation of `boltzmannProductionSol`. -/
@[simp, grind =]
lemma boltzmannProductionSol_apply (Γχ ρ_B a : ℝ → ℝ) (t₀ t : ℝ) :
    boltzmannProductionSol Γχ ρ_B a t₀ t =
      (a t₀ / a t) ^ 3 * ∫ s in t₀..t, (a s / a t₀) ^ 3 * (Γχ s * ρ_B s) := rfl

/-- Initial value `boltzmannParticleSol ρ_st Γ a t_st t_st = ρ_st` when `a t_st ≠ 0`. -/
lemma boltzmannParticleSol_init {ρ_st Γ : ℝ} {a : ℝ → ℝ} {t_st : ℝ} (ha : a t_st ≠ 0) :
    boltzmannParticleSol ρ_st Γ a t_st t_st = ρ_st := by
  rw [boltzmannParticleSol_apply, div_self ha, sub_self, mul_zero, Real.exp_zero, one_pow, mul_one,
    mul_one]

/-- Initial value `boltzmannRadSol ρ_st Γ a t_st t_st = 0`. -/
lemma boltzmannRadSol_init (ρ_st Γ : ℝ) (a : ℝ → ℝ) (t_st : ℝ) :
    boltzmannRadSol ρ_st Γ a t_st t_st = 0 := by
  rw [boltzmannRadSol_apply, intervalIntegral.integral_same, mul_zero]

private lemma integral_hubble_eq_log {t_st u v : ℝ} {a H : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t)
    (hu : u ∈ Ici t_st) (hv : v ∈ Ici t_st) :
    ∫ ξ in u..v, H ξ = Real.log (a v / a u) := by
  have hlog : ∀ s ∈ Ici t_st, HasDerivWithinAt (fun x ↦ Real.log (a x)) (H s) (Ici t_st) s := by
    intro s hs
    have hd := (Real.hasDerivAt_log (ha_pos s hs).ne').comp_hasDerivWithinAt s (ha_deriv s hs)
    simpa [Function.comp_def, inv_mul_cancel_left₀ (ha_pos s hs).ne'] using hd
  have hsub : uIcc u v ⊆ Ici t_st := ordConnected_Ici.uIcc_subset hu hv
  have hcont : ContinuousOn (fun x ↦ Real.log (a x)) (uIcc u v) := fun x hx ↦
    (hlog x (hsub hx)).continuousWithinAt.mono hsub
  have hright : ∀ x ∈ Ioo (min u v) (max u v),
      HasDerivWithinAt (fun z ↦ Real.log (a z)) (H x) (Ioi x) x := by
    intro x hx
    have hx_mem : x ∈ Ici t_st := hsub ⟨hx.1.le, hx.2.le⟩
    exact (hlog x hx_mem).mono fun z (hz : x < z) ↦ le_trans hx_mem hz.le
  have hint : IntervalIntegrable H volume u v := (hH_cont.mono hsub).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hright hint,
    Real.log_div (ha_pos v hv).ne' (ha_pos u hu).ne']

private lemma exp_neg_nat_mul_log {n : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (-((n : ℝ) * Real.log (y / x))) = (x / y) ^ n := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos hy hx), ← inv_pow, inv_div]

private lemma continuousOn_scaleFactor {t_st : ℝ} {a H : ℝ → ℝ}
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t) :
    ContinuousOn a (Ici t_st) := fun t ht ↦ (ha_deriv t ht).continuousWithinAt

/-- Identification of `ODE.forwardIntegratingFactor` with `boltzmannParticleSol` for the
homogeneous Boltzmann decay equation `y'(t) = (-3 * H(t) - Γ) * y(t)`. -/
theorem boltzmannParticleSol_eq_forwardIntegratingFactor {t_st ρ_st Γ : ℝ} {a H : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t) :
    ∀ t ∈ Ici t_st,
      ODE.forwardIntegratingFactor t_st (fun ξ ↦ -3 * H ξ - Γ) 0 ρ_st t =
        boltzmannParticleSol ρ_st Γ a t_st t := by
  intro t ht
  have hH_int : IntervalIntegrable H volume t_st t :=
    (hH_cont.mono (ordConnected_Ici.uIcc_subset self_mem_Ici ht)).intervalIntegrable
  have hint : ∫ ξ in t_st..t, (-3 * H ξ - Γ) =
      -((3 : ℕ) : ℝ) * Real.log (a t / a t_st) - Γ * (t - t_st) := by
    rw [intervalIntegral.integral_sub (hH_int.const_mul (-3)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      integral_hubble_eq_log ha_pos hH_cont ha_deriv self_mem_Ici ht,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num; ring
  rw [ODE.forwardIntegratingFactor_hom, hint, sub_eq_add_neg, Real.exp_add, neg_mul,
    exp_neg_nat_mul_log (ha_pos t_st self_mem_Ici) (ha_pos t ht), boltzmannParticleSol_apply,
    neg_mul, mul_assoc]

/-- Soundness: `boltzmannParticleSol ρ_st Γ a t_st` satisfies the first Boltzmann ODE
`ρ'(t) = -3 H(t) ρ(t) - Γ ρ(t)` within `Ici t_st`. -/
theorem hasDerivWithinAt_boltzmannParticleSol {t_st ρ_st Γ : ℝ} {a H : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t) :
    ∀ t ∈ Ici t_st,
      HasDerivWithinAt (boltzmannParticleSol ρ_st Γ a t_st)
        (-3 * H t * boltzmannParticleSol ρ_st Γ a t_st t -
          Γ * boltzmannParticleSol ρ_st Γ a t_st t) (Ici t_st) t := by
  intro t ht
  have hg : ContinuousOn (fun ξ ↦ -3 * H ξ - Γ) (Ici t_st) :=
    (continuousOn_const.mul hH_cont).sub continuousOn_const
  have hzero : ContinuousOn (0 : ℝ → ℝ) (Ici t_st) := continuousOn_const
  have hd := ODE.hasDerivWithinAt_forwardIntegratingFactor ordConnected_Ici self_mem_Ici ht hg
    hzero ρ_st
  have heq : ∀ s ∈ Ici t_st,
      ODE.forwardIntegratingFactor t_st (fun ξ ↦ -3 * H ξ - Γ) 0 ρ_st s =
        boltzmannParticleSol ρ_st Γ a t_st s :=
    boltzmannParticleSol_eq_forwardIntegratingFactor ha_pos hH_cont ha_deriv
  refine (hd.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ (heq s hs).symm) (heq t ht).symm).congr_deriv ?_
  simp only [Pi.zero_apply, add_zero, heq t ht]
  ring

/-- Uniqueness for the first Boltzmann equation: any solution `ρ` of
`ρ'(t) = -3 H(t) ρ(t) - Γ ρ(t)` on `Ici t_st` with `ρ(t_st) = ρ_st` equals
`boltzmannParticleSol ρ_st Γ a t_st`. -/
theorem boltzmannParticleSol_unique {t_st ρ_st Γ : ℝ} {a H ρ : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t)
    (hinit : ρ t_st = ρ_st)
    (hode : ∀ t ∈ Ici t_st, HasDerivWithinAt ρ (-3 * H t * ρ t - Γ * ρ t) (Ici t_st) t) :
    ∀ t ∈ Ici t_st, ρ t = boltzmannParticleSol ρ_st Γ a t_st t := by
  have hg : ContinuousOn (fun ξ ↦ -3 * H ξ - Γ) (Ici t_st) :=
    (continuousOn_const.mul hH_cont).sub continuousOn_const
  have hode' : ∀ t ∈ Ici t_st,
      HasDerivWithinAt ρ ((fun ξ ↦ -3 * H ξ - Γ) t * ρ t + (0 : ℝ → ℝ) t) (Ici t_st) t := by
    intro t ht
    refine (hode t ht).congr_deriv ?_
    simp only [Pi.zero_apply, add_zero]
    ring
  intro t ht
  rw [ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Ici self_mem_Ici hg
    continuousOn_const hinit hode' t ht]
  exact boltzmannParticleSol_eq_forwardIntegratingFactor ha_pos hH_cont ha_deriv t ht

/-- Identification of `ODE.forwardIntegratingFactor` with `boltzmannRadSol` when inserting
`boltzmannParticleSol` into the second Boltzmann equation `ρ_r'(t) + 4 H(t) ρ_r(t) = Γ ρ(t)`. -/
theorem boltzmannRadSol_eq_forwardIntegratingFactor {t_st ρ_st Γ : ℝ} {a H : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t) :
    ∀ t ∈ Ici t_st,
      ODE.forwardIntegratingFactor t_st (fun ξ ↦ -4 * H ξ)
          (fun τ ↦ Γ * boltzmannParticleSol ρ_st Γ a t_st τ) 0 t =
        boltzmannRadSol ρ_st Γ a t_st t := by
  intro t ht
  have hsub : uIcc t_st t ⊆ Ici t_st := ordConnected_Ici.uIcc_subset self_mem_Ici ht
  have hcongr : EqOn
      (fun τ ↦ Real.exp (∫ ξ in τ..t, (-4 * H ξ)) *
        (Γ * boltzmannParticleSol ρ_st Γ a t_st τ))
      (fun τ ↦ ρ_st * (a t_st / a t) ^ 4 *
        ((a τ / a t_st) * Γ * Real.exp (-Γ * (τ - t_st)))) (uIcc t_st t) := by
    intro τ hτ
    have hτ_mem : τ ∈ Ici t_st := hsub hτ
    have hH_int : IntervalIntegrable H volume τ t :=
      (hH_cont.mono (ordConnected_Ici.uIcc_subset hτ_mem ht)).intervalIntegrable
    have hint : ∫ ξ in τ..t, (-4 * H ξ) = -((4 : ℕ) : ℝ) * Real.log (a t / a τ) := by
      rw [intervalIntegral.integral_const_mul,
        integral_hubble_eq_log ha_pos hH_cont ha_deriv hτ_mem ht]
      norm_num
    dsimp only
    rw [hint, neg_mul, exp_neg_nat_mul_log (ha_pos τ hτ_mem) (ha_pos t ht),
      boltzmannParticleSol_apply]
    have haτ : a τ ≠ 0 := (ha_pos τ hτ_mem).ne'
    have hast : a t_st ≠ 0 := (ha_pos t_st self_mem_Ici).ne'
    have hat : a t ≠ 0 := (ha_pos t ht).ne'
    field_simp [haτ, hast, hat]
  rw [ODE.forwardIntegratingFactor_apply, zero_mul, zero_add,
    intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    boltzmannRadSol_apply]

/-- Soundness: `boltzmannRadSol ρ_st Γ a t_st` satisfies the second Boltzmann ODE
`ρ_r'(t) = -4 H(t) ρ_r(t) + Γ ⟨ρ(t)⟩` within `Ici t_st`. -/
theorem hasDerivWithinAt_boltzmannRadSol {t_st ρ_st Γ : ℝ} {a H : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t) :
    ∀ t ∈ Ici t_st,
      HasDerivWithinAt (boltzmannRadSol ρ_st Γ a t_st)
        (-4 * H t * boltzmannRadSol ρ_st Γ a t_st t +
          Γ * boltzmannParticleSol ρ_st Γ a t_st t) (Ici t_st) t := by
  have ha_cont : ContinuousOn a (Ici t_st) := continuousOn_scaleFactor ha_deriv
  have hpart_cont : ContinuousOn (boltzmannParticleSol ρ_st Γ a t_st) (Ici t_st) := fun t ht ↦
    (hasDerivWithinAt_boltzmannParticleSol ha_pos hH_cont ha_deriv t ht).continuousWithinAt
  have hh : ContinuousOn (fun τ ↦ Γ * boltzmannParticleSol ρ_st Γ a t_st τ) (Ici t_st) :=
    continuousOn_const.mul hpart_cont
  have hg : ContinuousOn (fun ξ ↦ -4 * H ξ) (Ici t_st) := continuousOn_const.mul hH_cont
  have heq : ∀ s ∈ Ici t_st,
      ODE.forwardIntegratingFactor t_st (fun ξ ↦ -4 * H ξ)
          (fun τ ↦ Γ * boltzmannParticleSol ρ_st Γ a t_st τ) 0 s =
        boltzmannRadSol ρ_st Γ a t_st s :=
    boltzmannRadSol_eq_forwardIntegratingFactor ha_pos hH_cont ha_deriv
  intro t ht
  have hd := ODE.hasDerivWithinAt_forwardIntegratingFactor ordConnected_Ici self_mem_Ici ht hg hh 0
  refine (hd.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ (heq s hs).symm) (heq t ht).symm).congr_deriv ?_
  rw [heq t ht]

/-- Uniqueness for the second Boltzmann equation: any solution `ρ_r` of
`ρ_r'(t) = -4 H(t) ρ_r(t) + Γ ⟨ρ(t)⟩` on `Ici t_st` with `ρ_r(t_st) = 0` equals
`boltzmannRadSol ρ_st Γ a t_st`. -/
theorem boltzmannRadSol_unique {t_st ρ_st Γ : ℝ} {a H ρ_r : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t)
    (hinit : ρ_r t_st = 0)
    (hode : ∀ t ∈ Ici t_st,
      HasDerivWithinAt ρ_r (-4 * H t * ρ_r t + Γ * boltzmannParticleSol ρ_st Γ a t_st t)
        (Ici t_st) t) :
    ∀ t ∈ Ici t_st, ρ_r t = boltzmannRadSol ρ_st Γ a t_st t := by
  have hpart_cont : ContinuousOn (boltzmannParticleSol ρ_st Γ a t_st) (Ici t_st) := fun t ht ↦
    (hasDerivWithinAt_boltzmannParticleSol ha_pos hH_cont ha_deriv t ht).continuousWithinAt
  have hh : ContinuousOn (fun τ ↦ Γ * boltzmannParticleSol ρ_st Γ a t_st τ) (Ici t_st) :=
    continuousOn_const.mul hpart_cont
  have hg : ContinuousOn (fun ξ ↦ -4 * H ξ) (Ici t_st) := continuousOn_const.mul hH_cont
  intro t ht
  rw [ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Ici self_mem_Ici hg hh
    hinit hode t ht]
  exact boltzmannRadSol_eq_forwardIntegratingFactor ha_pos hH_cont ha_deriv t ht

/-- Coupled Boltzmann system uniqueness (`main.tex:257-267`): any pair `(ρ, ρ_r)` solving the
coupled decay ODEs on `Ici t_st` with `ρ(t_st) = ρ_st` and `ρ_r(t_st) = 0` coincides with
`(boltzmannParticleSol ρ_st Γ a t_st, boltzmannRadSol ρ_st Γ a t_st)` on `Ici t_st`. -/
theorem boltzmann_coupled_unique {t_st ρ_st Γ : ℝ} {a H ρ ρ_r : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t_st, 0 < a t) (hH_cont : ContinuousOn H (Ici t_st))
    (ha_deriv : ∀ t ∈ Ici t_st, HasDerivWithinAt a (a t * H t) (Ici t_st) t)
    (hρ_init : ρ t_st = ρ_st)
    (hρ_ode : ∀ t ∈ Ici t_st, HasDerivWithinAt ρ (-3 * H t * ρ t - Γ * ρ t) (Ici t_st) t)
    (hρr_init : ρ_r t_st = 0)
    (hρr_ode : ∀ t ∈ Ici t_st,
      HasDerivWithinAt ρ_r (-4 * H t * ρ_r t + Γ * ρ t) (Ici t_st) t) :
    ∀ t ∈ Ici t_st,
      ρ t = boltzmannParticleSol ρ_st Γ a t_st t ∧
        ρ_r t = boltzmannRadSol ρ_st Γ a t_st t := by
  have hρ_eq := boltzmannParticleSol_unique ha_pos hH_cont ha_deriv hρ_init hρ_ode
  have hρr_ode' : ∀ t ∈ Ici t_st,
      HasDerivWithinAt ρ_r (-4 * H t * ρ_r t + Γ * boltzmannParticleSol ρ_st Γ a t_st t)
        (Ici t_st) t := by
    intro t ht
    refine (hρr_ode t ht).congr_deriv ?_
    rw [hρ_eq t ht]
  have hρr_eq := boltzmannRadSol_unique ha_pos hH_cont ha_deriv hρr_init hρr_ode'
  exact fun t ht ↦ ⟨hρ_eq t ht, hρr_eq t ht⟩

/-- Uniqueness for the inhomogeneous massive-particle production Boltzmann equation
`d⟨ρ⟩/dt + 3 H(t) ⟨ρ⟩ = Γχ(t) ρ_B(t)` (`main.tex:1120-1122`) with `ρ(t₀) = 0`. -/
theorem boltzmannProductionSol_unique {t₀ : ℝ} {a H Γχ ρ_B ρ : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ici t₀, 0 < a t) (hH_cont : ContinuousOn H (Ici t₀))
    (ha_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt a (a t * H t) (Ici t₀) t)
    (hsrc_cont : ContinuousOn (fun t ↦ Γχ t * ρ_B t) (Ici t₀)) (hinit : ρ t₀ = 0)
    (hode : ∀ t ∈ Ici t₀, HasDerivWithinAt ρ (-3 * H t * ρ t + Γχ t * ρ_B t) (Ici t₀) t) :
    ∀ t ∈ Ici t₀, ρ t = boltzmannProductionSol Γχ ρ_B a t₀ t := by
  have hg : ContinuousOn (fun ξ ↦ -3 * H ξ) (Ici t₀) := continuousOn_const.mul hH_cont
  intro t ht
  rw [ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Ici self_mem_Ici hg
    hsrc_cont hinit hode t ht]
  have hsub : uIcc t₀ t ⊆ Ici t₀ := ordConnected_Ici.uIcc_subset self_mem_Ici ht
  have hcongr : EqOn
      (fun τ ↦ Real.exp (∫ ξ in τ..t, (-3 * H ξ)) * (Γχ τ * ρ_B τ))
      (fun τ ↦ (a t₀ / a t) ^ 3 * ((a τ / a t₀) ^ 3 * (Γχ τ * ρ_B τ))) (uIcc t₀ t) := by
    intro τ hτ
    have hτ_mem : τ ∈ Ici t₀ := hsub hτ
    have hint : ∫ ξ in τ..t, (-3 * H ξ) = -((3 : ℕ) : ℝ) * Real.log (a t / a τ) := by
      rw [intervalIntegral.integral_const_mul,
        integral_hubble_eq_log ha_pos hH_cont ha_deriv hτ_mem ht]
      norm_num
    dsimp only
    rw [hint, neg_mul, exp_neg_nat_mul_log (ha_pos τ hτ_mem) (ha_pos t ht)]
    have haτ : a τ ≠ 0 := (ha_pos τ hτ_mem).ne'
    have hat₀ : a t₀ ≠ 0 := (ha_pos t₀ self_mem_Ici).ne'
    have hat : a t ≠ 0 := (ha_pos t ht).ne'
    field_simp [haτ, hat₀, hat]
  rw [ODE.forwardIntegratingFactor_apply, zero_mul, zero_add,
    intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    boltzmannProductionSol_apply]

/-- Exact evaluation of `∫ s in t_st..t, Γ * exp (-Γ * (s - t_st)) = 1 - exp (-Γ * (t - t_st))`
for all real `Γ`, `t_st`, and `t`. -/
lemma integral_decay_const (Γ t_st t : ℝ) :
    ∫ s in t_st..t, Γ * Real.exp (-Γ * (s - t_st)) = 1 - Real.exp (-Γ * (t - t_st)) := by
  have hderiv : ∀ s ∈ uIcc t_st t,
      HasDerivAt (fun x ↦ -Real.exp (-Γ * (x - t_st))) (Γ * Real.exp (-Γ * (s - t_st))) s := by
    intro s _
    have h1 : HasDerivAt (fun x ↦ -Γ * (x - t_st)) (-Γ) s := by
      simpa using ((hasDerivAt_id s).sub_const t_st).const_mul (-Γ)
    exact h1.exp.fun_neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ Γ * Real.exp (-Γ * (s - t_st))) volume t_st t :=
    (Continuous.intervalIntegrable (by fun_prop) t_st t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_eq_add_neg]; ring

/-- Static-scale-factor evaluation (`a(s) = a_dec`, `t_st = 0`, `main.tex:268-271`):
`boltzmannRadSol ρ_dec Γ (fun _ ↦ a_dec) 0 t = ρ_dec * (1 - exp (-Γ * t))` for `a_dec ≠ 0`. -/
theorem boltzmannRadSol_static {ρ_dec Γ a_dec : ℝ} (ha : a_dec ≠ 0) (t : ℝ) :
    boltzmannRadSol ρ_dec Γ (fun _ ↦ a_dec) 0 t = ρ_dec * (1 - Real.exp (-Γ * t)) := by
  rw [boltzmannRadSol_apply, div_self ha, one_pow, mul_one]
  have hcongr : EqOn (fun s ↦ (1 : ℝ) * Γ * Real.exp (-Γ * (s - 0)))
      (fun s ↦ Γ * Real.exp (-Γ * (s - 0))) (uIcc 0 t) := fun s _ ↦ by
    rw [one_mul]
  rw [intervalIntegral.integral_congr hcongr, integral_decay_const, sub_zero]

/-- Static approximation inside the radiation integral (`a(s) ≈ a_dec`, `t_st = 0`,
`main.tex:270-271`): keeping time-dependent `(a_dec / a(t)) ^ 4` outside the integral yields
`ρ_dec * (a_dec / a(t)) ^ 4 * (1 - exp (-Γ * t))`, whose prefactor tends to `1` as `t → ∞`. -/
theorem boltzmannRadSol_staticApprox {ρ_dec Γ a_dec : ℝ} {a : ℝ → ℝ} (ha : a_dec ≠ 0) (t : ℝ) :
    ρ_dec * (a_dec / a t) ^ 4 *
        ∫ s in (0 : ℝ)..t, (a_dec / a_dec) * Γ * Real.exp (-Γ * (s - 0)) =
      ρ_dec * (a_dec / a t) ^ 4 * (1 - Real.exp (-Γ * t)) := by
  have hcongr : EqOn (fun s ↦ (a_dec / a_dec) * Γ * Real.exp (-Γ * (s - 0)))
      (fun s ↦ Γ * Real.exp (-Γ * (s - 0))) (uIcc 0 t) := fun s _ ↦ by
    simp [div_self ha]
  rw [intervalIntegral.integral_congr hcongr, integral_decay_const, sub_zero]

/-- In the late-time limit `t ≫ 1 / Γ` (`Γ > 0`), `1 - exp (-Γ * t) → 1`, recovering the `a⁻⁴`
radiation scaling of Eq. `(15)` (`main.tex:272-274`). -/
theorem tendsto_one_sub_exp_neg_mul_atTop {Γ : ℝ} (hΓ : 0 < Γ) :
    Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-Γ * t)) Filter.atTop (nhds 1) := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ -Γ * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΓ) Filter.tendsto_id
  simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp ht)

end BoltzmannODEs

/-! ### 3. Appendix A: Gamma-Function Decay Process & Equivalence (`main.tex:1215-1334`) -/

section AppendixA

/-- Oscillating-background power-law scale factor `a(t) = a_st * (t / t_st) ^ ((n + 1) / (3 * n))`
during inflaton domination (`n > 0`, `main.tex:1253`). -/
@[expose]
noncomputable def oscScaleFactor (a_st t_st n t : ℝ) : ℝ :=
  a_st * (t / t_st) ^ ((n + 1) / (3 * n))

/-- Function-level unfolding of `oscScaleFactor`. -/
lemma oscScaleFactor_def (a_st t_st n : ℝ) :
    oscScaleFactor a_st t_st n = fun t ↦ a_st * (t / t_st) ^ ((n + 1) / (3 * n)) := rfl

/-- Pointwise evaluation of `oscScaleFactor`. -/
@[simp, grind =]
lemma oscScaleFactor_apply (a_st t_st n t : ℝ) :
    oscScaleFactor a_st t_st n t = a_st * (t / t_st) ^ ((n + 1) / (3 * n)) := rfl

/-- Derivative of `oscScaleFactor a_st t_st n` at `t > 0`, giving the background Hubble rate
`H(t) = (n + 1) / (3 * n * t)`. -/
theorem hasDerivAt_oscScaleFactor {a_st t_st n t : ℝ} (ht_st : 0 < t_st) (hn : 0 < n)
    (ht : 0 < t) :
    HasDerivAt (oscScaleFactor a_st t_st n)
      (oscScaleFactor a_st t_st n t * ((n + 1) / (3 * n * t))) t := by
  have hdiv : HasDerivAt (fun x ↦ x / t_st) (1 / t_st) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const t_st
  have hrpow := hdiv.rpow_const (p := (n + 1) / (3 * n)) (Or.inl (div_pos ht ht_st).ne')
  have hmul := hrpow.const_mul a_st
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · rw [oscScaleFactor_apply]
  · rw [oscScaleFactor_apply, Real.rpow_sub (div_pos ht ht_st), Real.rpow_one]
    have hn0 : n ≠ 0 := hn.ne'
    field_simp [ht.ne', ht_st.ne', hn0]

/-- Relation `1 / (Γ * t_st) = (3 * n / (n + 1)) * (H_st / Γ)` when
`H_st = (n + 1) / (3 * n * t_st)` (`main.tex:1257-1258`). -/
lemma inv_decayRate_mul_time_eq {Γ H_st t_st n : ℝ} (hΓ : Γ ≠ 0) (ht_st : t_st ≠ 0)
    (hn : 0 < n) (hH : H_st = (n + 1) / (3 * n * t_st)) :
    1 / (Γ * t_st) = (3 * n / (n + 1)) * (H_st / Γ) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hn1 : n + 1 ≠ 0 := by linarith
  rw [hH]
  field_simp [hΓ, ht_st, hn0, hn1]

private lemma appendixA_integrand_eq {t_st Γ p s : ℝ} (ht_st : 0 < t_st) (hs : 0 ≤ s) :
    (s / t_st) ^ p * Γ * Real.exp (-Γ * (s - t_st)) =
      (t_st ^ (-p) * Γ * Real.exp (Γ * t_st)) * (s ^ ((p + 1) - 1) * Real.exp (-(Γ * s))) := by
  rw [Real.div_rpow hs ht_st.le, Real.rpow_neg ht_st.le, add_sub_cancel_right,
    show -Γ * (s - t_st) = Γ * t_st + -(Γ * s) by ring, Real.exp_add]
  ring

private lemma appendixA_shifted_integrand_eq {t_st Γ p u : ℝ} (ht_st : 0 < t_st) (hu : 0 ≤ u) :
    (u / t_st) ^ p * Γ * Real.exp (-Γ * u) =
      (t_st ^ (-p) * Γ) * (u ^ ((p + 1) - 1) * Real.exp (-(Γ * u))) := by
  rw [Real.div_rpow hu ht_st.le, Real.rpow_neg ht_st.le, add_sub_cancel_right, neg_mul]
  ring

/-- Integrability of the Appendix A decay integrand on `Set.Ioi t_st`. -/
lemma appendixA_decay_integrableOn {t_st Γ n : ℝ} (ht_st : 0 < t_st) (hΓ : 0 < Γ) :
    IntegrableOn (fun s ↦ (s / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * (s - t_st)))
      (Ioi t_st) := by
  have hint : IntegrableOn
      (fun s ↦ (t_st ^ (-((n + 1) / (3 * n))) * Γ * Real.exp (Γ * t_st)) *
        (s ^ (((n + 1) / (3 * n) + 1) - 1) * Real.exp (-(Γ * s)))) (Ioi t_st) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (s := (n + 1) / (3 * n) + 1) hΓ ht_st).const_mul
        (t_st ^ (-((n + 1) / (3 * n))) * Γ * Real.exp (Γ * t_st))
  exact hint.congr_fun (fun s (hs : t_st < s) ↦
    (appendixA_integrand_eq ht_st (ht_st.trans hs).le).symm) measurableSet_Ioi

/-- Exact improper integral evaluation on `(t_st, ∞)` (`main.tex:1254-1261`) via
`Real.integral_Ioi_rpow_mul_exp_neg_mul`. -/
theorem appendixA_decay_integral_eq {t_st Γ n : ℝ} (ht_st : 0 < t_st) (hΓ : 0 < Γ) (hn : 0 < n) :
    ∫ s in Ioi t_st, (s / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * (s - t_st)) =
      Real.exp (Γ * t_st) * (Γ * t_st) ^ (-((n + 1) / (3 * n))) *
        Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st) := by
  set p : ℝ := (n + 1) / (3 * n)
  have hp1 : (4 * n + 1) / (3 * n) = p + 1 := by
    dsimp [p]; field_simp [hn.ne']; ring
  have hcongr : ∫ s in Ioi t_st, (s / t_st) ^ p * Γ * Real.exp (-Γ * (s - t_st)) =
      ∫ s in Ioi t_st,
        (t_st ^ (-p) * Γ * Real.exp (Γ * t_st)) * (s ^ ((p + 1) - 1) * Real.exp (-(Γ * s))) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : t_st < s) ↦
      appendixA_integrand_eq ht_st (ht_st.trans hs).le
  rw [hcongr, integral_const_mul, hp1, Real.integral_Ioi_rpow_mul_exp_neg_mul (p + 1) hΓ ht_st.le]
  have hpow : t_st ^ (-p) * Γ * Γ ^ (-(p + 1)) = (Γ * t_st) ^ (-p) := by
    have hΓpow : Γ * Γ ^ (-(p + 1)) = Γ ^ (-p) := by
      conv_lhs => lhs; rw [← Real.rpow_one Γ]
      rw [← Real.rpow_add hΓ, show (1 : ℝ) + -(p + 1) = -p by ring]
    rw [Real.mul_rpow hΓ.le ht_st.le, mul_assoc (t_st ^ (-p)), hΓpow, mul_comm]
  calc
    t_st ^ (-p) * Γ * Real.exp (Γ * t_st) *
        (Γ ^ (-(p + 1)) * Real.upperIncompleteGamma (p + 1) (Γ * t_st))
        = Real.exp (Γ * t_st) * (t_st ^ (-p) * Γ * Γ ^ (-(p + 1))) *
            Real.upperIncompleteGamma (p + 1) (Γ * t_st) := by ring
    _ = Real.exp (Γ * t_st) * (Γ * t_st) ^ (-p) *
          Real.upperIncompleteGamma (p + 1) (Γ * t_st) := by rw [hpow]

/-- For `t → ∞`, the finite-time integral inside `boltzmannRadSol` with `oscScaleFactor`
converges to the exact Appendix A upper incomplete Gamma integral. -/
theorem boltzmannRadSol_integral_tendsto_Ioi {a_st t_st Γ n : ℝ} (ha : a_st ≠ 0)
    (ht_st : 0 < t_st) (hΓ : 0 < Γ) (hn : 0 < n) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ s in t_st..t,
        (oscScaleFactor a_st t_st n s / oscScaleFactor a_st t_st n t_st) * Γ *
          Real.exp (-Γ * (s - t_st)))
      Filter.atTop
      (nhds (Real.exp (Γ * t_st) * (Γ * t_st) ^ (-((n + 1) / (3 * n))) *
        Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st))) := by
  have hint := appendixA_decay_integrableOn (n := n) ht_st hΓ
  have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi t_st hint tendsto_id
  rw [appendixA_decay_integral_eq ht_st hΓ hn] at htend
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t_st] with t ht
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  change s ∈ uIcc t_st t at hs
  rw [uIcc_of_le ht] at hs
  rw [oscScaleFactor_apply, oscScaleFactor_apply, div_self ht_st.ne',
    Real.one_rpow, mul_one, mul_div_cancel_left₀ _ ha]

/-- Exact shifted `Ioi 0` integral (`main.tex:1257-1258`) via
`Real.integral_Ioi_zero_rpow_mul_exp_neg_mul`. -/
theorem appendixA_shifted_integral_eq {t_st Γ n : ℝ} (ht_st : 0 < t_st) (hΓ : 0 < Γ) (hn : 0 < n) :
    ∫ u in Ioi (0 : ℝ), (u / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * u) =
      (Γ * t_st) ^ (-((n + 1) / (3 * n))) * Real.Gamma ((4 * n + 1) / (3 * n)) := by
  set p : ℝ := (n + 1) / (3 * n)
  have hp1 : (4 * n + 1) / (3 * n) = p + 1 := by
    dsimp [p]; field_simp [hn.ne']; ring
  have hp1_pos : 0 < p + 1 := by dsimp [p]; positivity
  have hcongr : ∫ u in Ioi (0 : ℝ), (u / t_st) ^ p * Γ * Real.exp (-Γ * u) =
      ∫ u in Ioi (0 : ℝ), (t_st ^ (-p) * Γ) * (u ^ ((p + 1) - 1) * Real.exp (-(Γ * u))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : (0 : ℝ) < u) ↦
      appendixA_shifted_integrand_eq ht_st hu.le
  rw [hcongr, integral_const_mul, hp1, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp1_pos hΓ]
  have hpow : t_st ^ (-p) * Γ * Γ ^ (-(p + 1)) = (Γ * t_st) ^ (-p) := by
    have hΓpow : Γ * Γ ^ (-(p + 1)) = Γ ^ (-p) := by
      conv_lhs => lhs; rw [← Real.rpow_one Γ]
      rw [← Real.rpow_add hΓ, show (1 : ℝ) + -(p + 1) = -p by ring]
    rw [Real.mul_rpow hΓ.le ht_st.le, mul_assoc (t_st ^ (-p)), hΓpow, mul_comm]
  rw [← mul_assoc, hpow]

/-- Shifted `Ioi 0` integral expressed in terms of `H_st / Γ` when
`H_st = (n + 1) / (3 * n * t_st)`. -/
theorem appendixA_shifted_integral_eq_hubble {t_st Γ H_st n : ℝ} (ht_st : 0 < t_st) (hΓ : 0 < Γ)
    (hn : 0 < n) (hH : H_st = (n + 1) / (3 * n * t_st)) :
    ∫ u in Ioi (0 : ℝ), (u / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * u) =
      ((3 * n / (n + 1)) * (H_st / Γ)) ^ ((n + 1) / (3 * n)) *
        Real.Gamma ((4 * n + 1) / (3 * n)) := by
  rw [appendixA_shifted_integral_eq ht_st hΓ hn, Real.rpow_neg (mul_pos hΓ ht_st).le,
    ← Real.inv_rpow (mul_pos hΓ ht_st).le, ← one_div,
    inv_decayRate_mul_time_eq hΓ.ne' ht_st.ne' hn hH]

/-- The exact `(t_st, ∞)` decay integral strictly dominates
`(Γ * t_st) ^ (-p) * Γ(p + 1, Γ * t_st)`. -/
theorem appendixA_decay_integral_gt_scaledUpperGamma {t_st Γ n : ℝ} (ht_st : 0 < t_st) (hΓ : 0 < Γ)
    (hn : 0 < n) :
    (Γ * t_st) ^ (-((n + 1) / (3 * n))) *
        Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st) <
      ∫ s in Ioi t_st, (s / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * (s - t_st)) := by
  rw [appendixA_decay_integral_eq ht_st hΓ hn]
  have hexp : 1 < Real.exp (Γ * t_st) := Real.one_lt_exp_iff.mpr (mul_pos hΓ ht_st)
  have hpos : 0 < (Γ * t_st) ^ (-((n + 1) / (3 * n))) *
      Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st) :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hΓ ht_st) _)
      (Real.upperIncompleteGamma_pos (by positivity) _)
  simpa only [one_mul, mul_assoc] using mul_lt_mul_of_pos_right hexp hpos

/-- The exact `(t_st, ∞)` decay integral strictly dominates the shifted `(0, ∞)` Gamma-function
integral `(Γ * t_st) ^ (-p) * Γ(p + 1)`. -/
theorem appendixA_decay_integral_gt_shifted {t_st Γ n : ℝ} (ht_st : 0 < t_st) (hΓ : 0 < Γ)
    (hn : 0 < n) :
    ∫ u in Ioi (0 : ℝ), (u / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * u) <
      ∫ s in Ioi t_st, (s / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * (s - t_st)) := by
  rw [appendixA_shifted_integral_eq ht_st hΓ hn, appendixA_decay_integral_eq ht_st hΓ hn]
  set p : ℝ := (n + 1) / (3 * n)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : (4 * n + 1) / (3 * n) = p + 1 := by
    dsimp [p]; field_simp [hn.ne']; ring
  let F : ℝ → ℝ := fun x ↦ Real.exp x * Real.upperIncompleteGamma (p + 1) x
  have hF_cont : Continuous F :=
    Real.continuous_exp.mul (Real.continuous_upperIncompleteGamma (by linarith))
  have hF_deriv : ∀ x ∈ interior (Ici (0 : ℝ)), 0 < deriv F x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := hx
    have hd1 := Real.hasDerivAt_exp x
    have hd2 := Real.hasDerivAt_upperIncompleteGamma (p + 1) hx_pos
    have hdx : HasDerivAt F
        (Real.exp x * Real.upperIncompleteGamma (p + 1) x +
          Real.exp x * (-(x ^ ((p + 1) - 1) * Real.exp (-x)))) x := hd1.mul hd2
    rw [hdx.deriv, add_sub_cancel_right,
      Real.upperIncompleteGamma_add_one hp hx_pos.le]
    have heq : Real.exp x * (p * Real.upperIncompleteGamma p x + x ^ p * Real.exp (-x)) +
        Real.exp x * -(x ^ p * Real.exp (-x)) =
        p * Real.exp x * Real.upperIncompleteGamma p x := by ring
    rw [heq]
    exact mul_pos (mul_pos hp (Real.exp_pos x)) (Real.upperIncompleteGamma_pos hp x)
  have hmono : StrictMonoOn F (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hF_cont.continuousOn hF_deriv
  have hlt : F 0 < F (Γ * t_st) := hmono self_mem_Ici (mul_pos hΓ ht_st).le (mul_pos hΓ ht_st)
  have hF0 : F 0 = Real.Gamma (p + 1) := by
    dsimp [F]; rw [Real.exp_zero, one_mul, Real.upperIncompleteGamma_zero_right (by linarith)]
  rw [hF0] at hlt
  dsimp only [F] at hlt
  rw [← hp1] at hlt
  have hgt : Real.Gamma ((4 * n + 1) / (3 * n)) <
      Real.exp (Γ * t_st) * Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st) := hlt
  have hrpow : 0 < (Γ * t_st) ^ (-p) := Real.rpow_pos_of_pos (mul_pos hΓ ht_st) _
  calc
    (Γ * t_st) ^ (-p) * Real.Gamma ((4 * n + 1) / (3 * n))
        < (Γ * t_st) ^ (-p) *
            (Real.exp (Γ * t_st) * Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st)) :=
          mul_lt_mul_of_pos_left hgt hrpow
    _ = Real.exp (Γ * t_st) * (Γ * t_st) ^ (-p) *
          Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) (Γ * t_st) := by ring

/-- Along any filter where `Γ * t_st → 0⁺` (`Γ ≪ H_st`), the exact `(t_st, ∞)` decay integral is
asymptotically equivalent (ratio `→ 1`) to `(Γ * t_st) ^ (-p) * Γ(p + 1)`. -/
theorem appendixA_decay_integral_tendsto_ratio {ι : Type*} {F : Filter ι} {Γ t_st : ι → ℝ}
    {n : ℝ} (hn : 0 < n) (hpos : ∀ᶠ i in F, 0 < Γ i ∧ 0 < t_st i)
    (htend : Filter.Tendsto (fun i ↦ Γ i * t_st i) F (nhds 0)) :
    Filter.Tendsto
      (fun i ↦
        (∫ s in Ioi (t_st i),
          (s / t_st i) ^ ((n + 1) / (3 * n)) * Γ i * Real.exp (-Γ i * (s - t_st i))) /
        ((Γ i * t_st i) ^ (-((n + 1) / (3 * n))) * Real.Gamma ((4 * n + 1) / (3 * n))))
      F (nhds 1) := by
  have hs_pos : 0 < (4 * n + 1) / (3 * n) := by positivity
  have hG_pos : 0 < Real.Gamma ((4 * n + 1) / (3 * n)) := Real.Gamma_pos_of_pos hs_pos
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦
        Real.exp x * Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) x /
          Real.Gamma ((4 * n + 1) / (3 * n)))
      (nhds 0) (nhds 1) := by
    have hcont : Continuous (fun x : ℝ ↦
        Real.exp x * Real.upperIncompleteGamma ((4 * n + 1) / (3 * n)) x /
          Real.Gamma ((4 * n + 1) / (3 * n))) :=
      ((Real.continuous_exp.mul (Real.continuous_upperIncompleteGamma hs_pos)).div_const _)
    simpa [Real.exp_zero, Real.upperIncompleteGamma_zero_right hs_pos, div_self hG_pos.ne']
      using (hcont.continuousAt (x := 0)).tendsto
  refine (hlim.comp htend).congr' ?_
  filter_upwards [hpos] with i ⟨hΓi, hti⟩
  rw [appendixA_decay_integral_eq hti hΓi hn]
  have hrpow_ne : (Γ i * t_st i) ^ (-((n + 1) / (3 * n))) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos hΓi hti) _).ne'
  dsimp only [Function.comp_def]
  field_simp [hrpow_ne, hG_pos.ne']

/-- Specialization of `appendixA_decay_integral_tendsto_ratio` for fixed `Γ > 0` as `t_st → 0⁺`. -/
theorem appendixA_decay_integral_tendsto_ratio_nhdsGT_zero {Γ n : ℝ} (hΓ : 0 < Γ) (hn : 0 < n) :
    Filter.Tendsto
      (fun t_st : ℝ ↦
        (∫ s in Ioi t_st,
          (s / t_st) ^ ((n + 1) / (3 * n)) * Γ * Real.exp (-Γ * (s - t_st))) /
        ((Γ * t_st) ^ (-((n + 1) / (3 * n))) * Real.Gamma ((4 * n + 1) / (3 * n))))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  refine appendixA_decay_integral_tendsto_ratio hn ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨hΓ, ht⟩
  · simpa [mul_zero] using
      (tendsto_const_nhds (x := Γ)).mul
        (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto

/-- Background Hubble transition `H_st = H_END * (a_END / a_st) ^ (3 * n / (n + 1))` from
`3 H_st² M_pl² = 3 H_END² M_pl² (a_END / a_st)^{6n/(n+1)}`. -/
theorem hubble_st_eq_of_bgScaling {H_st H_END Mpl a_END a_st n : ℝ} (hM : 0 < Mpl)
    (hHst : 0 ≤ H_st) (hHEND : 0 ≤ H_END) (haEND : 0 < a_END) (hast : 0 < a_st)
    (hn1 : n + 1 ≠ 0)
    (hfried : 3 * H_st ^ 2 * Mpl ^ 2 =
      3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_st) ^ (6 * n / (n + 1))) :
    H_st = H_END * (a_END / a_st) ^ (3 * n / (n + 1)) := by
  have ha_pos : 0 < a_END / a_st := div_pos haEND hast
  have hsq : H_st ^ 2 = (H_END * (a_END / a_st) ^ (3 * n / (n + 1))) ^ 2 := by
    have hM2 : Mpl ^ 2 ≠ 0 := (sq_pos_of_pos hM).ne'
    have hpow : ((a_END / a_st) ^ (3 * n / (n + 1))) ^ 2 =
        (a_END / a_st) ^ (6 * n / (n + 1)) := by
      rw [← Real.rpow_natCast ((a_END / a_st) ^ _), ← Real.rpow_mul ha_pos.le]
      congr 1; field_simp [hn1]; ring
    rw [mul_pow, hpow]
    have h3 : 3 * Mpl ^ 2 ≠ 0 := by positivity
    calc
      H_st ^ 2 = (3 * H_st ^ 2 * Mpl ^ 2) / (3 * Mpl ^ 2) := by field_simp [h3]
      _ = (3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_st) ^ (6 * n / (n + 1))) / (3 * Mpl ^ 2) := by
          rw [hfried]
      _ = H_END ^ 2 * (a_END / a_st) ^ (6 * n / (n + 1)) := by field_simp [h3]
  rw [← Real.sqrt_sq hHst, hsq, Real.sqrt_sq (by positivity)]

/-- Scale-factor transition identity
`(H_st / Γ)^((n+1)/(3n)) = (H_END / Γ)^((n+1)/(3n)) * (a_END / a_st)` (`main.tex:1259-1260`). -/
theorem hubble_ratio_rpow_transition {H_st H_END Γ a_END a_st n : ℝ} (hΓ : 0 < Γ)
    (hHEND : 0 ≤ H_END) (haEND : 0 < a_END) (hast : 0 < a_st) (hn : n ≠ 0) (hn1 : n + 1 ≠ 0)
    (hH : H_st = H_END * (a_END / a_st) ^ (3 * n / (n + 1))) :
    (H_st / Γ) ^ ((n + 1) / (3 * n)) =
      (H_END / Γ) ^ ((n + 1) / (3 * n)) * (a_END / a_st) := by
  have ha_pos : 0 < a_END / a_st := div_pos haEND hast
  have hexp : (3 * n / (n + 1)) * ((n + 1) / (3 * n)) = 1 := by field_simp [hn, hn1]
  rw [hH, mul_div_right_comm, Real.mul_rpow (div_nonneg hHEND hΓ.le) (Real.rpow_nonneg ha_pos.le _),
    ← Real.rpow_mul ha_pos.le, hexp, Real.rpow_one]

/-- Transition of the post-decay radiation energy density from `t_st` to `t_END`
(`main.tex:1265-1270`): `⟨ρ_st⟩ * (H_st / Γ)^((n+1)/(3n)) * (a_st / a t)^4` equals
`⟨ρ_END⟩ * (H_END / Γ)^((n+1)/(3n)) * (a_END / a t)^4`. -/
theorem appendixA_radEnergyDensity_eq {ρ_st ρ_END H_st H_END Γ a_st a_END at_val n : ℝ}
    (hΓ : 0 < Γ) (hHEND : 0 ≤ H_END) (hast : 0 < a_st) (haEND : 0 < a_END) (hat : at_val ≠ 0)
    (hn : n ≠ 0) (hn1 : n + 1 ≠ 0)
    (hH : H_st = H_END * (a_END / a_st) ^ (3 * n / (n + 1)))
    (hρ : ρ_END = ρ_st * (a_st / a_END) ^ 3) :
    ρ_st * (H_st / Γ) ^ ((n + 1) / (3 * n)) * (a_st / at_val) ^ 4 =
      ρ_END * (H_END / Γ) ^ ((n + 1) / (3 * n)) * (a_END / at_val) ^ 4 := by
  rw [hubble_ratio_rpow_transition hΓ hHEND haEND hast hn hn1 hH, hρ]
  field_simp [hast.ne', haEND.ne', hat]

/-- Appendix A reheating temperature Eq. `(121)` (`main.tex:1300-1305`) in the background-dominated
decay regime. -/
@[expose]
noncomputable def appendixAReheatingTemp (gReh Θ₁ Γ H_END Mpl n : ℝ) : ℝ :=
  reheatingTempPrefactor gReh * (H_END / Γ) ^ ((n + 1) / (4 * (n - 2))) *
    Θ₁ ^ (3 * n / (4 * (n - 2))) * Real.sqrt (H_END * Mpl)

/-- Function-level unfolding of `appendixAReheatingTemp`. -/
lemma appendixAReheatingTemp_def :
    appendixAReheatingTemp = fun gReh Θ₁ Γ H_END Mpl n ↦
      reheatingTempPrefactor gReh * (H_END / Γ) ^ ((n + 1) / (4 * (n - 2))) *
        Θ₁ ^ (3 * n / (4 * (n - 2))) * Real.sqrt (H_END * Mpl) := rfl

/-- Pointwise evaluation of `appendixAReheatingTemp`. -/
@[simp, grind =]
lemma appendixAReheatingTemp_apply (gReh Θ₁ Γ H_END Mpl n : ℝ) :
    appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n =
      reheatingTempPrefactor gReh * (H_END / Γ) ^ ((n + 1) / (4 * (n - 2))) *
        Θ₁ ^ (3 * n / (4 * (n - 2))) * Real.sqrt (H_END * Mpl) := rfl

/-- Eq. `(119)` (`main.tex:1284-1287`): equating background and Appendix A radiation densities at
reheating gives `Θ₁ = (Γ / H_END)^((n+1)/(3n)) * (a_END / a_reh)^(2*(n-2)/(n+1))`. -/
theorem appendixA_theta1_eq_at_reheating {ρ_B_END a_END a_reh Θ₁ Γ H_END n : ℝ}
    (hρ : 0 < ρ_B_END) (haEND : 0 < a_END) (hareh : 0 < a_reh) (hΓ : 0 < Γ) (hH : 0 < H_END)
    (hn1 : n + 1 ≠ 0)
    (heq : ρ_B_END * (a_END / a_reh) ^ (6 * n / (n + 1)) =
      ρ_B_END * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) * (a_END / a_reh) ^ (4 : ℝ)) :
    Θ₁ = (Γ / H_END) ^ ((n + 1) / (3 * n)) * (a_END / a_reh) ^ (2 * (n - 2) / (n + 1)) := by
  have ha_pos : 0 < a_END / a_reh := div_pos haEND hareh
  have hsub : 6 * n / (n + 1) - 4 = 2 * (n - 2) / (n + 1) := by field_simp [hn1]; ring
  have hinv : ((H_END / Γ) ^ ((n + 1) / (3 * n)))⁻¹ = (Γ / H_END) ^ ((n + 1) / (3 * n)) := by
    rw [← Real.inv_rpow (div_pos hH hΓ).le, inv_div]
  have hdiv : (a_END / a_reh) ^ (6 * n / (n + 1)) / (a_END / a_reh) ^ (4 : ℝ) =
      Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) := by
    have h4 : (a_END / a_reh) ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos 4).ne'
    calc
      (a_END / a_reh) ^ (6 * n / (n + 1)) / (a_END / a_reh) ^ (4 : ℝ)
          = (ρ_B_END * (a_END / a_reh) ^ (6 * n / (n + 1))) /
              (ρ_B_END * (a_END / a_reh) ^ (4 : ℝ)) := by field_simp [hρ.ne']
      _ = (ρ_B_END * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) * (a_END / a_reh) ^ (4 : ℝ)) /
            (ρ_B_END * (a_END / a_reh) ^ (4 : ℝ)) := by rw [heq]
      _ = Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) := by field_simp [hρ.ne', h4]
  rw [← Real.rpow_sub ha_pos, hsub] at hdiv
  have hHΓ_ne : (H_END / Γ) ^ ((n + 1) / (3 * n)) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hH hΓ) _).ne'
  calc
    Θ₁ = (Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n))) * ((H_END / Γ) ^ ((n + 1) / (3 * n)))⁻¹ := by
        field_simp [hHΓ_ne]
    _ = (a_END / a_reh) ^ (2 * (n - 2) / (n + 1)) * (Γ / H_END) ^ ((n + 1) / (3 * n)) := by
        rw [← hdiv, hinv]
    _ = (Γ / H_END) ^ ((n + 1) / (3 * n)) * (a_END / a_reh) ^ (2 * (n - 2) / (n + 1)) := by ring

/-- Eq. `(120)` (`main.tex:1290-1295`): Appendix A radiation energy density at reheating equals
`ρ_{B,END} * (H_END / Γ)^((n+1)/(n-2)) * Θ₁^(3n/(n-2))`. -/
theorem appendixA_radEnergyDensity_at_reheating {ρ_B_END a_END a_reh Θ₁ Γ H_END n : ℝ}
    (hρ : 0 < ρ_B_END) (haEND : 0 < a_END) (hareh : 0 < a_reh) (hΘ : 0 < Θ₁) (hΓ : 0 < Γ)
    (hH : 0 < H_END) (hn : n ≠ 0) (hn1 : n + 1 ≠ 0) (hn2 : n - 2 ≠ 0)
    (heq : ρ_B_END * (a_END / a_reh) ^ (6 * n / (n + 1)) =
      ρ_B_END * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) * (a_END / a_reh) ^ (4 : ℝ)) :
    ρ_B_END * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) * (a_END / a_reh) ^ (4 : ℝ) =
      ρ_B_END * (H_END / Γ) ^ ((n + 1) / (n - 2)) * Θ₁ ^ (3 * n / (n - 2)) := by
  have ha_pos : 0 < a_END / a_reh := div_pos haEND hareh
  have hΘ_eq := appendixA_theta1_eq_at_reheating hρ haEND hareh hΓ hH hn1 heq
  have hpq : (2 * (n - 2) / (n + 1)) * ((n + 1) / (2 * (n - 2))) = 1 := by field_simp [hn1, hn2]
  have hr : a_END / a_reh =
      (Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n))) ^ ((n + 1) / (2 * (n - 2))) := by
    have hmul : (a_END / a_reh) ^ (2 * (n - 2) / (n + 1)) =
        Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) := by
      have hcancel : (Γ / H_END) ^ ((n + 1) / (3 * n)) *
          (H_END / Γ) ^ ((n + 1) / (3 * n)) = 1 := by
        rw [← Real.mul_rpow (div_pos hΓ hH).le (div_pos hH hΓ).le,
          div_mul_div_cancel₀ hH.ne', div_self hΓ.ne', Real.one_rpow]
      rw [hΘ_eq, mul_right_comm, hcancel, one_mul]
    rw [← hmul, ← Real.rpow_mul ha_pos.le, hpq, Real.rpow_one]
  have hr4 : (a_END / a_reh) ^ (4 : ℝ) =
      Θ₁ ^ (2 * (n + 1) / (n - 2)) * (H_END / Γ) ^ (2 * (n + 1) ^ 2 / (3 * n * (n - 2))) := by
    have hexp4 : ((n + 1) / (2 * (n - 2))) * 4 = 2 * (n + 1) / (n - 2) := by
      field_simp [hn2]; ring
    have hexpH : ((n + 1) / (3 * n)) * (2 * (n + 1) / (n - 2)) =
        2 * (n + 1) ^ 2 / (3 * n * (n - 2)) := by field_simp [hn, hn2]
    rw [hr, ← Real.rpow_mul (by positivity), hexp4,
      Real.mul_rpow hΘ.le (Real.rpow_nonneg (div_pos hH hΓ).le _),
      ← Real.rpow_mul (div_pos hH hΓ).le, hexpH]
  have h1 : 1 + 2 * (n + 1) / (n - 2) = 3 * n / (n - 2) := by field_simp [hn2]; ring
  have h2 : (n + 1) / (3 * n) + 2 * (n + 1) ^ 2 / (3 * n * (n - 2)) = (n + 1) / (n - 2) := by
    field_simp [hn, hn2]; ring
  rw [hr4]
  have hΘ_comb : Θ₁ * Θ₁ ^ (2 * (n + 1) / (n - 2)) = Θ₁ ^ (3 * n / (n - 2)) := by
    nth_rw 1 [← Real.rpow_one Θ₁]; rw [← Real.rpow_add hΘ, h1]
  have hH_comb : (H_END / Γ) ^ ((n + 1) / (3 * n)) *
      (H_END / Γ) ^ (2 * (n + 1) ^ 2 / (3 * n * (n - 2))) =
      (H_END / Γ) ^ ((n + 1) / (n - 2)) := by
    rw [← Real.rpow_add (div_pos hH hΓ), h2]
  calc
    ρ_B_END * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) *
        (Θ₁ ^ (2 * (n + 1) / (n - 2)) * (H_END / Γ) ^ (2 * (n + 1) ^ 2 / (3 * n * (n - 2))))
        = ρ_B_END * ((H_END / Γ) ^ ((n + 1) / (3 * n)) *
              (H_END / Γ) ^ (2 * (n + 1) ^ 2 / (3 * n * (n - 2)))) *
            (Θ₁ * Θ₁ ^ (2 * (n + 1) / (n - 2))) := by ring
    _ = ρ_B_END * (H_END / Γ) ^ ((n + 1) / (n - 2)) * Θ₁ ^ (3 * n / (n - 2)) := by
        rw [hΘ_comb, hH_comb]

/-- Eq. `(121)` (`main.tex:1300-1305`): applying the Stefan–Boltzmann law to `ρ_{r,reh}` yields
`appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n`. -/
theorem appendixAReheatingTemp_eq_stefanBoltzmann {gReh Θ₁ Γ H_END Mpl n ρ_B_END ρ_r_reh : ℝ}
    (hg : 0 ≤ gReh) (hΘ : 0 < Θ₁) (hΓ : 0 < Γ) (hH : 0 < H_END) (hM : 0 ≤ Mpl) (hn : 2 < n)
    (hρB : ρ_B_END = 3 * H_END ^ 2 * Mpl ^ 2)
    (hρr : ρ_r_reh = ρ_B_END * (H_END / Γ) ^ ((n + 1) / (n - 2)) * Θ₁ ^ (3 * n / (n - 2))) :
    stefanBoltzmannPrefactor gReh * ρ_r_reh ^ ((1 : ℝ) / 4) =
      appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n := by
  have hn2 : n - 2 ≠ 0 := by linarith
  have hHM : 0 ≤ H_END * Mpl := mul_nonneg hH.le hM
  have hexp1 : ((n + 1) / (n - 2)) * ((1 : ℝ) / 4) = (n + 1) / (4 * (n - 2)) := by
    field_simp [hn2]
  have hexp2 : (3 * n / (n - 2)) * ((1 : ℝ) / 4) = 3 * n / (4 * (n - 2)) := by
    field_simp [hn2]
  rw [hρr, hρB,
    show 3 * H_END ^ 2 * Mpl ^ 2 * (H_END / Γ) ^ ((n + 1) / (n - 2)) * Θ₁ ^ (3 * n / (n - 2)) =
      3 * (H_END * Mpl) ^ 2 * ((H_END / Γ) ^ ((n + 1) / (n - 2)) * Θ₁ ^ (3 * n / (n - 2))) by
      ring,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg (div_pos hH hΓ).le _) (Real.rpow_nonneg hΘ.le _),
    ← Real.rpow_natCast (H_END * Mpl) 2, ← Real.rpow_mul hHM,
    show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.rpow_mul (div_pos hH hΓ).le, ← Real.rpow_mul hΘ.le, hexp1, hexp2,
    appendixAReheatingTemp_apply, reheatingTempPrefactor_eq_stefanBoltzmann_mul hg]
  ring

/-- Exact equivalence between Eq. `(27)` (`reheatingTempBefore`) and Eq. `(121)`
(`appendixAReheatingTemp`) when `F_n(Θ₁, Θ₂)` is replaced by the background-dominated leading root
`Θ₂ ^ ((n + 1) / (2 * n))` with `Θ₂ = (Γ / H_END) ^ 2` (`main.tex:1306`). -/
theorem reheatingTempBefore_leadingRoot_eq_appendixA {gReh Θ₁ Γ H_END Mpl n : ℝ}
    (hΘ : 0 < Θ₁) (hΓ : 0 < Γ) (hH : 0 < H_END) (hn : 0 < n) (hn2 : n - 2 ≠ 0) :
    reheatingTempPrefactor gReh *
        (Θ₁ ^ 3 / ((Γ / H_END) ^ 2) ^ ((n + 1) / (2 * n))) ^ (n / (4 * (n - 2))) *
        Real.sqrt (H_END * Mpl) =
      appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n := by
  have hΓH : 0 < Γ / H_END := div_pos hΓ hH
  have hroot : ((Γ / H_END) ^ 2) ^ ((n + 1) / (2 * n)) = (Γ / H_END) ^ ((n + 1) / n) := by
    rw [← Real.rpow_natCast (Γ / H_END) 2, ← Real.rpow_mul hΓH.le]
    congr 1; field_simp [hn.ne']; ring
  have hexp1 : 3 * (n / (4 * (n - 2))) = 3 * n / (4 * (n - 2)) := by ring
  have hexp2 : ((n + 1) / n) * (n / (4 * (n - 2))) = (n + 1) / (4 * (n - 2)) := by
    field_simp [hn.ne', hn2]
  rw [hroot, Real.div_rpow (pow_nonneg hΘ.le 3) (Real.rpow_nonneg hΓH.le _),
    ← Real.rpow_natCast Θ₁ 3, Nat.cast_ofNat, ← Real.rpow_mul hΘ.le,
    ← Real.rpow_mul hΓH.le, hexp1, hexp2, div_eq_mul_inv,
    ← Real.inv_rpow hΓH.le, inv_div, appendixAReheatingTemp_apply]
  ring

/-- Upper bound `scaleRatioBeforeRoot n Θ₁ Θ₂ ≤ Θ₂ ^ ((n + 1) / (2 * n))` in the positive
parameter domain (`0 < n`, `0 ≤ Θ₁`, `0 < Θ₂`). -/
lemma scaleRatioBeforeRoot_le_leadingRoot {n Θ₁ Θ₂ : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁)
    (h₂ : 0 < Θ₂) :
    scaleRatioBeforeRoot n Θ₁ Θ₂ ≤ Θ₂ ^ ((n + 1) / (2 * n)) := by
  have hx := scaleRatioBeforeRoot_pos hn h₁ h₂
  have hspec := scaleRatioBeforeRoot_spec hn h₁ h₂
  rw [friedmannBeforePoly_apply] at hspec
  have hle : scaleRatioBeforeRoot n Θ₁ Θ₂ ^ (2 * n / (n + 1)) ≤ Θ₂ := by
    linarith [mul_nonneg h₁ hx.le]
  have hp : ((2 * n / (n + 1)) * ((n + 1) / (2 * n))) = 1 := by
    field_simp [hn.ne', (show n + 1 ≠ 0 by linarith)]
  calc
    scaleRatioBeforeRoot n Θ₁ Θ₂
        = (scaleRatioBeforeRoot n Θ₁ Θ₂ ^ (2 * n / (n + 1))) ^ ((n + 1) / (2 * n)) := by
          rw [← Real.rpow_mul hx.le, hp, Real.rpow_one]
    _ ≤ Θ₂ ^ ((n + 1) / (2 * n)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hle (by positivity)

/-- Quantitative sandwich bounds on `scaleRatioBeforeRoot n Θ₁ Θ₂ / Θ₂ ^ ((n + 1) / (2 * n))` in
terms of the radiation-to-background ratio parameter `Θ₁ * Θ₂ ^ ((n + 1) / (2 * n)) / Θ₂`. -/
theorem scaleRatioBeforeRoot_div_leadingRoot_bounds {n Θ₁ Θ₂ : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁)
    (h₂ : 0 < Θ₂) (hsmall : Θ₁ * Θ₂ ^ ((n + 1) / (2 * n)) / Θ₂ ≤ 1) :
    (1 - Θ₁ * Θ₂ ^ ((n + 1) / (2 * n)) / Θ₂) ^ ((n + 1) / (2 * n)) ≤
        scaleRatioBeforeRoot n Θ₁ Θ₂ / Θ₂ ^ ((n + 1) / (2 * n)) ∧
      scaleRatioBeforeRoot n Θ₁ Θ₂ / Θ₂ ^ ((n + 1) / (2 * n)) ≤ 1 := by
  set x := scaleRatioBeforeRoot n Θ₁ Θ₂
  set x₀ := Θ₂ ^ ((n + 1) / (2 * n))
  have hx : 0 < x := scaleRatioBeforeRoot_pos hn h₁ h₂
  have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos h₂ _
  have hx_le : x ≤ x₀ := scaleRatioBeforeRoot_le_leadingRoot hn h₁ h₂
  have hspec := scaleRatioBeforeRoot_spec hn h₁ h₂
  rw [friedmannBeforePoly_apply] at hspec
  have hxp : x₀ ^ (2 * n / (n + 1)) = Θ₂ := by
    dsimp [x₀]
    rw [← Real.rpow_mul h₂.le, show ((n + 1) / (2 * n)) * (2 * n / (n + 1)) = 1 by
      field_simp [hn.ne', (show n + 1 ≠ 0 by linarith)], Real.rpow_one]
  have hratio_pow : (x / x₀) ^ (2 * n / (n + 1)) = 1 - Θ₁ * x / Θ₂ := by
    rw [Real.div_rpow hx.le hx₀.le, hxp]
    have hx_eq : x ^ (2 * n / (n + 1)) = Θ₂ - Θ₁ * x := by linarith
    rw [hx_eq]; field_simp [h₂.ne']
  have hle_delta : Θ₁ * x / Θ₂ ≤ Θ₁ * x₀ / Θ₂ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le h₁) h₂.le
  have hlow_pow : 1 - Θ₁ * x₀ / Θ₂ ≤ (x / x₀) ^ (2 * n / (n + 1)) := by
    rw [hratio_pow]; linarith
  have hp : (2 * n / (n + 1)) * ((n + 1) / (2 * n)) = 1 := by
    field_simp [hn.ne', (show n + 1 ≠ 0 by linarith)]
  have hlow : (1 - Θ₁ * x₀ / Θ₂) ^ ((n + 1) / (2 * n)) ≤ x / x₀ := by
    calc
      (1 - Θ₁ * x₀ / Θ₂) ^ ((n + 1) / (2 * n))
          ≤ ((x / x₀) ^ (2 * n / (n + 1))) ^ ((n + 1) / (2 * n)) :=
            Real.rpow_le_rpow (sub_nonneg.mpr hsmall) hlow_pow (by positivity)
      _ = x / x₀ := by rw [← Real.rpow_mul (div_pos hx hx₀).le, hp, Real.rpow_one]
  exact ⟨hlow, (div_le_one hx₀).mpr hx_le⟩

/-- Exact ratio relating `reheatingTempBefore` (Eq. `(27)`) to `appendixAReheatingTemp`
(Eq. `(121)`) in terms of both the leading root and `⟨ρ_dec⟩ / ρ_{B,dec}` (`main.tex:1306`). -/
theorem reheatingTempBefore_div_appendixA_eq {gReh Θ₁ Γ H_END Mpl n : ℝ}
    (hg : 0 < gReh) (hΘ : 0 < Θ₁) (hΓ : 0 < Γ) (hH : 0 < H_END) (hM : 0 < Mpl) (hn : 2 < n) :
    reheatingTempBefore gReh Θ₁ ((Γ / H_END) ^ 2) H_END Mpl n /
        appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n =
      (((Γ / H_END) ^ 2) ^ ((n + 1) / (2 * n)) /
          scaleRatioBeforeRoot n Θ₁ ((Γ / H_END) ^ 2)) ^ (n / (4 * (n - 2))) ∧
    reheatingTempBefore gReh Θ₁ ((Γ / H_END) ^ 2) H_END Mpl n /
        appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n =
      (1 + Θ₁ * scaleRatioBeforeRoot n Θ₁ ((Γ / H_END) ^ 2) /
          scaleRatioBeforeRoot n Θ₁ ((Γ / H_END) ^ 2) ^ (2 * n / (n + 1))) ^
        ((n + 1) / (8 * (n - 2))) := by
  set Θ₂ := (Γ / H_END) ^ 2
  set x := scaleRatioBeforeRoot n Θ₁ Θ₂
  set x₀ := Θ₂ ^ ((n + 1) / (2 * n))
  have hΘ₂ : 0 < Θ₂ := sq_pos_of_pos (div_pos hΓ hH)
  have hx : 0 < x := scaleRatioBeforeRoot_pos (by linarith) hΘ.le hΘ₂
  have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos hΘ₂ _
  have hn2 : n - 2 ≠ 0 := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  have hpre : 0 < reheatingTempPrefactor gReh := reheatingTempPrefactor_pos hg
  have hHM : 0 < Real.sqrt (H_END * Mpl) := Real.sqrt_pos.mpr (mul_pos hH hM)
  have hA : 0 < appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n := by
    rw [appendixAReheatingTemp_apply]
    exact mul_pos (mul_pos (mul_pos hpre (Real.rpow_pos_of_pos (div_pos hH hΓ) _))
      (Real.rpow_pos_of_pos hΘ _)) hHM
  have hA_eq := reheatingTempBefore_leadingRoot_eq_appendixA (gReh := gReh) (Mpl := Mpl)
    hΘ hΓ hH (by linarith) hn2
  have hdiv_pow : (Θ₁ ^ 3 / x) ^ (n / (4 * (n - 2))) /
      (Θ₁ ^ 3 / x₀) ^ (n / (4 * (n - 2))) = (x₀ / x) ^ (n / (4 * (n - 2))) := by
    have h1 : 0 < (Θ₁ ^ 3 / x₀) ^ (n / (4 * (n - 2))) :=
      Real.rpow_pos_of_pos (div_pos (pow_pos hΘ 3) hx₀) _
    rw [← Real.div_rpow (div_pos (pow_pos hΘ 3) hx).le (div_pos (pow_pos hΘ 3) hx₀).le]
    congr 1; field_simp [hx.ne', hx₀.ne', hΘ.ne']
  have hratio1 : reheatingTempBefore gReh Θ₁ Θ₂ H_END Mpl n /
      appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n = (x₀ / x) ^ (n / (4 * (n - 2))) := by
    rw [← hA_eq, reheatingTempBefore_apply]
    have hpre_ne : reheatingTempPrefactor gReh ≠ 0 := hpre.ne'
    have hHM_ne : Real.sqrt (H_END * Mpl) ≠ 0 := hHM.ne'
    calc
      (reheatingTempPrefactor gReh * (Θ₁ ^ 3 / x) ^ (n / (4 * (n - 2))) *
          Real.sqrt (H_END * Mpl)) /
        (reheatingTempPrefactor gReh * (Θ₁ ^ 3 / x₀) ^ (n / (4 * (n - 2))) *
          Real.sqrt (H_END * Mpl))
          = (Θ₁ ^ 3 / x) ^ (n / (4 * (n - 2))) / (Θ₁ ^ 3 / x₀) ^ (n / (4 * (n - 2))) := by
              field_simp [hpre_ne, hHM_ne]
      _ = (x₀ / x) ^ (n / (4 * (n - 2))) := hdiv_pow
  refine ⟨hratio1, ?_⟩
  have hspec := scaleRatioBeforeRoot_spec (by linarith : 0 < n) hΘ.le hΘ₂
  rw [friedmannBeforePoly_apply] at hspec
  have hxp : x ^ (2 * n / (n + 1)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hx₀_pow : (x₀ / x) ^ (2 * n / (n + 1)) = 1 + Θ₁ * x / x ^ (2 * n / (n + 1)) := by
    have hx₀_p : x₀ ^ (2 * n / (n + 1)) = Θ₂ := by
      dsimp [x₀]
      rw [← Real.rpow_mul hΘ₂.le, show ((n + 1) / (2 * n)) * (2 * n / (n + 1)) = 1 by
        field_simp [hn1], Real.rpow_one]
    rw [Real.div_rpow hx₀.le hx.le, hx₀_p]
    have hΘ₂_eq : Θ₂ = x ^ (2 * n / (n + 1)) + Θ₁ * x := by linarith
    rw [hΘ₂_eq]; field_simp [hxp]
  have hp : (2 * n / (n + 1)) * ((n + 1) / (2 * n)) = 1 := by field_simp [hn1]
  have hx₀_div : x₀ / x = (1 + Θ₁ * x / x ^ (2 * n / (n + 1))) ^ ((n + 1) / (2 * n)) := by
    rw [← hx₀_pow, ← Real.rpow_mul (div_pos hx₀ hx).le, hp, Real.rpow_one]
  have hexp : ((n + 1) / (2 * n)) * (n / (4 * (n - 2))) = (n + 1) / (8 * (n - 2)) := by
    field_simp [hn2]; ring
  rw [hratio1, hx₀_div, ← Real.rpow_mul (by positivity), hexp]

/-- Asymptotic convergence `scaleRatioBeforeRoot n Θ₁ Θ₂ / Θ₂ ^ ((n + 1) / (2 * n)) → 1` as
`Θ₁ * Θ₂ ^ ((n + 1) / (2 * n)) / Θ₂ → 0`. -/
theorem tendsto_scaleRatioBeforeRoot_div_leadingRoot {ι : Type*} {F : Filter ι}
    {Θ₁ Θ₂ : ι → ℝ} {n : ℝ} (hn : 0 < n) (hpos : ∀ᶠ i in F, 0 ≤ Θ₁ i ∧ 0 < Θ₂ i)
    (htend : Filter.Tendsto (fun i ↦ Θ₁ i * (Θ₂ i) ^ ((n + 1) / (2 * n)) / Θ₂ i) F (nhds 0)) :
    Filter.Tendsto
      (fun i ↦ scaleRatioBeforeRoot n (Θ₁ i) (Θ₂ i) / (Θ₂ i) ^ ((n + 1) / (2 * n)))
      F (nhds 1) := by
  have hlow_lim : Filter.Tendsto
      (fun i ↦ (1 - Θ₁ i * (Θ₂ i) ^ ((n + 1) / (2 * n)) / Θ₂ i) ^ ((n + 1) / (2 * n)))
      F (nhds 1) := by
    have hcont : Continuous (fun u : ℝ ↦ u ^ ((n + 1) / (2 * n))) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))
    have hsub : Filter.Tendsto
        (fun i ↦ 1 - Θ₁ i * (Θ₂ i) ^ ((n + 1) / (2 * n)) / Θ₂ i) F (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
    simpa [Function.comp_def, Real.one_rpow] using
      (hcont.continuousAt (x := 1)).tendsto.comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos, htend.eventually (Iio_mem_nhds one_pos)] with i ⟨h₁i, h₂i⟩ hδ
    exact (scaleRatioBeforeRoot_div_leadingRoot_bounds hn h₁i h₂i hδ.le).1
  · filter_upwards [hpos] with i ⟨h₁i, h₂i⟩
    exact ((div_le_one (Real.rpow_pos_of_pos h₂i _)).mpr
      (scaleRatioBeforeRoot_le_leadingRoot hn h₁i h₂i))

/-- Asymptotic equivalence of Eq. `(27)` (`reheatingTempBefore`) and Eq. `(121)`
(`appendixAReheatingTemp`) in the background-dominated decay regime (`ρ_{B,dec} ≫ ⟨ρ_dec⟩`),
along any filter with `Θ₁ * Θ₂ ^ ((n + 1) / (2 * n)) / Θ₂ → 0` (`main.tex:1306`). -/
theorem tendsto_reheatingTempBefore_div_appendixA {ι : Type*} {F : Filter ι}
    {Θ₁ Γ H_END Mpl : ι → ℝ} {gReh n : ℝ} (hg : 0 < gReh) (hn : 2 < n)
    (hpos : ∀ᶠ i in F, 0 < Θ₁ i ∧ 0 < Γ i ∧ 0 < H_END i ∧ 0 < Mpl i)
    (htend : Filter.Tendsto
      (fun i ↦ Θ₁ i * ((Γ i / H_END i) ^ 2) ^ ((n + 1) / (2 * n)) / (Γ i / H_END i) ^ 2)
      F (nhds 0)) :
    Filter.Tendsto
      (fun i ↦ reheatingTempBefore gReh (Θ₁ i) ((Γ i / H_END i) ^ 2) (H_END i) (Mpl i) n /
        appendixAReheatingTemp gReh (Θ₁ i) (Γ i) (H_END i) (Mpl i) n)
      F (nhds 1) := by
  have hbase := tendsto_scaleRatioBeforeRoot_div_leadingRoot (by linarith : 0 < n)
    (hpos.mono fun i ⟨h1, h2, h3, _⟩ ↦ ⟨h1.le, sq_pos_of_pos (div_pos h2 h3)⟩) htend
  have hinv : Filter.Tendsto
      (fun i ↦ (((Γ i / H_END i) ^ 2) ^ ((n + 1) / (2 * n)) /
        scaleRatioBeforeRoot n (Θ₁ i) ((Γ i / H_END i) ^ 2)))
      F (nhds 1) := by
    simpa [inv_one] using (hbase.inv₀ one_ne_zero).congr fun i ↦ inv_div _ _
  have hrpow : Filter.Tendsto
      (fun i ↦ (((Γ i / H_END i) ^ 2) ^ ((n + 1) / (2 * n)) /
        scaleRatioBeforeRoot n (Θ₁ i) ((Γ i / H_END i) ^ 2)) ^ (n / (4 * (n - 2))))
      F (nhds 1) := by
    have hcont : Continuous (fun u : ℝ ↦ u ^ (n / (4 * (n - 2)))) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr (div_nonneg (by linarith) (by linarith)))
    simpa [Function.comp_def, Real.one_rpow] using
      (hcont.continuousAt (x := 1)).tendsto.comp hinv
  refine hrpow.congr' ?_
  filter_upwards [hpos] with i ⟨h1, h2, h3, h4⟩
  exact (reheatingTempBefore_div_appendixA_eq hg h1 h2 h3 h4 hn).1.symm

/-- Fixed-`(Γ, H_END, M_pl)` specialization of `tendsto_reheatingTempBefore_div_appendixA` as
`Θ₁ → 0⁺`. -/
theorem tendsto_reheatingTempBefore_div_appendixA_nhdsGT_zero {gReh Γ H_END Mpl n : ℝ}
    (hg : 0 < gReh) (hΓ : 0 < Γ) (hH : 0 < H_END) (hM : 0 < Mpl) (hn : 2 < n) :
    Filter.Tendsto
      (fun Θ₁ : ℝ ↦ reheatingTempBefore gReh Θ₁ ((Γ / H_END) ^ 2) H_END Mpl n /
        appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  refine tendsto_reheatingTempBefore_div_appendixA hg hn ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Θ₁ hΘ₁
    exact ⟨hΘ₁, hΓ, hH, hM⟩
  · simpa [zero_mul, zero_div] using
      (((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto.mul
        (tendsto_const_nhds (x := ((Γ / H_END) ^ 2) ^ ((n + 1) / (2 * n))))).div_const
          ((Γ / H_END) ^ 2))

/-- Scale-factor ratio `(a_END / a_dec) ^ 4 = (Γ / H_END) ^ (4 * (n + 1) / (3 * n))` from
`3 M_pl² Γ² = 3 H_END² M_pl² (a_END / a_dec)^{6n/(n+1)}` (`main.tex:1315-1318`). -/
theorem scaleRatio_dec_rpow_four_eq {Mpl H_END Γ a_END a_dec n : ℝ} (hM : 0 < Mpl)
    (hH : 0 < H_END) (hΓ : 0 < Γ) (hn : 0 < n) (haEND : 0 < a_END) (hadec : 0 < a_dec)
    (hBdec : 3 * Mpl ^ 2 * Γ ^ 2 =
      3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_dec) ^ (6 * n / (n + 1))) :
    (a_END / a_dec) ^ (4 : ℝ) = (Γ / H_END) ^ (4 * (n + 1) / (3 * n)) := by
  have ha_pos : 0 < a_END / a_dec := div_pos haEND hadec
  have hΓH : 0 < Γ / H_END := div_pos hΓ hH
  have hn1 : n + 1 ≠ 0 := by linarith
  have hpow_eq : (a_END / a_dec) ^ (6 * n / (n + 1)) = (Γ / H_END) ^ 2 := by
    have h3 : 3 * H_END ^ 2 * Mpl ^ 2 ≠ 0 := by positivity
    calc
      (a_END / a_dec) ^ (6 * n / (n + 1))
          = (3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_dec) ^ (6 * n / (n + 1))) /
              (3 * H_END ^ 2 * Mpl ^ 2) := by field_simp [h3]
      _ = (3 * Mpl ^ 2 * Γ ^ 2) / (3 * H_END ^ 2 * Mpl ^ 2) := by rw [← hBdec]
      _ = (Γ / H_END) ^ 2 := by field_simp [h3]
  have hexpL : (6 * n / (n + 1)) * (2 * (n + 1) / (3 * n)) = 4 := by
    field_simp [hn.ne', hn1]; ring
  have hexpR : 2 * (2 * (n + 1) / (3 * n)) = 4 * (n + 1) / (3 * n) := by ring
  calc
    (a_END / a_dec) ^ (4 : ℝ)
        = ((a_END / a_dec) ^ (6 * n / (n + 1))) ^ (2 * (n + 1) / (3 * n)) := by
          rw [← Real.rpow_mul ha_pos.le, hexpL]
    _ = ((Γ / H_END) ^ 2) ^ (2 * (n + 1) / (3 * n)) := by rw [hpow_eq]
    _ = (Γ / H_END) ^ (4 * (n + 1) / (3 * n)) := by
          rw [← Real.rpow_natCast (Γ / H_END) 2, ← Real.rpow_mul hΓH.le, Nat.cast_ofNat, hexpR]

/-- Radiation density at the end of decay `ρ_{r,dec} = 3 H_END² M_pl² Θ₁ (Γ / H_END)^{(n+1)/n}`
(`main.tex:1318-1321`). -/
theorem appendixA_radEnergyDensity_at_decay {Mpl H_END Γ Θ₁ a_END a_dec ρ_r_dec n : ℝ}
    (hM : 0 < Mpl) (hH : 0 < H_END) (hΓ : 0 < Γ) (hn : 0 < n) (haEND : 0 < a_END)
    (hadec : 0 < a_dec)
    (hBdec : 3 * Mpl ^ 2 * Γ ^ 2 =
      3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_dec) ^ (6 * n / (n + 1)))
    (hρr : ρ_r_dec =
      3 * H_END ^ 2 * Mpl ^ 2 * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) *
        (a_END / a_dec) ^ (4 : ℝ)) :
    ρ_r_dec = 3 * H_END ^ 2 * Mpl ^ 2 * Θ₁ * (Γ / H_END) ^ ((n + 1) / n) := by
  have hΓH : 0 < Γ / H_END := div_pos hΓ hH
  have hinv : (H_END / Γ) ^ ((n + 1) / (3 * n)) = (Γ / H_END) ^ (-((n + 1) / (3 * n))) := by
    rw [Real.rpow_neg hΓH.le, ← Real.inv_rpow hΓH.le, inv_div]
  have hexp : -((n + 1) / (3 * n)) + 4 * (n + 1) / (3 * n) = (n + 1) / n := by
    field_simp [hn.ne']; ring
  rw [hρr, scaleRatio_dec_rpow_four_eq hM hH hΓ hn haEND hadec hBdec, hinv,
    mul_assoc _ ((Γ / H_END) ^ _), ← Real.rpow_add hΓH, hexp, mul_assoc]

/-- Decay-rate lower bound (`main.tex:1321-1324`): background domination at decay
`⟨ρ_{r,dec}⟩ < 3 M_pl² Γ²` holds iff `Θ₁ ^ (n / (n - 1)) < Γ / H_END` (equivalently
`Θ₁ ^ (n / (n - 1)) * H_END < Γ`). -/
theorem appendixA_decayRate_lower_bound_iff {Mpl H_END Γ Θ₁ a_END a_dec ρ_r_dec n : ℝ}
    (hM : 0 < Mpl) (hH : 0 < H_END) (hΓ : 0 < Γ) (hΘ : 0 < Θ₁) (hn : 1 < n)
    (haEND : 0 < a_END) (hadec : 0 < a_dec)
    (hBdec : 3 * Mpl ^ 2 * Γ ^ 2 =
      3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_dec) ^ (6 * n / (n + 1)))
    (hρr : ρ_r_dec =
      3 * H_END ^ 2 * Mpl ^ 2 * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) *
        (a_END / a_dec) ^ (4 : ℝ)) :
    ρ_r_dec < 3 * Mpl ^ 2 * Γ ^ 2 ↔ Θ₁ ^ (n / (n - 1)) < Γ / H_END := by
  have hn0 : 0 < n := by linarith
  have hnm1 : 0 < n - 1 := sub_pos.mpr hn
  have hΓH : 0 < Γ / H_END := div_pos hΓ hH
  rw [appendixA_radEnergyDensity_at_decay hM hH hΓ hn0 haEND hadec hBdec hρr,
    show 3 * Mpl ^ 2 * Γ ^ 2 = (3 * H_END ^ 2 * Mpl ^ 2) * (Γ / H_END) ^ (2 : ℝ) by
      rw [Real.rpow_two]; field_simp [hH.ne'],
    mul_assoc (3 * H_END ^ 2 * Mpl ^ 2)]
  have hpref : 0 < 3 * H_END ^ 2 * Mpl ^ 2 := by positivity
  rw [mul_lt_mul_iff_right₀ hpref]
  have hp_pos : 0 < (Γ / H_END) ^ ((n + 1) / n) := Real.rpow_pos_of_pos hΓH _
  have hsub : 2 - (n + 1) / n = (n - 1) / n := by field_simp [hn0.ne']; ring
  have hprod : ((n - 1) / n) * (n / (n - 1)) = 1 := by field_simp [hn0.ne', hnm1.ne']
  calc
    Θ₁ * (Γ / H_END) ^ ((n + 1) / n) < (Γ / H_END) ^ (2 : ℝ)
        ↔ Θ₁ < (Γ / H_END) ^ (2 : ℝ) / (Γ / H_END) ^ ((n + 1) / n) :=
          (lt_div_iff₀ hp_pos).symm
    _ ↔ Θ₁ < (Γ / H_END) ^ ((n - 1) / n) := by rw [← Real.rpow_sub hΓH, hsub]
    _ ↔ Θ₁ ^ (n / (n - 1)) < ((Γ / H_END) ^ ((n - 1) / n)) ^ (n / (n - 1)) :=
          (Real.rpow_lt_rpow_iff hΘ.le (Real.rpow_nonneg hΓH.le _)
            (div_pos hn0 hnm1)).symm
    _ ↔ Θ₁ ^ (n / (n - 1)) < Γ / H_END := by rw [← Real.rpow_mul hΓH.le, hprod, Real.rpow_one]

/-- Two-sided decay-rate admissibility window Eq. `(123)` (`main.tex:1322-1324`):
`(ρ_{r,dec} < 3 M_pl² Γ² ∧ Γ < H_st) ↔ Θ₁ ^ (n / (n - 1)) < Γ / H_END ∧ Γ / H_END < H_st / H_END`.
-/
theorem appendixA_decayRate_window_iff {Mpl H_END H_st Γ Θ₁ a_END a_dec ρ_r_dec n : ℝ}
    (hM : 0 < Mpl) (hH : 0 < H_END) (hΓ : 0 < Γ) (hΘ : 0 < Θ₁) (hn : 1 < n)
    (haEND : 0 < a_END) (hadec : 0 < a_dec)
    (hBdec : 3 * Mpl ^ 2 * Γ ^ 2 =
      3 * H_END ^ 2 * Mpl ^ 2 * (a_END / a_dec) ^ (6 * n / (n + 1)))
    (hρr : ρ_r_dec =
      3 * H_END ^ 2 * Mpl ^ 2 * Θ₁ * (H_END / Γ) ^ ((n + 1) / (3 * n)) *
        (a_END / a_dec) ^ (4 : ℝ)) :
    (ρ_r_dec < 3 * Mpl ^ 2 * Γ ^ 2 ∧ Γ < H_st) ↔
      (Θ₁ ^ (n / (n - 1)) < Γ / H_END ∧ Γ / H_END < H_st / H_END) := by
  exact and_congr
    (appendixA_decayRate_lower_bound_iff hM hH hΓ hΘ hn haEND hadec hBdec hρr)
    ((div_lt_div_iff_of_pos_right hH).symm)

/-- At the upper-temperature boundary `Γ / H_END = Θ₁ ^ (n / (n - 1))`, Eq. `(121)`
(`appendixAReheatingTemp`) simplifies exactly to `reheatingTempMax`
(Eq. `(124)`, `main.tex:1326-1333`). -/
theorem appendixAReheatingTemp_eq_reheatingTempMax {gReh Θ₁ Γ H_END Mpl n : ℝ}
    (hΘ : 0 < Θ₁) (hn : 2 < n) (hbd : Γ / H_END = Θ₁ ^ (n / (n - 1))) :
    appendixAReheatingTemp gReh Θ₁ Γ H_END Mpl n = reheatingTempMax gReh Θ₁ H_END Mpl n := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n - 2 ≠ 0 := by linarith
  have hinv : H_END / Γ = Θ₁ ^ (-(n / (n - 1))) := by
    rw [← inv_div Γ H_END, hbd, ← Real.rpow_neg hΘ.le]
  have hexp : (-(n / (n - 1))) * ((n + 1) / (4 * (n - 2))) + 3 * n / (4 * (n - 2)) =
      n / (2 * (n - 1)) := by
    field_simp [hn1, hn2]; ring
  rw [appendixAReheatingTemp_apply, reheatingTempMax_apply, hinv, ← Real.rpow_mul hΘ.le,
    mul_assoc (reheatingTempPrefactor gReh), ← Real.rpow_add hΘ, hexp]

end AppendixA

end Papers.arxiv_2411_01671
