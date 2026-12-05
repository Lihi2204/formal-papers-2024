module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Fred Espen Benth, Giulia
   Pucci, "Installation of renewable capacities to meet emission targets and demand under
   uncertainty", arXiv:2407.05774, https://arxiv.org/abs/2407.05774. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05774.Model
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Case I: Single Renewable Capacity Intervention

Formalizes Section 3 (`\eqref{1intervention}`, `\eqref{AE}`, `\eqref{cond}`, `\eqref{DV}`,
`\eqref{quantile}`, `\eqref{xi}`, `Theorem \ref{1int}`, and Section 3.1) of Agram, Benth, and
Pucci (`arXiv:2407.05774`):

* **Single-intervention emissions and quantile reduction**: `oneIntEmissions` (`\eqref{AE}`),
  its linear form under `D ≥ ξ_M V` (`\eqref{367}`), partial derivatives with respect to `t` and
  `ξ` (`\eqref{344}`–`\eqref{345}`), terminal infeasibility under `\eqref{cond}`, and equivalence
  of the chance constraint `ℙ(E(t, ξ, T) > L) = ε` with `(T - t) ξ = z_ε` where
  `z_ε = (μ.map ((T D - L / e_F) / V)).quantile (1 - ε)`.
* **Convexity and optimal single intervention (`Theorem \ref{1int}`)**: strict convexity of the
  reduced cost profile `reducedCost` on `(-∞, T)`, and exact characterization with strict
  uniqueness of the optimal intervention time `t̂` and capacity `ξ̂_ε` across the three discount
  rate regimes `1 / T ≤ ρ ≤ ξ_M / z_ε`, `ρ < 1 / T`, and `ρ > ξ_M / z_ε`.
* **Analysis and numerical benchmark (Section 3.1)**: positive waiting time characterization
  and verification of the uniform distribution benchmark regime (`T = 30`, `L = 2700`, `ε = 0.2`,
  `ξ_M = 1000`, `e_F = 0.7`, `κ = 1`, `ρ = 0.08`, `V ~ Uniform(0, 1]`, `D ~ Uniform(1000, 1500]`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2407_05774

/-- Single-intervention accumulated emissions `E(t, ξ, T)` (`\eqref{AE}`) for time-independent
demand `D` and capacity factor `V`:
`e_F ∫_t^T (D - ξ V)⁺ ds + e_F ∫_0^t D ds`. -/
def oneIntEmissions {Ω : Type*} (e_F T t ξ : ℝ) (D V : Ω → ℝ) (ω : Ω) : ℝ :=
  e_F * (∫ _ in t..T, max (D ω - ξ * V ω) 0) + e_F * (∫ _ in (0 : ℝ)..t, D ω)

/-- Unfolding lemma for `oneIntEmissions`. -/
theorem oneIntEmissions_def {Ω : Type*} (e_F T t ξ : ℝ) (D V : Ω → ℝ) (ω : Ω) :
    oneIntEmissions e_F T t ξ D V ω =
      e_F * (∫ _ in t..T, max (D ω - ξ * V ω) 0) + e_F * (∫ _ in (0 : ℝ)..t, D ω) := rfl

/-- When renewable generation cannot exceed demand (`ξ V ≤ D`), `oneIntEmissions` simplifies to
`e_F (T D - (T - t) ξ V)` (`\eqref{367}`). -/
theorem oneIntEmissions_eq_linear {Ω : Type*} (e_F T t ξ : ℝ) (D V : Ω → ℝ) (ω : Ω)
    (hDV : ξ * V ω ≤ D ω) :
    oneIntEmissions e_F T t ξ D V ω = e_F * (T * D ω - (T - t) * ξ * V ω) := by
  rw [oneIntEmissions_def, max_eq_left (sub_nonneg.mpr hDV)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- At `t = T` (intervening only at the terminal horizon), `oneIntEmissions` equals
`e_F * (T * D ω)`. -/
@[simp]
theorem oneIntEmissions_at_T {Ω : Type*} (e_F T ξ : ℝ) (D V : Ω → ℝ) (ω : Ω) :
    oneIntEmissions e_F T T ξ D V ω = e_F * (T * D ω) := by
  rw [oneIntEmissions_def]
  simp only [intervalIntegral.integral_same, mul_zero, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]

/-- Bridge between Section 2's general `accumulatedEmissions` (for `d = 1`, `N = 1`, `C₀ = 0`,
`e_I = 0`) and `oneIntEmissions` under the no-import condition `0 ≤ D ω ≤ C_F`. -/
theorem oneIntEmissions_eq_accumulatedEmissions {Ω : Type*} {e_F C_F T t ξ : ℝ}
    (hC : 0 ≤ C_F) (ht0 : 0 < t) (htT : t < T) (hξ : 0 ≤ ξ)
    {D V : Ω → ℝ} (ω : Ω) (hD0 : 0 ≤ D ω) (hV : 0 ≤ V ω) (hDC : D ω ≤ C_F) :
    accumulatedEmissions e_F 0 C_F (fun _ ↦ D)
        (fun s ω' ↦ renewablePower (installedCapacity (d := 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ t)
          (fun _ _ ↦ ξ)) (fun _ _ ↦ V ω') s) T ω =
      oneIntEmissions e_F T t ξ D V ω := by
  rw [accumulatedEmissions_def, oneIntEmissions_def]
  have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
      emissionRate e_F 0 C_F (D ω) =
        emissionRate e_F 0 C_F (D ω - renewablePower
          (installedCapacity (d := 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ t) (fun _ _ ↦ ξ))
          (fun _ _ ↦ V ω) s) := by
    rw [Set.uIoc_of_le ht0.le]
    have hlt_ae : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
    filter_upwards [hlt_ae] with s hne hs
    have hnot : ¬ (t ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hne)
    simp [renewablePower_def, installedCapacity_apply, hnot]
  have hint1 : IntervalIntegrable
      (fun s ↦ emissionRate e_F 0 C_F (D ω - renewablePower
        (installedCapacity (d := 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ t) (fun _ _ ↦ ξ))
        (fun _ _ ↦ V ω) s)) volume 0 t :=
    (intervalIntegrable_const (c := emissionRate e_F 0 C_F (D ω))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hae1)
  have hint2 : IntervalIntegrable
      (fun s ↦ emissionRate e_F 0 C_F (D ω - renewablePower
        (installedCapacity (d := 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ t) (fun _ _ ↦ ξ))
        (fun _ _ ↦ V ω) s)) volume t T := by
    refine (intervalIntegrable_const (c := emissionRate e_F 0 C_F (D ω - ξ * V ω))).congr ?_
    intro s hs
    rw [Set.uIoc_of_le htT.le] at hs
    simp [renewablePower_def, installedCapacity_apply, hs.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_comm]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le htT.le] at hs
    have hPR : renewablePower (installedCapacity (d := 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ t)
        (fun _ _ ↦ ξ)) (fun _ _ ↦ V ω) s = ξ * V ω := by
      simp [renewablePower_def, installedCapacity_apply, hs.1]
    rw [hPR, emissionRate_import_zero e_F hC, regulatedPower_eq_max_min hC]
    have hmin : min (D ω - ξ * V ω) C_F = D ω - ξ * V ω :=
      min_eq_left ((sub_le_self (D ω) (mul_nonneg hξ hV)).trans hDC)
    rw [hmin, max_comm]
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_congr_ae hae1]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [emissionRate_import_zero e_F hC, regulatedPower_eq_max_min hC]
    rw [min_eq_left hDC, max_eq_right hD0]

/-- Partial derivative with respect to intervention time `t` (`\eqref{344}` in the linear
no-surplus regime `D ≥ ξ V`): `∂_t [e_F (T D - (T - t) ξ V)] = e_F ξ V`. -/
theorem hasDerivAt_linearEmissions_time (e_F T ξ d v t : ℝ) :
    HasDerivAt (fun s ↦ e_F * (T * d - (T - s) * ξ * v)) (e_F * ξ * v) t := by
  have h1 : HasDerivAt (fun s ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have h2 : HasDerivAt (fun s ↦ e_F * (T * d - (T - s) * ξ * v))
      (e_F * (0 - (-1 * ξ * v))) t :=
    ((hasDerivAt_const t (T * d)).sub ((h1.mul_const ξ).mul_const v)).const_mul e_F
  convert h2 using 1
  ring

/-- Partial derivative with respect to capacity expansion `ξ` (`\eqref{345}` in the linear
no-surplus regime `D ≥ ξ V`): `∂_ξ [e_F (T D - (T - t) ξ V)] = -e_F (T - t) V`. -/
theorem hasDerivAt_linearEmissions_cap (e_F T t d v ξ : ℝ) :
    HasDerivAt (fun x ↦ e_F * (T * d - (T - t) * x * v)) (-e_F * (T - t) * v) ξ := by
  have h1 : HasDerivAt (fun x ↦ (T - t) * x * v) ((T - t) * 1 * v) ξ :=
    ((hasDerivAt_id ξ).const_mul (T - t)).mul_const v
  have h2 : HasDerivAt (fun x ↦ e_F * (T * d - (T - t) * x * v))
      (e_F * (0 - (T - t) * 1 * v)) ξ :=
    ((hasDerivAt_const ξ (T * d)).sub h1).const_mul e_F
  convert h2 using 1
  ring

/-- The standardized demand-over-capacity-factor random variable `(T D - L / e_F) / V` whose
`(1 - ε)`-quantile defines `z_ε` (`\eqref{quantile}`). -/
def emissionRatioRV {Ω : Type*} (T L e_F : ℝ) (D V : Ω → ℝ) (ω : Ω) : ℝ :=
  (T * D ω - L / e_F) / V ω

/-- Unfolding lemma for `emissionRatioRV`. -/
theorem emissionRatioRV_def {Ω : Type*} (T L e_F : ℝ) (D V : Ω → ℝ) (ω : Ω) :
    emissionRatioRV T L e_F D V ω = (T * D ω - L / e_F) / V ω := rfl

/-- Under condition `\eqref{cond}` (`ℙ(e_F T D > L) > ε`), intervening at the terminal horizon
`t = T` cannot satisfy the emission chance constraint `ℙ(E(T, ξ, T) > L) = ε`. -/
theorem oneInt_terminal_infeasible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {e_F T L ε ξ : ℝ} {D V : Ω → ℝ}
    (hcond : ε < μ.real {ω | L < e_F * (T * D ω)}) :
    μ.real {ω | L < oneIntEmissions e_F T T ξ D V ω} ≠ ε := by
  simp only [oneIntEmissions_at_T]
  exact ne_of_gt hcond

/-- **Quantile equivalence (`\eqref{quantile}`–`\eqref{xi}`)**: under `0 < e_F`, `t < T`,
`0 < V` a.e., and `ξ V ≤ D` a.e., when the pushforward law
`ν := μ.map (emissionRatioRV T L e_F D V)` is a probability measure with continuous cumulative
distribution function strictly increasing on `cdf ν ⁻¹' Ioo 0 1` and `ε ∈ Ioo 0 1`, the chance
constraint `ℙ(E(t, ξ, T) > L) = ε` holds if and only if `(T - t) * ξ = ν.quantile (1 - ε)`. -/
theorem oneInt_chance_iff_quantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {e_F T L ε t ξ : ℝ} {D V : Ω → ℝ}
    (heF : 0 < e_F) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hV_pos : ∀ᵐ ω ∂μ, 0 < V ω) (hDV : ∀ᵐ ω ∂μ, ξ * V ω ≤ D ω)
    (hW_meas : AEMeasurable (emissionRatioRV T L e_F D V) μ)
    (hcdf_cont : Continuous (cdf (μ.map (emissionRatioRV T L e_F D V))))
    (hcdf_mono : StrictMonoOn (cdf (μ.map (emissionRatioRV T L e_F D V)))
      (cdf (μ.map (emissionRatioRV T L e_F D V)) ⁻¹' Ioo 0 1)) :
    μ.real {ω | L < oneIntEmissions e_F T t ξ D V ω} = ε ↔
      (T - t) * ξ = (μ.map (emissionRatioRV T L e_F D V)).quantile (1 - ε) := by
  let W := emissionRatioRV T L e_F D V
  let ν := μ.map W
  have h1ε0 : 0 < 1 - ε := sub_pos.mpr hε1
  have h1ε1 : 1 - ε < 1 := sub_lt_self 1 hε0
  have hae_iff : ∀ᵐ ω ∂μ, (L < oneIntEmissions e_F T t ξ D V ω) ↔ ((T - t) * ξ < W ω) := by
    filter_upwards [hV_pos, hDV] with ω hVω hDVω
    rw [oneIntEmissions_eq_linear e_F T t ξ D V ω hDVω]
    dsimp only [W]
    rw [emissionRatioRV_def]
    constructor
    · intro h
      have h1 : L / e_F < T * D ω - (T - t) * ξ * V ω := (div_lt_iff₀' heF).mpr h
      have h2 : (T - t) * ξ * V ω < T * D ω - L / e_F := by linarith
      exact (lt_div_iff₀ hVω).mpr h2
    · intro h
      have h2 : (T - t) * ξ * V ω < T * D ω - L / e_F := (lt_div_iff₀ hVω).mp h
      have h1 : L / e_F < T * D ω - (T - t) * ξ * V ω := by linarith
      exact (div_lt_iff₀' heF).mp h1
  have hprob_eq : μ.real {ω | L < oneIntEmissions e_F T t ξ D V ω} =
      1 - cdf ν ((T - t) * ξ) := by
    have hset : {ω | L < oneIntEmissions e_F T t ξ D V ω} =ᵐ[μ] {ω | (T - t) * ξ < W ω} := by
      filter_upwards [hae_iff] with ω hω
      simpa only [mem_ofPred_eq] using hω
    rw [measureReal_congr hset]
    have hcompl : {ω | (T - t) * ξ < W ω} = (W ⁻¹' Iic ((T - t) * ξ))ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_Iic, not_le]
    have hmeas_pre : NullMeasurableSet (W ⁻¹' Iic ((T - t) * ξ)) μ :=
      hW_meas.nullMeasurable measurableSet_Iic
    have hcdf : cdf ν ((T - t) * ξ) = μ.real (W ⁻¹' Iic ((T - t) * ξ)) := by
      dsimp only [ν, W]
      rw [cdf_eq_real, Measure.real_def,
        Measure.map_apply_of_aemeasurable hW_meas measurableSet_Iic]
      rfl
    have hcompl_real : μ.real (W ⁻¹' Iic ((T - t) * ξ))ᶜ =
        1 - μ.real (W ⁻¹' Iic ((T - t) * ξ)) := by
      rw [Measure.real_def, measure_compl₀ hmeas_pre (measure_ne_top μ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    rw [hcompl, hcompl_real, hcdf]
  rw [hprob_eq]
  constructor
  · intro h
    have hcdf_val : cdf ν ((T - t) * ξ) = 1 - ε := by linarith
    exact (Measure.quantile_eq_of_cdf_eq ν hcdf_mono hcdf_val ⟨h1ε0, h1ε1⟩).symm
  · intro h
    rw [h, Measure.cdf_quantile ν hcdf_cont h1ε0 h1ε1]
    ring

/-- Discounted installation cost `κ ξ exp(-ρ t)` for a single intervention
(`\eqref{1intervention}`). -/
def oneIntCost (κ ρ t ξ : ℝ) : ℝ :=
  κ * ξ * Real.exp (-ρ * t)

/-- Unfolding lemma for `oneIntCost`. -/
theorem oneIntCost_def (κ ρ t ξ : ℝ) :
    oneIntCost κ ρ t ξ = κ * ξ * Real.exp (-ρ * t) := rfl

/-- Reduced single-intervention cost profile `Φ(t) = κ (z_ε / (T - t)) exp(-ρ t)` obtained by
eliminating `ξ = z_ε / (T - t)`. -/
def reducedCost (κ ρ T z_ε t : ℝ) : ℝ :=
  κ * (z_ε / (T - t)) * Real.exp (-ρ * t)

/-- Unfolding lemma for `reducedCost`. -/
theorem reducedCost_def (κ ρ T z_ε t : ℝ) :
    reducedCost κ ρ T z_ε t = κ * (z_ε / (T - t)) * Real.exp (-ρ * t) := rfl

/-- When `t < T` and `(T - t) * ξ = z_ε`, `oneIntCost κ ρ t ξ` equals `reducedCost κ ρ T z_ε t`. -/
theorem oneIntCost_eq_reducedCost (κ ρ T z_ε t ξ : ℝ) (htT : t < T)
    (hbind : (T - t) * ξ = z_ε) :
    oneIntCost κ ρ t ξ = reducedCost κ ρ T z_ε t := by
  have hne : T - t ≠ 0 := sub_ne_zero.mpr htT.ne'
  rw [oneIntCost_def, reducedCost_def]
  have hξ : ξ = z_ε / (T - t) := (eq_div_iff hne).mpr (by linarith)
  rw [hξ]

/-- First derivative of the reduced cost profile `Φ(t)` for `t ≠ T`:
`Φ'(t) = κ z_ε exp(-ρ t) / (T - t)^2 * (1 - ρ (T - t))`. -/
theorem hasDerivAt_reducedCost (κ ρ T z_ε t : ℝ) (ht : t ≠ T) :
    HasDerivAt (reducedCost κ ρ T z_ε)
      (κ * z_ε * Real.exp (-ρ * t) / (T - t) ^ 2 * (1 - ρ * (T - t))) t := by
  have hne : T - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hsub : HasDerivAt (fun s ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have hinv : HasDerivAt (fun s ↦ (T - s)⁻¹) (-(-1) / (T - t) ^ 2) t :=
    hsub.inv hne
  have hexp : HasDerivAt (fun s ↦ Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  have hprod : HasDerivAt (fun s ↦ κ * z_ε * (T - s)⁻¹ * Real.exp (-ρ * s))
      ((κ * z_ε * (-(-1) / (T - t) ^ 2)) * Real.exp (-ρ * t) +
        (κ * z_ε * (T - t)⁻¹) * (Real.exp (-ρ * t) * (-ρ))) t :=
    (hinv.const_mul (κ * z_ε)).mul hexp
  have heq : (fun s ↦ κ * z_ε * (T - s)⁻¹ * Real.exp (-ρ * s)) = reducedCost κ ρ T z_ε := by
    ext s
    rw [reducedCost_def, div_eq_mul_inv]
    ring
  rw [heq] at hprod
  convert hprod using 1
  field_simp [hne]
  ring

/-- Second derivative of the reduced cost profile `Φ(t)` for `t ≠ T`:
`Φ''(t) = κ z_ε exp(-ρ t) / (T - t)^3 * ((ρ (T - t) - 1)^2 + 1)`. -/
theorem hasDerivAt_deriv_reducedCost (κ ρ T z_ε t : ℝ) (ht : t ≠ T) :
    HasDerivAt (fun s ↦ κ * z_ε * Real.exp (-ρ * s) / (T - s) ^ 2 * (1 - ρ * (T - s)))
      (κ * z_ε * Real.exp (-ρ * t) / (T - t) ^ 3 * ((ρ * (T - t) - 1) ^ 2 + 1)) t := by
  have hne : T - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hsub : HasDerivAt (fun s ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have hpow : HasDerivAt (fun s ↦ (T - s) ^ 2) (2 * (T - t) ^ (2 - 1) * (-1)) t :=
    hsub.pow 2
  have hexp : HasDerivAt (fun s ↦ Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  have hlin : HasDerivAt (fun s ↦ 1 - ρ * (T - s)) (0 - ρ * (-1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hsub.const_mul ρ)
  have hnum : HasDerivAt (fun s ↦ κ * z_ε * Real.exp (-ρ * s) * (1 - ρ * (T - s)))
      ((κ * z_ε * (Real.exp (-ρ * t) * (-ρ))) * (1 - ρ * (T - t)) +
        (κ * z_ε * Real.exp (-ρ * t)) * (0 - ρ * (-1))) t :=
    (hexp.const_mul (κ * z_ε)).mul hlin
  have hquot : HasDerivAt
      (fun s ↦ (κ * z_ε * Real.exp (-ρ * s) * (1 - ρ * (T - s))) / (T - s) ^ 2)
      ((((κ * z_ε * (Real.exp (-ρ * t) * (-ρ))) * (1 - ρ * (T - t)) +
        (κ * z_ε * Real.exp (-ρ * t)) * (0 - ρ * (-1))) * (T - t) ^ 2 -
        κ * z_ε * Real.exp (-ρ * t) * (1 - ρ * (T - t)) * (2 * (T - t) ^ (2 - 1) * (-1))) /
        ((T - t) ^ 2) ^ 2) t :=
    hnum.div hpow (pow_ne_zero 2 hne)
  have heq : (fun s ↦ (κ * z_ε * Real.exp (-ρ * s) * (1 - ρ * (T - s))) / (T - s) ^ 2) =
      (fun s ↦ κ * z_ε * Real.exp (-ρ * s) / (T - s) ^ 2 * (1 - ρ * (T - s))) := by
    ext s
    ring
  rw [heq] at hquot
  convert hquot using 1
  have hne2 : (T - t) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hne3 : (T - t) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  field_simp [hne, hne2, hne3]
  ring

/-- **Global strict convexity of `reducedCost` on `(-∞, T)`**: whenever `0 < κ` and `0 < z_ε`,
`Φ''(t) > 0` for all `t < T`, so `reducedCost κ ρ T z_ε` is strictly convex on `Set.Iio T`. -/
theorem strictConvexOn_reducedCost {κ ρ T z_ε : ℝ} (hκ : 0 < κ) (hz : 0 < z_ε) :
    StrictConvexOn ℝ (Iio T) (reducedCost κ ρ T z_ε) := by
  refine strictConvexOn_of_deriv2_pos (convex_Iio T) ?_ ?_
  · intro t ht
    have hne : t ≠ T := ne_of_lt ht
    exact (hasDerivAt_reducedCost κ ρ T z_ε t hne).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Iio] at ht
    have hne : t ≠ T := ne_of_lt ht
    have hpos_sub : 0 < T - t := sub_pos.mpr ht
    have hd1 : deriv (reducedCost κ ρ T z_ε) =
        fun s ↦ κ * z_ε * Real.exp (-ρ * s) / (T - s) ^ 2 * (1 - ρ * (T - s)) := by
      ext s
      by_cases hs : s = T
      · subst hs
        have hnotdiff : ¬ DifferentiableAt ℝ (reducedCost κ ρ s z_ε) s := by
          intro hdiff
          have hcont := hdiff.continuousAt
          have hlim : Tendsto (fun r ↦ (r - s) * reducedCost κ ρ s z_ε r) (𝓝[≠] s) (𝓝 0) := by
            have h0 : Tendsto (fun r ↦ r - s) (𝓝[≠] s) (𝓝 (s - s)) :=
              (continuous_id.sub continuous_const).tendsto s |>.mono_left nhdsWithin_le_nhds
            rw [sub_self] at h0
            simpa using h0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          have hconst_lim : Tendsto (fun r ↦ (r - s) * reducedCost κ ρ s z_ε r) (𝓝[≠] s)
              (𝓝 (-κ * z_ε * Real.exp (-ρ * s))) := by
            have hcongr : (fun r ↦ (r - s) * reducedCost κ ρ s z_ε r) =ᶠ[𝓝[≠] s]
                (fun r ↦ -κ * z_ε * Real.exp (-ρ * r)) := by
              filter_upwards [self_mem_nhdsWithin] with r hr
              have hne' : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
              rw [reducedCost_def]
              field_simp [hne']
              ring
            refine Tendsto.congr' hcongr.symm ?_
            have hc : Continuous (fun r ↦ -κ * z_ε * Real.exp (-ρ * r)) := by fun_prop
            exact (hc.tendsto s).mono_left nhdsWithin_le_nhds
          have heq0 : -κ * z_ε * Real.exp (-ρ * s) = 0 := tendsto_nhds_unique hconst_lim hlim
          have hne0 : -κ * z_ε * Real.exp (-ρ * s) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hκ.ne') hz.ne') (Real.exp_pos _).ne'
          exact hne0 heq0
        rw [deriv_zero_of_not_differentiableAt hnotdiff]
        simp
      · exact (hasDerivAt_reducedCost κ ρ T z_ε s hs).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd1, (hasDerivAt_deriv_reducedCost κ ρ T z_ε t hne).deriv]
    refine mul_pos (div_pos (mul_pos (mul_pos hκ hz) (Real.exp_pos _)) (pow_pos hpos_sub 3)) ?_
    positivity

/-- On `(-∞, T - 1 / ρ]`, `reducedCost κ ρ T z_ε` is strictly antitone whenever `0 < κ`, `0 < z_ε`,
and `0 < ρ`. -/
theorem reducedCost_strictAntiOn_left {κ ρ T z_ε : ℝ} (hκ : 0 < κ) (hz : 0 < z_ε) (hρ : 0 < ρ) :
    StrictAntiOn (reducedCost κ ρ T z_ε) (Iic (T - 1 / ρ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (T - 1 / ρ)) ?_ ?_
  · intro t ht
    have htT : t < T := lt_of_le_of_lt ht (sub_lt_self T (one_div_pos.mpr hρ))
    exact (hasDerivAt_reducedCost κ ρ T z_ε t htT.ne).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Iic, mem_Iio] at ht
    have htT : t < T := lt_trans ht (sub_lt_self T (one_div_pos.mpr hρ))
    rw [(hasDerivAt_reducedCost κ ρ T z_ε t htT.ne).deriv]
    have hpos_sub : 0 < T - t := sub_pos.mpr htT
    have hneg_fac : 1 - ρ * (T - t) < 0 := by
      have hgt : 1 / ρ < T - t := by linarith
      have : 1 < ρ * (T - t) := (div_lt_iff₀' hρ).mp hgt
      linarith
    exact mul_neg_of_pos_of_neg
      (div_pos (mul_pos (mul_pos hκ hz) (Real.exp_pos _)) (pow_pos hpos_sub 2)) hneg_fac

/-- On `[T - 1 / ρ, T)`, `reducedCost κ ρ T z_ε` is strictly monotone whenever `0 < κ`, `0 < z_ε`,
and `0 < ρ`. -/
theorem reducedCost_strictMonoOn_right {κ ρ T z_ε : ℝ} (hκ : 0 < κ) (hz : 0 < z_ε) (hρ : 0 < ρ) :
    StrictMonoOn (reducedCost κ ρ T z_ε) (Ico (T - 1 / ρ) T) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (T - 1 / ρ) T) ?_ ?_
  · intro t ht
    exact (hasDerivAt_reducedCost κ ρ T z_ε t ht.2.ne).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico, mem_Ioo] at ht
    rw [(hasDerivAt_reducedCost κ ρ T z_ε t ht.2.ne).deriv]
    have hpos_sub : 0 < T - t := sub_pos.mpr ht.2
    have hpos_fac : 0 < 1 - ρ * (T - t) := by
      have hlt : T - t < 1 / ρ := by linarith [ht.1]
      have : ρ * (T - t) < 1 := (lt_div_iff₀' hρ).mp hlt
      linarith
    exact mul_pos
      (div_pos (mul_pos (mul_pos hκ hz) (Real.exp_pos _)) (pow_pos hpos_sub 2)) hpos_fac

/-- Feasibility predicate for a single-intervention pair `(t, ξ)` in `\eqref{1intervention}`:
`t ∈ [0, T]`, `ξ ∈ (0, ξ_M]`, and `(T - t) * ξ = z_ε`. -/
def FeasibleOneIntervention (T ξ_M z_ε t ξ : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ T ∧ 0 < ξ ∧ ξ ≤ ξ_M ∧ (T - t) * ξ = z_ε

/-- Characterization of `FeasibleOneIntervention`. -/
@[simp]
theorem feasibleOneIntervention_iff (T ξ_M z_ε t ξ : ℝ) :
    FeasibleOneIntervention T ξ_M z_ε t ξ ↔
      0 ≤ t ∧ t ≤ T ∧ 0 < ξ ∧ ξ ≤ ξ_M ∧ (T - t) * ξ = z_ε := Iff.rfl

/-- Any feasible single intervention `(t, ξ)` with `0 < z_ε` and `0 < ξ_M` satisfies
`t ∈ [0, T - z_ε / ξ_M]` and `t < T`. -/
theorem feasibleOneIntervention_time_mem {T ξ_M z_ε t ξ : ℝ} (hξM : 0 < ξ_M) (hz : 0 < z_ε)
    (hfeas : FeasibleOneIntervention T ξ_M z_ε t ξ) :
    t ≤ T - z_ε / ξ_M ∧ t < T := by
  rcases hfeas with ⟨_, _, hξ0, hξle, hbind⟩
  have hTt_pos : 0 < T - t := by
    by_contra hle
    push Not at hle
    have : (T - t) * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hξ0.le
    linarith
  have htT : t < T := sub_pos.mp hTt_pos
  have hle_mul : z_ε ≤ (T - t) * ξ_M := by
    rw [← hbind]
    exact mul_le_mul_of_nonneg_left hξle hTt_pos.le
  have hdiv : z_ε / ξ_M ≤ T - t := (div_le_iff₀ hξM).mpr hle_mul
  exact ⟨by linarith, htT⟩

/-- **Theorem 3.2, Case 1 (named `theorem3_1_case1` in Lean)**: when `1 / T ≤ ρ ≤ ξ_M / z_ε`,
`(t̂, ξ̂_ε) = (T - 1 / ρ, ρ z_ε)` is feasible and is the strictly unique global minimizer of
`oneIntCost κ ρ t ξ` over all feasible single interventions. -/
theorem theorem3_1_case1 {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hT : 0 < T)
    (hξM : 0 < ξ_M) (hz : 0 < z_ε)
    (hlow : 1 / T ≤ ρ) (hhigh : ρ ≤ ξ_M / z_ε) :
    FeasibleOneIntervention T ξ_M z_ε (T - 1 / ρ) (ρ * z_ε) ∧
      ∀ t ξ, FeasibleOneIntervention T ξ_M z_ε t ξ →
        oneIntCost κ ρ (T - 1 / ρ) (ρ * z_ε) ≤ oneIntCost κ ρ t ξ ∧
          ((t, ξ) ≠ (T - 1 / ρ, ρ * z_ε) →
            oneIntCost κ ρ (T - 1 / ρ) (ρ * z_ε) < oneIntCost κ ρ t ξ) := by
  have h1ρ_le_T : 1 / ρ ≤ T := by
    have h1 : 1 ≤ T * ρ := (div_le_iff₀' hT).mp hlow
    exact (div_le_iff₀' hρ).mpr (by linarith)
  have h1ρ_pos : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hfeas_hat : FeasibleOneIntervention T ξ_M z_ε (T - 1 / ρ) (ρ * z_ε) := by
    refine ⟨by linarith, by linarith, mul_pos hρ hz, (le_div_iff₀ hz).mp hhigh, ?_⟩
    field_simp [hρ.ne']
    ring
  refine ⟨hfeas_hat, fun t ξ hfeas ↦ ?_⟩
  obtain ⟨_, htT⟩ := feasibleOneIntervention_time_mem hξM hz hfeas
  have hcost_hat : oneIntCost κ ρ (T - 1 / ρ) (ρ * z_ε) =
      reducedCost κ ρ T z_ε (T - 1 / ρ) :=
    oneIntCost_eq_reducedCost κ ρ T z_ε (T - 1 / ρ) (ρ * z_ε)
      (sub_lt_self T h1ρ_pos) hfeas_hat.2.2.2.2
  have hcost_t : oneIntCost κ ρ t ξ = reducedCost κ ρ T z_ε t :=
    oneIntCost_eq_reducedCost κ ρ T z_ε t ξ htT hfeas.2.2.2.2
  rw [hcost_hat, hcost_t]
  have hle : reducedCost κ ρ T z_ε (T - 1 / ρ) ≤ reducedCost κ ρ T z_ε t := by
    rcases le_or_gt t (T - 1 / ρ) with htl | htr
    · exact (reducedCost_strictAntiOn_left hκ hz hρ).antitoneOn htl le_rfl htl
    · exact (reducedCost_strictMonoOn_right hκ hz hρ).monotoneOn
        ⟨le_rfl, sub_lt_self T h1ρ_pos⟩ ⟨htr.le, htT⟩ htr.le
  refine ⟨hle, fun hne ↦ ?_⟩
  have ht_ne : t ≠ T - 1 / ρ := by
    intro hteq
    apply hne
    ext
    · exact hteq
    · have h1 := hfeas.2.2.2.2
      rw [hteq] at h1
      have hne1 : T - (T - 1 / ρ) ≠ 0 :=
        sub_ne_zero.mpr (sub_lt_self T h1ρ_pos).ne'
      have hξeq : ξ = z_ε / (T - (T - 1 / ρ)) := (eq_div_iff hne1).mpr (by linarith)
      rw [hξeq]
      field_simp [hρ.ne']
      ring
  rcases lt_or_gt_of_ne ht_ne with htl | htr
  · exact reducedCost_strictAntiOn_left hκ hz hρ htl.le le_rfl htl
  · exact reducedCost_strictMonoOn_right hκ hz hρ ⟨le_rfl, sub_lt_self T h1ρ_pos⟩ ⟨htr.le, htT⟩ htr

/-- **Theorem 3.2, Case 2 (named `theorem3_1_case2` in Lean)**: when `ρ < 1 / T`
(with `0 < z_ε / T ≤ ξ_M`), `(t̂, ξ̂_ε) = (0, z_ε / T)` is feasible and is the strictly unique
global minimizer of `oneIntCost κ ρ t ξ` over all feasible single interventions. -/
theorem theorem3_1_case2 {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hT : 0 < T)
    (hξM : 0 < ξ_M) (hz : 0 < z_ε)
    (hq : z_ε / T ≤ ξ_M) (hlow : ρ < 1 / T) :
    FeasibleOneIntervention T ξ_M z_ε 0 (z_ε / T) ∧
      ∀ t ξ, FeasibleOneIntervention T ξ_M z_ε t ξ →
        oneIntCost κ ρ 0 (z_ε / T) ≤ oneIntCost κ ρ t ξ ∧
          ((t, ξ) ≠ (0, z_ε / T) →
            oneIntCost κ ρ 0 (z_ε / T) < oneIntCost κ ρ t ξ) := by
  have hT_lt_1ρ : T < 1 / ρ := by
    have h1 : T * ρ < 1 := (lt_div_iff₀' hT).mp hlow
    exact (lt_div_iff₀' hρ).mpr (by linarith)
  have h0_mem : 0 ∈ Ico (T - 1 / ρ) T := ⟨by linarith, hT⟩
  have hfeas_hat : FeasibleOneIntervention T ξ_M z_ε 0 (z_ε / T) := by
    refine ⟨le_rfl, hT.le, div_pos hz hT, hq, ?_⟩
    simp only [sub_zero]
    exact mul_div_cancel₀ z_ε hT.ne'
  refine ⟨hfeas_hat, fun t ξ hfeas ↦ ?_⟩
  obtain ⟨_, htT⟩ := feasibleOneIntervention_time_mem hξM hz hfeas
  have ht_mem : t ∈ Ico (T - 1 / ρ) T := ⟨by linarith [hfeas.1], htT⟩
  have hcost_hat : oneIntCost κ ρ 0 (z_ε / T) = reducedCost κ ρ T z_ε 0 :=
    oneIntCost_eq_reducedCost κ ρ T z_ε 0 (z_ε / T) hT hfeas_hat.2.2.2.2
  have hcost_t : oneIntCost κ ρ t ξ = reducedCost κ ρ T z_ε t :=
    oneIntCost_eq_reducedCost κ ρ T z_ε t ξ htT hfeas.2.2.2.2
  rw [hcost_hat, hcost_t]
  refine ⟨(reducedCost_strictMonoOn_right hκ hz hρ).monotoneOn h0_mem ht_mem hfeas.1, fun hne ↦ ?_⟩
  have ht_ne : t ≠ 0 := by
    intro hteq
    apply hne
    ext
    · exact hteq
    · have h1 := hfeas.2.2.2.2
      rw [hteq, sub_zero] at h1
      exact (eq_div_iff hT.ne').mpr (by linarith)
  exact reducedCost_strictMonoOn_right hκ hz hρ h0_mem ht_mem
    (lt_of_le_of_ne hfeas.1 ht_ne.symm)

/-- **Theorem 3.2, Case 3 (named `theorem3_1_case3` in Lean)**: when `ρ > ξ_M / z_ε` (with
`0 < z_ε / T ≤ ξ_M`), `(t̂, ξ̂_ε) = (T - z_ε / ξ_M, ξ_M)` is feasible and is the strictly unique
global minimizer of `oneIntCost κ ρ t ξ` over all feasible single interventions. -/
theorem theorem3_1_case3 {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hT : 0 < T)
    (hξM : 0 < ξ_M) (hz : 0 < z_ε)
    (hq : z_ε / T ≤ ξ_M) (hhigh : ξ_M / z_ε < ρ) :
    FeasibleOneIntervention T ξ_M z_ε (T - z_ε / ξ_M) ξ_M ∧
      ∀ t ξ, FeasibleOneIntervention T ξ_M z_ε t ξ →
        oneIntCost κ ρ (T - z_ε / ξ_M) ξ_M ≤ oneIntCost κ ρ t ξ ∧
          ((t, ξ) ≠ (T - z_ε / ξ_M, ξ_M) →
            oneIntCost κ ρ (T - z_ε / ξ_M) ξ_M < oneIntCost κ ρ t ξ) := by
  have h1ρ_lt : 1 / ρ < z_ε / ξ_M := by
    have h1 : ξ_M < ρ * z_ε := (div_lt_iff₀ hz).mp hhigh
    have h2 : ξ_M / ρ < z_ε := (div_lt_iff₀' hρ).mpr h1
    have h3 : (1 / ρ) * ξ_M < z_ε := by simpa [one_div, div_eq_mul_inv, mul_comm] using h2
    exact (lt_div_iff₀ hξM).mpr h3
  have hzq_le_T : z_ε / ξ_M ≤ T := by
    have h1 : z_ε ≤ ξ_M * T := (div_le_iff₀ hT).mp hq
    exact (div_le_iff₀ hξM).mpr (by linarith)
  have hzq_pos : 0 < z_ε / ξ_M := div_pos hz hξM
  have hb_mem : T - z_ε / ξ_M ∈ Iic (T - 1 / ρ) := by
    simp only [mem_Iic]
    linarith
  have hfeas_hat : FeasibleOneIntervention T ξ_M z_ε (T - z_ε / ξ_M) ξ_M := by
    refine ⟨by linarith, by linarith, hξM, le_rfl, ?_⟩
    have : T - (T - z_ε / ξ_M) = z_ε / ξ_M := by ring
    rw [this]
    exact div_mul_cancel₀ z_ε hξM.ne'
  refine ⟨hfeas_hat, fun t ξ hfeas ↦ ?_⟩
  obtain ⟨ht_le_b, htT⟩ := feasibleOneIntervention_time_mem hξM hz hfeas
  have hcost_hat : oneIntCost κ ρ (T - z_ε / ξ_M) ξ_M =
      reducedCost κ ρ T z_ε (T - z_ε / ξ_M) :=
    oneIntCost_eq_reducedCost κ ρ T z_ε (T - z_ε / ξ_M) ξ_M
      (sub_lt_self T hzq_pos) hfeas_hat.2.2.2.2
  have hcost_t : oneIntCost κ ρ t ξ = reducedCost κ ρ T z_ε t :=
    oneIntCost_eq_reducedCost κ ρ T z_ε t ξ htT hfeas.2.2.2.2
  rw [hcost_hat, hcost_t]
  refine ⟨(reducedCost_strictAntiOn_left hκ hz hρ).antitoneOn
    (ht_le_b.trans hb_mem) hb_mem ht_le_b, fun hne ↦ ?_⟩
  have ht_ne : t ≠ T - z_ε / ξ_M := by
    intro hteq
    apply hne
    ext
    · exact hteq
    · have h1 := hfeas.2.2.2.2
      rw [hteq] at h1
      have hsub : T - (T - z_ε / ξ_M) = z_ε / ξ_M := by ring
      rw [hsub] at h1
      have hne1 : z_ε / ξ_M ≠ 0 := hzq_pos.ne'
      have hξeq : ξ = z_ε / (z_ε / ξ_M) := (eq_div_iff hne1).mpr (by linarith)
      rw [hξeq]
      field_simp [hz.ne', hξM.ne']
  exact reducedCost_strictAntiOn_left hκ hz hρ (ht_le_b.trans hb_mem) hb_mem
    (lt_of_le_of_ne ht_le_b ht_ne)

/-- **Theorem 3.2 (unified 3-regime characterization; named `theorem3_1_optimal_solution` in
Lean)**:
combines Cases 1, 2, and 3 into a single theorem returning the optimal intervention `(t̂, ξ̂_ε)`
for any discount rate `ρ > 0` under `0 < z_ε / T ≤ ξ_M`. -/
theorem theorem3_1_optimal_solution {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hT : 0 < T)
    (hξM : 0 < ξ_M) (hz : 0 < z_ε) (hq : z_ε / T ≤ ξ_M) :
    ∃ t_hat ξ_hat,
      FeasibleOneIntervention T ξ_M z_ε t_hat ξ_hat ∧
        (∀ t ξ, FeasibleOneIntervention T ξ_M z_ε t ξ →
          oneIntCost κ ρ t_hat ξ_hat ≤ oneIntCost κ ρ t ξ) ∧
        ((1 / T ≤ ρ ∧ ρ ≤ ξ_M / z_ε) → t_hat = T - 1 / ρ ∧ ξ_hat = ρ * z_ε) ∧
        (ρ < 1 / T → t_hat = 0 ∧ ξ_hat = z_ε / T) ∧
        (ξ_M / z_ε < ρ → t_hat = T - z_ε / ξ_M ∧ ξ_hat = ξ_M) := by
  rcases lt_or_ge ρ (1 / T) with hlt | hge
  · obtain ⟨hfeas, hopt⟩ := theorem3_1_case2 hκ hρ hT hξM hz hq hlt
    refine ⟨0, z_ε / T, hfeas, fun t ξ hf ↦ (hopt t ξ hf).1, ?_, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
    · intro h
      linarith [h.1]
    · intro h
      have hle_case2 : 1 / T ≤ ξ_M / z_ε := by
        have h1 : z_ε ≤ ξ_M * T := (div_le_iff₀ hT).mp hq
        have h2 : z_ε / ξ_M ≤ T := (div_le_iff₀ hξM).mpr (by linarith)
        have h3 : 1 / T ≤ 1 / (z_ε / ξ_M) := one_div_le_one_div_of_le (div_pos hz hξM) h2
        simpa [one_div_div] using h3
      linarith
  · rcases le_or_gt ρ (ξ_M / z_ε) with hle | hgt
    · obtain ⟨hfeas, hopt⟩ := theorem3_1_case1 hκ hρ hT hξM hz hge hle
      refine ⟨T - 1 / ρ, ρ * z_ε, hfeas, fun t ξ hf ↦ (hopt t ξ hf).1,
        fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (not_lt.mpr hge), fun h ↦ absurd h (not_lt.mpr hle)⟩
    · obtain ⟨hfeas, hopt⟩ := theorem3_1_case3 hκ hρ hT hξM hz hq hgt
      refine ⟨T - z_ε / ξ_M, ξ_M, hfeas, fun t ξ hf ↦ (hopt t ξ hf).1,
        fun h ↦ absurd hgt (not_lt.mpr h.2), fun h ↦ absurd h (not_lt.mpr hge),
        fun _ ↦ ⟨rfl, rfl⟩⟩

/-- **Section 3.1 Waiting-Time Criterion (line 477)**: the interior optimal intervention time
`T - 1 / ρ` is strictly positive (`0 < T - 1 / ρ`) if and only if `1 / T < ρ`, and for
`T = 30`, `ρ = 5 / 100` (`5%`), the optimal delay is `T - 1 / ρ = 10` years. -/
theorem section3_1_waiting_time {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    (0 < T - 1 / ρ ↔ 1 / T < ρ) ∧
      (T = 30 → ρ = 5 / 100 → T - 1 / ρ = 10) := by
  refine ⟨?_, fun hT30 hρ5 ↦ ?_⟩
  · constructor
    · intro h
      have h1 : 1 / ρ < T := sub_pos.mp h
      rw [one_div] at h1 ⊢
      exact (inv_lt_comm₀ hρ hT).mp h1
    · intro h
      rw [one_div] at h ⊢
      exact sub_pos.mpr ((inv_lt_comm₀ hT hρ).mp h)
  · rw [hT30, hρ5]
    norm_num

/-- **Section 3.1 Uniform Benchmark Verification (line 481)**: for `T = 30`, `ξ_M = 1000`,
`κ = 1`, `ρ = 8 / 100`, `V ~ Uniform(0, 1]`, and `D ~ Uniform(1000, 1500]`, both uniform laws
are probability measures with means `1 / 2` and `1250`, and whenever `12500 < z_ε` and
`z_ε ≤ 30000`, Case 3 governs (`ρ > ξ_M / z_ε`) so the constrained optimal intervention time
`t̂ = 30 - z_ε / 1000` is strictly earlier than the unconstrained stationary point
`T - 1 / ρ = 17.5`. -/
theorem section3_1_uniform_benchmark {z_ε : ℝ} (hz_low : 12500 < z_ε) (hz_high : z_ε ≤ 30000) :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) ∧
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1000 1500) ∧
      (∫ x, x ∂(TauCeti.Probability.uniformMeasure 0 1) = 1 / 2) ∧
      (∫ x, x ∂(TauCeti.Probability.uniformMeasure 1000 1500) = 1250) ∧
      FeasibleOneIntervention 30 1000 z_ε (30 - z_ε / 1000) 1000 ∧
      (30 - z_ε / 1000 < 30 - 1 / (8 / 100 : ℝ)) := by
  refine ⟨TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := 0) (b := 1) (by norm_num),
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := 1000) (b := 1500) (by norm_num),
    ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.Probability.integral_id_uniformMeasure (a := 0) (b := 1) (by norm_num)]
    norm_num
  · rw [TauCeti.Probability.integral_id_uniformMeasure (a := 1000) (b := 1500) (by norm_num)]
    norm_num
  · have hz_pos : 0 < z_ε := by linarith
    have hq : z_ε / 30 ≤ 1000 := by linarith
    have hhigh : (1000 : ℝ) / z_ε < 8 / 100 := by
      rw [div_lt_iff₀ hz_pos]
      linarith
    exact (theorem3_1_case3 (κ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hz_pos hq hhigh).1
  · linarith

end Papers.arxiv_2407_05774
