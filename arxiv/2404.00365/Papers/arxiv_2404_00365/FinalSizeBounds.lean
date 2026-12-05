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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2404_00365.GlobalAgeIndep

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Asymptotic Susceptible Limit and Repaired Final-Size Bounds

This module formalizes the asymptotic susceptible limit `S_f = lim_{t → ∞} S(t)`, improper
integral identities on `[0, ∞)`, repaired final-size inequalities accounting for nonzero initial
infection `I₀ > 0`, and the zero-infection invariance theorem (Section 4.1) of Ghosh, Banerjee,
and Volpert, *"An age-distributed immuno-epidemiological model with information-based vaccination
decision"* (`arXiv:2404.00365v1`).

## Main declarations

* Asymptotic limit and improper integral identities:
  `exists_tendsto_finalSusceptible`, `finalSusceptible_pos`,
  `integrableOn_newlyInfectedIndep`, `integral_Ici_newlyInfectedIndep_eq`,
  `integrableOn_one_sub_rho_mul_I`, `log_finalSusceptible_div_eq`.
* Repaired final-size inequalities and zero-infection invariance:
  `integral_Ici_one_sub_rho_mul_I_le`, `log_finalSusceptible_bound_repaired`,
  `finalSusceptible_lt_init`, `finalSize_bound_repaired`, `finalSize_bound_repaired_le`,
  `finalSusceptible_eq_init_of_I_zero`.

## Source correspondence

* Section 4.1 (`\label{final_size_eqn_1}`–`\label{final_size_F}`):
  `exists_tendsto_finalSusceptible`, `finalSusceptible_pos`,
  `integral_Ici_newlyInfectedIndep_eq`, `log_finalSusceptible_div_eq`,
  `integral_Ici_one_sub_rho_mul_I_le`, `log_finalSusceptible_bound_repaired`,
  `finalSize_bound_repaired`, `finalSize_bound_repaired_le`,
  `finalSusceptible_eq_init_of_I_zero`.

## Formalization Notes

* In Section 4.1 (line 592 of `arXiv:2404.00365v1`), the balance equation for `I(t)` omits the
  initial infected count `I₀`, and the subsequent final-size bound divides by `S₀ - S_f`. When
  `I₀ = 0` and `R₀ = D₀ = 0`, `I(t) = 0` and `S(t) = S₀` for all `t ≥ 0`
  (`finalSusceptible_eq_init_of_I_zero`), so `S₀ - S_f = 0`. Including `I₀ > 0` yields the
  repaired integral and logarithmic bounds (`integral_Ici_one_sub_rho_mul_I_le`,
  `log_finalSusceptible_bound_repaired`, `finalSize_bound_repaired`) with denominator
  `I₀ + S₀ - S_f > 0`.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral Filter
open scoped Interval Topology

namespace Papers.arxiv_2404_00365

/-! ### Private Improper-Integral and Exponential Helpers -/

section FinalSizeBoundsHelpers

private lemma integrableOn_Ici_and_integral_eq_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f t)
    (htendsto : Filter.Tendsto (fun t ↦ ∫ ζ in (0 : ℝ)..t, f ζ) Filter.atTop (nhds L)) :
    IntegrableOn f (Set.Ici 0) ∧ (∫ ζ in Set.Ici (0 : ℝ), f ζ) = L := by
  have hfi : ∀ t : ℝ, IntegrableOn f (Set.Ioc 0 t) volume := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact ((hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · rw [Set.Ioc_eq_empty (not_lt.mpr ht)]
      exact integrableOn_empty
  have hnorm_tendsto :
      Filter.Tendsto (fun t ↦ ∫ ζ in (0 : ℝ)..t, ‖f ζ‖) Filter.atTop (nhds L) := by
    refine htendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le ht] at hζ
    exact (Real.norm_of_nonneg (hf_nonneg ζ hζ.1)).symm
  have hf_Ioi : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto L 0 hfi Filter.tendsto_id hnorm_tendsto
  have hf_Ici : IntegrableOn f (Set.Ici 0) := hf_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_Ioi : (∫ ζ in Set.Ioi (0 : ℝ), f ζ) = L :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hf_Ioi Filter.tendsto_id)
      htendsto
  exact ⟨hf_Ici, (integral_Ici_eq_integral_Ioi (f := f) (x := 0) (μ := volume)).trans hint_Ioi⟩

private lemma exp_neg_mul_integral_eq {k t : ℝ} (hk : 0 < k) :
    (∫ ζ in (0 : ℝ)..t, Real.exp (-k * ζ)) = (1 - Real.exp (-k * t)) / k := by
  have hderiv : ∀ ζ ∈ Set.uIcc 0 t,
      HasDerivAt (fun x ↦ -Real.exp (-k * x) / k) (Real.exp (-k * ζ)) ζ := by
    intro ζ _
    have h1 : HasDerivAt (fun x ↦ Real.exp (-k * x)) (Real.exp (-k * ζ) * (-k)) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (-k)).exp
    refine (h1.neg.div_const k).congr_deriv ?_
    calc
      -(Real.exp (-k * ζ) * -k) / k = Real.exp (-k * ζ) * (k / k) := by ring
      _ = Real.exp (-k * ζ) := by rw [div_self hk.ne', mul_one]
  have hint : IntervalIntegrable (fun x ↦ Real.exp (-k * x)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma one_sub_rho_le_exp_neg_mul
    {β S₀ I₀ R₀ D₀ ρ₀ k : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hρ₀ : ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - ρ t ≤ (1 - ρ₀) * Real.exp (-k * t) := by
  rw [hsol.one_sub_rho_eq hPm_cont ht]
  have hi2 : IntervalIntegrable (fun ξ ↦ P (m I ξ)) volume 0 t :=
    ((hPm_cont.mono Set.Icc_subset_Ici_self).mono (by rw [Set.uIcc_of_le ht])).intervalIntegrable
  have hint_ge : k * t ≤ ∫ ξ in (0 : ℝ)..t, P (m I ξ) := by
    have hm := intervalIntegral.integral_mono_on ht intervalIntegrable_const hi2
      (fun ξ hξ ↦ hPm_ge ξ hξ.1)
    simpa [mul_comm] using hm
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sub_nonneg.mpr hρ₀)

end FinalSizeBoundsHelpers

/-! ### Asymptotic Susceptible Limit and Repaired Final-Size Bounds -/

section FinalSizeBoundsSection

/-- Existence and nonnegativity of the asymptotic susceptible limit `S_f = lim_{t → ∞} S(t)`,
together with `S_f ≤ S₀`. -/
theorem exists_tendsto_finalSusceptible
    {β S₀ I₀ R₀ D₀ ρ₀ : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t)) :
    ∃ S_f : ℝ, 0 ≤ S_f ∧ S_f ≤ S₀ ∧ Filter.Tendsto S Filter.atTop (nhds S_f) := by
  have hb := hsol.bounds hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ hI₀ hR₀ hD₀ hρ₀
    hPm_cont hPm_nonneg
  have hanti := hsol.antitoneOn_S hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ hI₀ hR₀ hD₀
    hρ₀ hPm_cont hPm_nonneg
  let g : ℝ → ℝ := fun t ↦ S (max t 0)
  have hg_anti : Antitone g := fun t₁ t₂ hle ↦
    hanti (le_max_right t₁ 0) (le_max_right t₂ 0) (max_le_max hle le_rfl)
  have hg_bdd : BddBelow (Set.range g) :=
    ⟨0, Set.forall_mem_range.mpr fun t ↦ (hb (max t 0) (le_max_right t 0)).1.1⟩
  have hS_tendsto : Filter.Tendsto S Filter.atTop (nhds (⨅ t : ℝ, g t)) := by
    refine (tendsto_atTop_ciInf hg_anti hg_bdd).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simp [g, max_eq_left ht]
  have hSf_nonneg : 0 ≤ ⨅ t : ℝ, g t :=
    le_ciInf fun t ↦ (hb (max t 0) (le_max_right t 0)).1.1
  have hSf_le : (⨅ t : ℝ, g t) ≤ S₀ := by
    refine le_of_tendsto hS_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [hsol.S_init] using hanti le_rfl ht ht
  exact ⟨⨅ t : ℝ, g t, hSf_nonneg, hSf_le, hS_tendsto⟩

/-- Strict positivity `0 < S_f` of the asymptotic susceptible limit whenever `0 < S₀` and
the vaccination uptake rate `P(m(I)(ζ))` is uniformly bounded below by `k > 0`. -/
theorem finalSusceptible_pos
    {β S₀ I₀ R₀ D₀ ρ₀ k S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hk_pos : 0 < k)
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    0 < S_f := by
  have hb := hsol.bounds hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_pos.le hI₀ hR₀ hD₀
    hρ₀ hPm_cont fun ζ hζ ↦ hk_pos.le.trans (hPm_ge ζ hζ)
  let L : ℝ := S₀ * Real.exp (-β * (S₀ + I₀) / k)
  have hS_ge : ∀ t ∈ Set.Ici (0 : ℝ), L ≤ S t := by
    intro t ht
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 t := by rw [Set.uIcc_of_le ht]
    have hi_lhs : IntervalIntegrable (fun ζ ↦ (1 - ρ ζ) * I ζ) volume 0 t :=
      (((continuousOn_const.sub (hsol.continuousOn_ρ.mono hsub)).mul
        (hsol.continuousOn_I.mono hsub)).mono hsub_uIcc).intervalIntegrable
    have hi_rhs : IntervalIntegrable (fun ζ ↦ (S₀ + I₀) * Real.exp (-k * ζ)) volume 0 t :=
      ((continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn).mono hsub_uIcc).intervalIntegrable
    have hint_le : (∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ) ≤ (S₀ + I₀) / k := by
      have hm : (∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ) ≤
          ∫ ζ in (0 : ℝ)..t, (S₀ + I₀) * Real.exp (-k * ζ) := by
        refine intervalIntegral.integral_mono_on ht hi_lhs hi_rhs fun ζ hζ ↦ ?_
        have h1subρ := (one_sub_rho_le_exp_neg_mul hsol hρ₀.2 hPm_cont hPm_ge hζ.1).trans
          (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [hρ₀.1]))
        calc
          (1 - ρ ζ) * I ζ ≤ Real.exp (-k * ζ) * (S₀ + I₀) :=
            mul_le_mul h1subρ (hb ζ hζ.1).2.1.2 (hb ζ hζ.1).2.1.1 (Real.exp_pos _).le
          _ = (S₀ + I₀) * Real.exp (-k * ζ) := mul_comm _ _
      rw [intervalIntegral.integral_const_mul, exp_neg_mul_integral_eq hk_pos] at hm
      have h1sub_le : (1 - Real.exp (-k * t)) / k ≤ 1 / k := by
        gcongr
        linarith [Real.exp_pos (-k * t)]
      calc
        (∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ)
            ≤ (S₀ + I₀) * ((1 - Real.exp (-k * t)) / k) := hm
        _ ≤ (S₀ + I₀) * (1 / k) := mul_le_mul_of_nonneg_left h1sub_le (add_nonneg hS₀_pos.le hI₀)
        _ = (S₀ + I₀) / k := by ring
    have hexp_ge : Real.exp (-β * (S₀ + I₀) / k) ≤
        Real.exp (-β * ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hint_le hβ
      linarith [show -β * (S₀ + I₀) / k = -(β * ((S₀ + I₀) / k)) by ring]
    rw [hsol.susceptible_eq ht]
    exact mul_le_mul_of_nonneg_left hexp_ge hS₀_pos.le
  have hSf_ge : L ≤ S_f :=
    isClosed_Ici.mem_of_tendsto hS_tendsto
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hS_ge t ht)
  exact lt_of_lt_of_le (mul_pos hS₀_pos (Real.exp_pos _)) hSf_ge

private lemma newlyInfectedIndep_nonneg_on_Ici
    {β S₀ I₀ R₀ D₀ ρ₀ : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t)) :
    ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ newlyInfectedIndep β S I ρ t := by
  have hb := hsol.bounds hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ hI₀ hR₀ hD₀ hρ₀
    hPm_cont hPm_nonneg
  intro t ht
  rcases hb t ht with ⟨⟨hS, _⟩, ⟨hI, _⟩, _, _, ⟨_, hρ1⟩⟩
  rw [newlyInfectedIndep_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg hβ hS) (sub_nonneg.mpr hρ1)) hI

private lemma tendsto_integral_newlyInfectedIndep
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    Filter.Tendsto (fun t ↦ ∫ ζ in (0 : ℝ)..t, newlyInfectedIndep β S I ρ ζ)
      Filter.atTop (nhds (S₀ - S_f)) := by
  refine (tendsto_const_nhds.sub hS_tendsto).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hsol.intervalIntegral_newlyInfectedIndep_eq ht).symm

/-- Integrability on `[0, ∞)` of the newly infected rate `newlyInfectedIndep β S I ρ`. -/
theorem integrableOn_newlyInfectedIndep
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    IntegrableOn (newlyInfectedIndep β S I ρ) (Set.Ici 0) :=
  (integrableOn_Ici_and_integral_eq_of_tendsto
    (continuousOn_newlyInfectedIndep β hsol.continuousOn_S hsol.continuousOn_I hsol.continuousOn_ρ)
    (newlyInfectedIndep_nonneg_on_Ici hsol hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond
      hS₀ hI₀ hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg)
    (tendsto_integral_newlyInfectedIndep hsol hS_tendsto)).1

/-- Total cumulative infections identity on `[0, ∞)`:
`∫ ζ in Set.Ici 0, newlyInfectedIndep β S I ρ ζ = S₀ - S_f`. -/
theorem integral_Ici_newlyInfectedIndep_eq
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    (∫ ζ in Set.Ici (0 : ℝ), newlyInfectedIndep β S I ρ ζ) = S₀ - S_f :=
  (integrableOn_Ici_and_integral_eq_of_tendsto
    (continuousOn_newlyInfectedIndep β hsol.continuousOn_S hsol.continuousOn_I hsol.continuousOn_ρ)
    (newlyInfectedIndep_nonneg_on_Ici hsol hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond
      hS₀ hI₀ hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg)
    (tendsto_integral_newlyInfectedIndep hsol hS_tendsto)).2

private lemma tendsto_integral_one_sub_rho_mul_I
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ_pos : 0 < β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t))
    (hSf_pos : 0 < S_f)
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    Filter.Tendsto (fun t ↦ ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ)
      Filter.atTop (nhds (-Real.log (S_f / S₀) / β)) := by
  have hanti := hsol.antitoneOn_S hβ_pos.le hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos.le hI₀ hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg
  have hS_ge_Sf : ∀ t ∈ Set.Ici (0 : ℝ), S_f ≤ S t := fun t ht ↦
    le_of_tendsto hS_tendsto
      (Filter.eventually_ge_atTop t |>.mono fun τ hτ ↦ hanti ht (ht.trans hτ) hτ)
  have hlog : Filter.Tendsto (fun t ↦ -Real.log (S t / S₀) / β)
      Filter.atTop (nhds (-Real.log (S_f / S₀) / β)) :=
    ((Real.continuousAt_log (div_pos hSf_pos hS₀_pos).ne').tendsto.comp
      (hS_tendsto.div_const S₀)).neg.div_const β
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hSt_pos : 0 < S t := lt_of_lt_of_le hSf_pos (hS_ge_Sf t ht)
  have hrep := hsol.susceptible_eq ht
  have hdiv_eq : S t / S₀ = Real.exp (-β * ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ) := by
    rw [hrep, mul_div_cancel_left₀ _ hS₀_pos.ne']
  rw [hdiv_eq, Real.log_exp]
  calc
    -(-β * ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ) / β
        = (β / β) * ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ := by ring
    _ = ∫ ζ in (0 : ℝ)..t, (1 - ρ ζ) * I ζ := by rw [div_self hβ_pos.ne', one_mul]

/-- Integrability on `[0, ∞)` of `(1 - ρ(ζ)) * I(ζ)` when `0 < β`, `0 < S₀`, and `0 < S_f`. -/
theorem integrableOn_one_sub_rho_mul_I
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ_pos : 0 < β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t))
    (hSf_pos : 0 < S_f)
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    IntegrableOn (fun ζ ↦ (1 - ρ ζ) * I ζ) (Set.Ici 0) := by
  have hb := hsol.bounds hβ_pos.le hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_pos.le hI₀
    hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg
  exact (integrableOn_Ici_and_integral_eq_of_tendsto
    ((continuousOn_const.sub hsol.continuousOn_ρ).mul hsol.continuousOn_I)
    (fun ζ hζ ↦ mul_nonneg (sub_nonneg.mpr (hb ζ hζ).2.2.2.2.2) (hb ζ hζ).2.1.1)
    (tendsto_integral_one_sub_rho_mul_I hsol hβ_pos hr_cont hr_nonneg hd_cont hd_nonneg
      hcond hS₀_pos hI₀ hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg hSf_pos hS_tendsto)).1

/-- Logarithmic final-size identity on `[0, ∞)`:
`log (S_f / S₀) = -β * ∫ ζ in Set.Ici 0, (1 - ρ ζ) * I ζ` and
`log (S₀ / S_f) = β * ∫ ζ in Set.Ici 0, (1 - ρ ζ) * I ζ`. -/
theorem log_finalSusceptible_div_eq
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t))
    (hSf_pos : 0 < S_f)
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    Real.log (S_f / S₀) = -β * ∫ ζ in Set.Ici (0 : ℝ), (1 - ρ ζ) * I ζ ∧
    Real.log (S₀ / S_f) = β * ∫ ζ in Set.Ici (0 : ℝ), (1 - ρ ζ) * I ζ := by
  have hlog_inv : Real.log (S₀ / S_f) = -Real.log (S_f / S₀) := by
    rw [← inv_div S_f S₀, Real.log_inv]
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hS_const : ∀ t ∈ Set.Ici (0 : ℝ), S t = S₀ := by
      intro t ht
      have hloc := hsol.to_Icc t
      have hderiv0 : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt S 0 (Set.Icc 0 t) τ := fun τ hτ ↦ by
        simpa [newlyInfectedIndep_apply] using hloc.hasDeriv_S hτ
      have hconst := eq_of_hasDerivWithinAt_zero_Icc hloc.continuousOn_S hderiv0 t ⟨ht, le_rfl⟩
      rwa [hloc.S_init] at hconst
    have hSf_eq : S_f = S₀ :=
      tendsto_nhds_unique hS_tendsto (tendsto_const_nhds.congr'
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hS_const t ht).symm))
    rw [hSf_eq, div_self hS₀_pos.ne', Real.log_one]
    simp
  · have hb := hsol.bounds hβ_pos.le hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀_pos.le hI₀
      hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg
    have hint_eq := (integrableOn_Ici_and_integral_eq_of_tendsto
      ((continuousOn_const.sub hsol.continuousOn_ρ).mul hsol.continuousOn_I)
      (fun ζ hζ ↦ mul_nonneg (sub_nonneg.mpr (hb ζ hζ).2.2.2.2.2) (hb ζ hζ).2.1.1)
      (tendsto_integral_one_sub_rho_mul_I hsol hβ_pos hr_cont hr_nonneg hd_cont hd_nonneg
        hcond hS₀_pos hI₀ hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg hSf_pos hS_tendsto)).2
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hint_eq
    have h1 : Real.log (S_f / S₀) = -β * ∫ ζ in Set.Ici (0 : ℝ), (1 - ρ ζ) * I ζ := by
      rw [hint_eq, neg_mul, mul_div_cancel₀ _ hβ_pos.ne', neg_neg]
    exact ⟨h1, by rw [hlog_inv, h1, neg_mul, neg_neg]⟩

/-- Repaired integral bound accounting for initial infected `I₀ ≥ 0`:
`∫ t in Set.Ici 0, (1 - ρ t) * I t ≤ ((1 - ρ₀) / k) * (I₀ + S₀ - S_f)`. -/
theorem integral_Ici_one_sub_rho_mul_I_le
    {β S₀ I₀ R₀ D₀ ρ₀ k S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hk_pos : 0 < k)
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    (∫ t in Set.Ici (0 : ℝ), (1 - ρ t) * I t) ≤ ((1 - ρ₀) / k) * (I₀ + S₀ - S_f) := by
  have hPm_nonneg : ∀ ζ ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I ζ) :=
    fun ζ hζ ↦ hk_pos.le.trans (hPm_ge ζ hζ)
  have hb := hsol.bounds hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ hI₀ hR₀ hD₀ hρ₀
    hPm_cont hPm_nonneg
  have hanti := hsol.antitoneOn_S hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ hI₀ hR₀ hD₀
    hρ₀ hPm_cont hPm_nonneg
  have hS_ge_Sf : ∀ t ∈ Set.Ici (0 : ℝ), S_f ≤ S t := fun t ht ↦
    le_of_tendsto hS_tendsto
      (Filter.eventually_ge_atTop t |>.mono fun τ hτ ↦ hanti ht (ht.trans hτ) hτ)
  have hI_le : ∀ t ∈ Set.Ici (0 : ℝ), I t ≤ I₀ + S₀ - S_f := by
    intro t ht
    have hcons := hsol.integral_newlyInfectedIndep_eq hr_cont hd_cont ht
    rw [hR₀, hD₀, sub_zero, sub_zero,
      hsol.intervalIntegral_newlyInfectedIndep_eq ht] at hcons
    linarith [(hb t ht).2.2.1.1, (hb t ht).2.2.2.1.1, hS_ge_Sf t ht]
  let c : ℝ := (1 - ρ₀) * (I₀ + S₀ - S_f)
  have hrhs_int : IntegrableOn (fun t ↦ c * Real.exp (-k * t)) (Set.Ici 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk_pos) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul c
  have hmono : (∫ t in Set.Ici (0 : ℝ), (1 - ρ t) * I t) ≤
      ∫ t in Set.Ici (0 : ℝ), c * Real.exp (-k * t) := by
    refine integral_mono_of_nonneg ?_ hrhs_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact mul_nonneg (sub_nonneg.mpr (hb t ht).2.2.2.2.2) (hb t ht).2.1.1
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      calc
        (1 - ρ t) * I t ≤ ((1 - ρ₀) * Real.exp (-k * t)) * (I₀ + S₀ - S_f) :=
          mul_le_mul (one_sub_rho_le_exp_neg_mul hsol hρ₀.2 hPm_cont hPm_ge ht) (hI_le t ht)
            (hb t ht).2.1.1 (mul_nonneg (sub_nonneg.mpr hρ₀.2) (Real.exp_pos _).le)
        _ = c * Real.exp (-k * t) := by simp only [c]; ring
  have hexp_val : (∫ t in Set.Ici (0 : ℝ), Real.exp (-k * t)) = 1 / k := by
    rw [integral_Ici_eq_integral_Ioi (f := fun t ↦ Real.exp (-k * t)) (x := 0),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hk_pos) 0]
    simp only [mul_zero, Real.exp_zero]
    rw [div_neg, neg_div, neg_neg]
  rw [MeasureTheory.integral_const_mul, hexp_val] at hmono
  calc
    (∫ t in Set.Ici (0 : ℝ), (1 - ρ t) * I t) ≤ c * (1 / k) := hmono
    _ = ((1 - ρ₀) / k) * (I₀ + S₀ - S_f) := by simp only [c]; ring

/-- Repaired logarithmic final-size bound accounting for `I₀ ≥ 0`:
`Real.log (S₀ / S_f) ≤ (β * (1 - ρ₀) / k) * (I₀ + S₀ - S_f)`. -/
theorem log_finalSusceptible_bound_repaired
    {β S₀ I₀ R₀ D₀ ρ₀ k S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀ : 0 ≤ I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hk_pos : 0 < k)
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    Real.log (S₀ / S_f) ≤ (β * (1 - ρ₀) / k) * (I₀ + S₀ - S_f) := by
  have hSf_pos := finalSusceptible_pos hsol hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos hI₀ hR₀ hD₀ hρ₀ hPm_cont hk_pos hPm_ge hS_tendsto
  have hlog_eq := (log_finalSusceptible_div_eq hsol hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos hI₀ hR₀ hD₀ hρ₀ hPm_cont (fun ζ hζ ↦ hk_pos.le.trans (hPm_ge ζ hζ))
    hSf_pos hS_tendsto).2
  have hint_le := integral_Ici_one_sub_rho_mul_I_le hsol hβ hr_cont hr_nonneg hd_cont hd_nonneg
    hcond hS₀_pos.le hI₀ hR₀ hD₀ hρ₀ hPm_cont hk_pos hPm_ge hS_tendsto
  calc
    Real.log (S₀ / S_f) = β * ∫ ζ in Set.Ici (0 : ℝ), (1 - ρ ζ) * I ζ := hlog_eq
    _ ≤ β * (((1 - ρ₀) / k) * (I₀ + S₀ - S_f)) := mul_le_mul_of_nonneg_left hint_le hβ
    _ = (β * (1 - ρ₀) / k) * (I₀ + S₀ - S_f) := by ring

/-- Strict decrease of the asymptotic susceptible compartment (`S_f < S₀`) whenever `0 < S₀`,
`0 < I₀`, `0 < β`, and `0 ≤ ρ₀ < 1`. -/
theorem finalSusceptible_lt_init
    {β S₀ I₀ R₀ D₀ ρ₀ S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ_pos : 0 < β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀_pos : 0 < I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    S_f < S₀ := by
  have hanti := hsol.antitoneOn_S hβ_pos.le hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos.le hI₀_pos.le hR₀ hD₀ ⟨hρ₀.1, hρ₀.2.le⟩ hPm_cont hPm_nonneg
  let J := newlyInfectedIndep β S I ρ
  have hJ_cont := continuousOn_newlyInfectedIndep
    β hsol.continuousOn_S hsol.continuousOn_I hsol.continuousOn_ρ
  have hJ0_pos : 0 < J 0 := by
    simp only [J, newlyInfectedIndep_apply, hsol.S_init, hsol.I_init, hsol.ρ_init]
    exact mul_pos (mul_pos (mul_pos hβ_pos hS₀_pos) (sub_pos.mpr hρ₀.2)) hI₀_pos
  have hnhds : ∀ᶠ t in nhdsWithin 0 (Set.Ici 0), J 0 / 2 < J t :=
    (hJ_cont 0 le_rfl).eventually (Ioi_mem_nhds (half_lt_self hJ0_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnhds
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hJ_δ : ∀ t ∈ Set.Icc 0 (δ / 2), J 0 / 2 ≤ J t := fun t ht ↦
    (hδ ⟨mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, hδ_pos]), ht.1⟩).le
  have hftc := hsol.intervalIntegral_newlyInfectedIndep_eq hδ2_pos.le
  have hint_pos : 0 < ∫ τ in (0 : ℝ)..(δ / 2), J τ := by
    have hi2 : IntervalIntegrable J volume 0 (δ / 2) :=
      ((hJ_cont.mono Set.Icc_subset_Ici_self).mono
        (by rw [Set.uIcc_of_le hδ2_pos.le])).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on hδ2_pos.le intervalIntegrable_const hi2 hJ_δ
    have hconst : (∫ _ in (0 : ℝ)..(δ / 2), J 0 / 2) = (δ / 2) * (J 0 / 2) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hconst] at hm
    exact lt_of_lt_of_le (mul_pos hδ2_pos (half_pos hJ0_pos)) hm
  have hSδ_lt : S (δ / 2) < S₀ := by linarith
  have hSf_le : S_f ≤ S (δ / 2) :=
    le_of_tendsto hS_tendsto
      (Filter.eventually_ge_atTop (δ / 2) |>.mono fun t ht ↦
        hanti hδ2_pos.le (hδ2_pos.le.trans ht) ht)
  exact lt_of_le_of_lt hSf_le hSδ_lt

/-- Repaired final-size ratio inequality for nonzero initial infection (`0 < I₀`) and
incomplete initial vaccination (`0 ≤ ρ₀ < 1`): `S_f < S₀` and
`Real.log (S₀ / S_f) / (I₀ + S₀ - S_f) ≤ β * (1 - ρ₀) / k`. -/
theorem finalSize_bound_repaired
    {β S₀ I₀ R₀ D₀ ρ₀ k S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ_pos : 0 < β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀_pos : 0 < I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hk_pos : 0 < k)
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    S_f < S₀ ∧ Real.log (S₀ / S_f) / (I₀ + S₀ - S_f) ≤ β * (1 - ρ₀) / k := by
  have hSf_lt := finalSusceptible_lt_init hsol hβ_pos hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos hI₀_pos hR₀ hD₀ hρ₀ hPm_cont (fun ζ hζ ↦ hk_pos.le.trans (hPm_ge ζ hζ)) hS_tendsto
  have hlog_le := log_finalSusceptible_bound_repaired hsol hβ_pos.le hr_cont hr_nonneg hd_cont
    hd_nonneg hcond hS₀_pos hI₀_pos.le hR₀ hD₀ ⟨hρ₀.1, hρ₀.2.le⟩ hPm_cont hk_pos hPm_ge hS_tendsto
  exact ⟨hSf_lt, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Repaired final-size ratio inequality allowing full initial vaccination (`0 ≤ ρ₀ ≤ 1`):
`S_f ≤ S₀` and `Real.log (S₀ / S_f) / (I₀ + S₀ - S_f) ≤ β * (1 - ρ₀) / k`. -/
theorem finalSize_bound_repaired_le
    {β S₀ I₀ R₀ D₀ ρ₀ k S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ_pos : 0 < β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀_pos : 0 < I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hk_pos : 0 < k)
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    S_f ≤ S₀ ∧ Real.log (S₀ / S_f) / (I₀ + S₀ - S_f) ≤ β * (1 - ρ₀) / k := by
  have hanti := hsol.antitoneOn_S hβ_pos.le hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos.le hI₀_pos.le hR₀ hD₀ hρ₀ hPm_cont fun ζ hζ ↦ hk_pos.le.trans (hPm_ge ζ hζ)
  have hSf_le : S_f ≤ S₀ := le_of_tendsto hS_tendsto
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
      simpa [hsol.S_init] using hanti le_rfl ht ht)
  have hlog_le := log_finalSusceptible_bound_repaired hsol hβ_pos.le hr_cont hr_nonneg hd_cont
    hd_nonneg hcond hS₀_pos hI₀_pos.le hR₀ hD₀ hρ₀ hPm_cont hk_pos hPm_ge hS_tendsto
  exact ⟨hSf_le, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Zero-infection invariance via Grönwall's inequality: when `I₀ = 0` and `R₀ = D₀ = 0`,
`I(t) = 0` and `S(t) = S₀` for all `t ≥ 0`, so any asymptotic limit `S_f` equals `S₀`. -/
theorem finalSusceptible_eq_init_of_I_zero
    {β S₀ I₀ R₀ D₀ ρ₀ : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ : 0 ≤ β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀ : 0 ≤ S₀) (hI₀ : I₀ = 0) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ ≤ 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hPm_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ P (m I t)) :
    (∀ t ∈ Set.Ici (0 : ℝ), I t = 0 ∧ S t = S₀) ∧
    (∀ S_f : ℝ, Filter.Tendsto S Filter.atTop (nhds S_f) → S_f = S₀) := by
  have hb := hsol.bounds hβ hr_cont hr_nonneg hd_cont hd_nonneg hcond hS₀ (by rw [hI₀])
    hR₀ hD₀ hρ₀ hPm_cont hPm_nonneg
  have hJ_cont := continuousOn_newlyInfectedIndep
    β hsol.continuousOn_S hsol.continuousOn_I hsol.continuousOn_ρ
  have hI_zero : ∀ t ∈ Set.Ici (0 : ℝ), I t = 0 := by
    intro T hT
    have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hgronwall : ∀ t ∈ Set.Icc 0 T, I t ≤ 0 + (β * S₀) * ∫ ξ in (0 : ℝ)..t, I ξ := by
      intro t ht
      have ht0 : t ∈ Set.Ici (0 : ℝ) := hsub ht
      have hcons := hsol.integral_newlyInfectedIndep_eq hr_cont hd_cont ht0
      have hI_le_J : I t ≤ ∫ ξ in (0 : ℝ)..t, newlyInfectedIndep β S I ρ ξ := by
        linarith [(hb t ht0).2.2.1.1, (hb t ht0).2.2.2.1.1]
      have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 t := by rw [Set.uIcc_of_le ht.1]
      have hi1 : IntervalIntegrable (newlyInfectedIndep β S I ρ) volume 0 t :=
        ((hJ_cont.mono (hsub_t.trans hsub)).mono hsub_uIcc).intervalIntegrable
      have hi2 : IntervalIntegrable (fun ξ ↦ (β * S₀) * I ξ) volume 0 t :=
        ((continuousOn_const.mul (hsol.continuousOn_I.mono (hsub_t.trans hsub))).mono
          hsub_uIcc).intervalIntegrable
      have hm : (∫ ξ in (0 : ℝ)..t, newlyInfectedIndep β S I ρ ξ) ≤
          ∫ ξ in (0 : ℝ)..t, (β * S₀) * I ξ := by
        refine intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun ξ hξ ↦ ?_
        rcases hb ξ (hsub (hsub_t hξ)) with ⟨⟨_, hSξ_le⟩, ⟨hIξ, _⟩, _, _, ⟨_, hρξ1⟩⟩
        rw [hI₀, add_zero] at hSξ_le
        rw [newlyInfectedIndep_apply]
        have h2 : β * S ξ * (1 - ρ ξ) ≤ β * S₀ :=
          calc
            β * S ξ * (1 - ρ ξ) ≤ (β * S₀) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hSξ_le hβ) (by linarith)
                (sub_nonneg.mpr hρξ1) (mul_nonneg hβ hS₀)
            _ = β * S₀ := mul_one _
        exact mul_le_mul_of_nonneg_right h2 hIξ
      rw [intervalIntegral.integral_const_mul] at hm
      linarith
    have hle0 := TauCeti.le_mul_exp_of_le_add_mul_integral
      (hsol.continuousOn_I.mono hsub) (mul_nonneg hβ hS₀) hgronwall T ⟨hT, le_rfl⟩
    simp only [zero_mul] at hle0
    exact le_antisymm hle0 (hb T hT).2.1.1
  have hS_eq : ∀ t ∈ Set.Ici (0 : ℝ), S t = S₀ := by
    intro T hT
    have hloc := hsol.to_Icc T
    have hderiv0 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt S 0 (Set.Icc 0 T) t := fun t ht ↦ by
      have hIt : I t = 0 := hI_zero t (Set.Icc_subset_Ici_self ht)
      simpa [newlyInfectedIndep_apply, hIt] using hloc.hasDeriv_S ht
    have hconst := eq_of_hasDerivWithinAt_zero_Icc hloc.continuousOn_S hderiv0 T ⟨hT, le_rfl⟩
    rwa [hloc.S_init] at hconst
  refine ⟨fun t ht ↦ ⟨hI_zero t ht, hS_eq t ht⟩, fun S_f hS_tendsto ↦ ?_⟩
  exact tendsto_nhds_unique hS_tendsto (tendsto_const_nhds.congr'
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hS_eq t ht).symm))

end FinalSizeBoundsSection

end Papers.arxiv_2404_00365
