module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.Defs
public import Papers.arxiv_2405_02625.Equilibrium
public import Papers.arxiv_2405_02625.ThermalEquilibrium
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.MeasureTheory.Covering.DensityTheorem
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Zero-Temperature Convergence and Qualitative Tail Bounds for `μ_θ`

Formalizes Section 3, Lemma 3.6 (`\label{lem:convergence}`) and Remark 3.7 (`\label{rem:qual}`)
of Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`):
- **Lemma 3.6 (`\label{lem:convergence}`)**: assuming `ent[μ_V] < ∞`, along any sequence `θ_n → ∞`:
  1. `μ_{θ_n} → μ_V` weakly in `ProbabilityMeasure (Space d)` (`tendsto_thermalEquilibriumMeasure`)
     via `Γ`-convergence of `ℰ_{θ_n}` to `ℰ_V`, uniform KL tightness, and Prokhorov compactness;
  2. `ent[μ_{θ_n}] → ent[μ_V]` (`tendsto_boltzmannEntropy_thermal`) and the densities `μ_{θ_n}`
     converge to `μ_V` in `L^1(ℝ^d)` (`tendsto_thermalDensity_L1`) via Pinsker's inequality
     (`TauCeti.etvDist_sq_le_two_mul_klDiv`) against exponentially tilted approximations `μ_V^ε`;
  3. the potential fields `h^{μ_{θ_n}}` converge uniformly (`L^∞`) to `h^{μ_V}`
     (`tendsto_potentialField_thermal_uniform`);
  4. the microscopic ball averages `⨍_{B(x, δ_n)} |μ_{θ_n}(s) - μ_V(x)| ds` converge to `0` in
     Lebesgue measure (`tendsto_measure_ball_average_gt`) and almost everywhere whenever
     `∑_n ‖μ_{θ_n} - μ_V‖_{L^1} < ∞` (`ae_tendsto_ball_average_of_summable`), via the
     Hardy–Littlewood maximal inequality (`TauCeti.measure_lt_maximalFunction_le`) and Lebesgue
     differentiation (`IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub`).
- **Remark 3.7 (`\label{rem:qual}`)**: asymptotic `-θ_n⁻¹ log L_{θ_n} → 2 c_∞`
  (`tendsto_neg_log_thermalNormalization`) and uniform Gibbs upper envelope
  `μ_{θ'}(x) ≤ exp(-θ' (2 h^{μ_V}(x) + V(x) - 2 c_θ))` with `c_θ → c_∞`
  (`thermalDensity_le_exp_bound`).

## Main declarations

- `Papers.«arxiv-2405.02625».tendsto_thermalEquilibriumMeasure`: weak convergence `μ_{θ_n} → μ_V`.
- `Papers.«arxiv-2405.02625».tendsto_boltzmannEntropy_thermal`: entropy convergence.
- `Papers.«arxiv-2405.02625».tendsto_thermalDensity_L1`: `L^1` convergence of densities.
- `Papers.«arxiv-2405.02625».tendsto_potentialField_thermal_uniform`: uniform convergence of
  `h^{μ_θ}`.
- `Papers.«arxiv-2405.02625».tendsto_measure_ball_average_gt`: convergence in measure of microscopic
  ball averages.
- `Papers.«arxiv-2405.02625».ae_tendsto_ball_average_of_summable`: a.e. convergence of microscopic
  ball averages along `L^1`-summable sequences.
- `Papers.«arxiv-2405.02625».tendsto_neg_log_thermalNormalization`: `-θ_n⁻¹ log L_{θ_n} → 2 c_∞`.
- `Papers.«arxiv-2405.02625».thermalDensity_le_exp_bound`: quantitative exponential tail bound.

## Source correspondence

- `main.tex` (`arXiv:2405.02625`, Section 3):
  - Lemma 3.6 (`\label{lem:convergence}`, `\label{eq:microconv}`, `\label{eq:convent}`):
    `tendsto_thermalEquilibriumMeasure`, `tendsto_boltzmannEntropy_thermal`,
    `tendsto_thermalDensity_L1`, `tendsto_potentialField_thermal_uniform`,
    `tendsto_measure_ball_average_gt`, `ae_tendsto_ball_average_of_summable`.
  - Remark 3.7 (`\label{rem:qual}`, `\label{eq:limLtheta}`):
    `tendsto_neg_log_thermalNormalization`, `thermalDensity_le_exp_bound`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-! ### Helper properties of `boltzmannEntropy` and finite-entropy equilibrium measures -/

section EntropyHelpers

variable {d : ℕ}

/-- Definitional formula for `thermalDensity`. -/
theorem thermalDensity_def {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) :
    thermalDensity hg hV hθ x =
      (thermalNormalization hg hV hθ)⁻¹ *
        Real.exp (-θ * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ) x + V x)) :=
  thermal_euler_lagrange hg hV hθ x

/-- Measurability of `thermalDensity`. -/
theorem measurable_thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Measurable (thermalDensity hg hV hθ) := by
  have hpot : Measurable (potentialField g (thermalEquilibriumMeasure hg hV hθ)) := by
    have hcont : Continuous (potentialField g (thermalEquilibriumMeasure hg hV hθ)) := by
      refine continuous_of_dominated (bound := fun _ ↦ g 0)
        (fun x ↦ (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ ?_) (integrable_const (g 0))
        (ae_of_all _ fun y ↦ hg.continuous.comp (continuous_id.sub continuous_const))
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _
    exact hcont.measurable
  have hfn : thermalDensity hg hV hθ = fun x ↦
      (thermalNormalization hg hV hθ)⁻¹ *
        Real.exp (-θ * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ) x + V x)) :=
    funext (thermal_euler_lagrange hg hV hθ)
  rw [hfn]
  exact measurable_const.mul ((measurable_const.mul ((measurable_const.mul hpot).add
    hV.lsc.measurable)).exp)

/-- Lebesgue integrability of `thermalDensity`. -/
theorem integrable_thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Integrable (thermalDensity hg hV hθ) volume := by
  have hmeas := measurable_thermalDensity hg hV hθ
  have hwith := thermalEquilibriumMeasure_eq_withDensity hg hV hθ
  have hfin : (∫⁻ x : Space d, ENNReal.ofReal (thermalDensity hg hV hθ x)) < ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hwith]
    exact measure_lt_top (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) Set.univ
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnorm : (fun x : Space d ↦ ‖thermalDensity hg hV hθ x‖ₑ) =
      fun x ↦ ENNReal.ofReal (thermalDensity hg hV hθ x) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (thermalDensity_pos hg hV hθ x)]
  rwa [hasFiniteIntegral_iff_eNorm, hnorm]

/-- Total integral `∫ thermalDensity = 1`. -/
theorem integral_thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    ∫ x : Space d, thermalDensity hg hV hθ x ∂volume = 1 := by
  have hwith := thermalEquilibriumMeasure_eq_withDensity hg hV hθ
  have h1 : ((thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) Set.univ).toReal = 1 :=
    probReal_univ
  rw [hwith, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ (thermalDensity_pos hg hV hθ x).le)
      (measurable_thermalDensity hg hV hθ).aestronglyMeasurable] at h1
  exact h1

/-- Lebesgue density `dμ_V/dx` of the equilibrium measure when `boltzmannEntropy μ_V < ⊤`. -/
def equilibriumDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) (x : Space d) : ℝ :=
  ((equilibriumMeasure hg hV : Measure (Space d)).rnDeriv volume x).toReal

lemma boltzmannEntropy_lt_top_iff (μ : Measure (Space d)) :
    boltzmannEntropy μ < ⊤ ↔
      μ ≪ volume ∧
        Integrable
          (fun x : Space d ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
          volume := by
  classical
  rw [boltzmannEntropy_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun h' ↦ absurd h' h⟩

lemma boltzmannEntropy_eq_integral_of_lt_top {μ : Measure (Space d)}
    (h : boltzmannEntropy μ < ⊤) :
    boltzmannEntropy μ =
      ((∫ x : Space d,
        (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) : ℝ) := by
  classical
  obtain ⟨hac, hint⟩ := (boltzmannEntropy_lt_top_iff μ).mp h
  rw [boltzmannEntropy_def]
  simp [hac, hint]

/-- Measurability of `equilibriumDensity hg hV`. -/
theorem measurable_equilibriumDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) :
    Measurable (equilibriumDensity hg hV) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Nonnegativity of `equilibriumDensity hg hV`. -/
theorem equilibriumDensity_nonneg {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) (x : Space d) :
    0 ≤ equilibriumDensity hg hV x :=
  ENNReal.toReal_nonneg

/-- Lebesgue integrability of `equilibriumDensity hg hV`. -/
theorem integrable_equilibriumDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) :
    Integrable (equilibriumDensity hg hV) volume :=
  Measure.integrable_toReal_rnDeriv

lemma equilibriumMeasure_eq_withDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤) :
    (equilibriumMeasure hg hV : Measure (Space d)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumDensity hg hV x) := by
  obtain ⟨hac, _⟩ := (boltzmannEntropy_lt_top_iff _).mp hent
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ volume hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top (equilibriumMeasure hg hV : Measure (Space d)) volume] with
    x hx
  dsimp only [equilibriumDensity]
  rw [ENNReal.ofReal_toReal hx.ne]

lemma integral_equilibriumDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤) :
    ∫ x : Space d, equilibriumDensity hg hV x ∂volume = 1 := by
  have hmeas := equilibriumMeasure_eq_withDensity hg hV hent
  have h1 : ((equilibriumMeasure hg hV : Measure (Space d)) Set.univ).toReal = 1 := probReal_univ
  rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (equilibriumDensity_nonneg hg hV))
      (measurable_equilibriumDensity hg hV).aestronglyMeasurable] at h1
  exact h1

lemma boltzmannEntropy_thermalEquilibriumMeasure_le {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤) :
    boltzmannEntropy (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) ≤
      boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) := by
  have hθpos : 0 < θ := lt_trans hV.alpha_pos hθ
  set μV := equilibriumMeasure hg hV
  set μθ := thermalEquilibriumMeasure hg hV hθ
  have hminV := isMin_meanFieldEnergy_equilibriumMeasure hg hV
    (thermalEquilibriumMeasure_integrable_potential hg hV hθ)
  have hminθ := thermalEquilibriumMeasure_isMin hg hV hθ μV
    (integrable_potential_equilibriumMeasure hg hV)
  rw [thermalEnergy_def, thermalEnergy_def] at hminθ
  rw [boltzmannEntropy_eq_integral_of_lt_top hent, ← EReal.coe_mul, ← EReal.coe_add] at hminθ
  have hnot_top : boltzmannEntropy (μθ : Measure (Space d)) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos), EReal.coe_add_top] at hminθ
    exact not_le_of_gt (EReal.coe_lt_top _) hminθ
  have hlt_top : boltzmannEntropy (μθ : Measure (Space d)) < ⊤ := lt_top_iff_ne_top.mpr hnot_top
  rw [boltzmannEntropy_eq_integral_of_lt_top hent, boltzmannEntropy_eq_integral_of_lt_top hlt_top]
  rw [boltzmannEntropy_eq_integral_of_lt_top hlt_top, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hminθ
  rw [EReal.coe_le_coe_iff]
  have hmul : θ⁻¹ * (∫ x : Space d, ((μθ : Measure (Space d)).rnDeriv volume x).toReal *
      Real.log ((μθ : Measure (Space d)).rnDeriv volume x).toReal) ≤
      θ⁻¹ * (∫ x : Space d, ((μV : Measure (Space d)).rnDeriv volume x).toReal *
      Real.log ((μV : Measure (Space d)).rnDeriv volume x).toReal) := by
    linarith
  exact le_of_mul_le_mul_left hmul (inv_pos.mpr hθpos)

lemma l1_diff_le_two_mul_etvDist {f₁ f₂ : Space d → ℝ}
    (hf₁_meas : Measurable f₁) (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₁_int : Integrable f₁ volume)
    (hf₂_meas : Measurable f₂) (hf₂_nn : ∀ x, 0 ≤ f₂ x) (hf₂_int : Integrable f₂ volume) :
    ∫ x : Space d, |f₁ x - f₂ x| ∂volume ≤
      2 * (etvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  set μ₁ : Measure (Space d) := volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  set μ₂ : Measure (Space d) := volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)
  have hfin₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₁_int (ae_of_all _ hf₁_nn)]
    exact ENNReal.ofReal_lt_top
  have hfin₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₂_int (ae_of_all _ hf₂_nn)]
    exact ENNReal.ofReal_lt_top
  set A : Set (Space d) := {x : Space d | f₂ x ≤ f₁ x}
  have hA : MeasurableSet A := measurableSet_le hf₂_meas hf₁_meas
  have hsplit : ∫ x : Space d, |f₁ x - f₂ x| ∂volume =
      (∫ x in A, |f₁ x - f₂ x| ∂volume) + ∫ x in Aᶜ, |f₁ x - f₂ x| ∂volume :=
    (integral_add_compl hA (hf₁_int.sub hf₂_int).abs).symm
  have hA_eq : ∫ x in A, |f₁ x - f₂ x| ∂volume = μ₁.real A - μ₂.real A := by
    have hcongr : Set.EqOn (fun x ↦ |f₁ x - f₂ x|) (fun x ↦ f₁ x - f₂ x) A := fun x hx ↦
      abs_of_nonneg (sub_nonneg.mpr hx)
    rw [setIntegral_congr_fun hA hcongr, integral_sub hf₁_int.integrableOn hf₂_int.integrableOn]
    congr 1
    · rw [measureReal_def, withDensity_apply _ hA,
        ← ofReal_integral_eq_lintegral_ofReal hf₁_int.integrableOn (ae_of_all _ hf₁_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ hf₁_nn x)]
    · rw [measureReal_def, withDensity_apply _ hA,
        ← ofReal_integral_eq_lintegral_ofReal hf₂_int.integrableOn (ae_of_all _ hf₂_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ hf₂_nn x)]
  have hAc_eq : ∫ x in Aᶜ, |f₁ x - f₂ x| ∂volume = μ₂.real Aᶜ - μ₁.real Aᶜ := by
    have hcongr : Set.EqOn (fun x ↦ |f₁ x - f₂ x|) (fun x ↦ f₂ x - f₁ x) Aᶜ := by
      intro x hx
      have hx' : f₁ x < f₂ x := not_le.mp hx
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx'.le)]
    rw [setIntegral_congr_fun hA.compl hcongr,
      integral_sub hf₂_int.integrableOn hf₁_int.integrableOn]
    congr 1
    · rw [measureReal_def, withDensity_apply _ hA.compl,
        ← ofReal_integral_eq_lintegral_ofReal hf₂_int.integrableOn (ae_of_all _ hf₂_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg hA.compl fun x _ ↦ hf₂_nn x)]
    · rw [measureReal_def, withDensity_apply _ hA.compl,
        ← ofReal_integral_eq_lintegral_ofReal hf₁_int.integrableOn (ae_of_all _ hf₁_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg hA.compl fun x _ ↦ hf₁_nn x)]
  have h1 : μ₁.real A - μ₂.real A ≤ (etvDist μ₁ μ₂).toReal := by
    have hsub : μ₁ A - μ₂ A ≤ etvDist μ₁ μ₂ := by
      rw [etvDist_eq_iSup_sub_add_iSup_sub]
      refine le_trans ?_ le_self_add
      exact le_iSup₂_of_le A hA le_rfl
    by_cases hle : μ₂ A ≤ μ₁ A
    · have hto := ENNReal.toReal_mono (etvDist_ne_top μ₁ μ₂) hsub
      rwa [ENNReal.toReal_sub_of_le hle (measure_ne_top μ₁ A)] at hto
    · push Not at hle
      have hnonpos : μ₁.real A - μ₂.real A ≤ 0 :=
        sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top μ₂ A) hle.le)
      exact hnonpos.trans ENNReal.toReal_nonneg
  have h2 : μ₂.real Aᶜ - μ₁.real Aᶜ ≤ (etvDist μ₁ μ₂).toReal := by
    have hsub : μ₂ Aᶜ - μ₁ Aᶜ ≤ etvDist μ₁ μ₂ := by
      rw [etvDist_eq_iSup_sub_add_iSup_sub]
      refine le_trans ?_ le_add_self
      exact le_iSup₂_of_le Aᶜ hA.compl le_rfl
    by_cases hle : μ₁ Aᶜ ≤ μ₂ Aᶜ
    · have hto := ENNReal.toReal_mono (etvDist_ne_top μ₁ μ₂) hsub
      rwa [ENNReal.toReal_sub_of_le hle (measure_ne_top μ₂ Aᶜ)] at hto
    · push Not at hle
      have hnonpos : μ₂.real Aᶜ - μ₁.real Aᶜ ≤ 0 :=
        sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top μ₁ Aᶜ) hle.le)
      exact hnonpos.trans ENNReal.toReal_nonneg
  linarith

end EntropyHelpers

/-! ### Step 1 of Lemma 3.6: Weak convergence `μ_{θ_n} → μ_V` -/

section WeakConvergence

variable {d : ℕ}

private def prodProbSeq (μ : ProbabilityMeasure (Space d)) :
    ProbabilityMeasure (Space d × Space d) :=
  ⟨(μ : Measure (Space d)).prod (μ : Measure (Space d)), inferInstance⟩

private lemma tendsto_prodProbSeq {μs : ℕ → ProbabilityMeasure (Space d)}
    {μ : ProbabilityMeasure (Space d)} (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ prodProbSeq (μs n)) atTop (𝓝 (prodProbSeq μ)) := by
  have hchar1 : ∀ u : Space d,
      Tendsto (fun n ↦ charFun (μs n : Measure (Space d)) u) atTop
        (𝓝 (charFun (μ : Measure (Space d)) u)) := by
    intro u
    let phi : Space d →ᵇ ℂ :=
      ⟨⟨fun x ↦ Complex.exp (⟪x, u⟫ * Complex.I), by fun_prop⟩,
        ⟨2, fun x y ↦ by
          have hx : ‖Complex.exp (⟪x, u⟫ * Complex.I)‖ = 1 := by simp [mul_comm]
          have hy : ‖Complex.exp (⟪y, u⟫ * Complex.I)‖ = 1 := by simp [mul_comm]
          calc dist (Complex.exp (⟪x, u⟫ * Complex.I)) (Complex.exp (⟪y, u⟫ * Complex.I))
              ≤ ‖Complex.exp (⟪x, u⟫ * Complex.I)‖ + ‖Complex.exp (⟪y, u⟫ * Complex.I)‖ :=
                dist_le_norm_add_norm _ _
            _ = 2 := by linarith⟩⟩
    simpa [charFun_apply, phi] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h phi
  have hlp : Tendsto (fun n ↦ (prodProbSeq (μs n)).map (WithLp.toLp 2)) atTop
      (𝓝 ((prodProbSeq μ).map (WithLp.toLp 2))) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    change Tendsto
      (fun n ↦ charFun (((μs n : Measure (Space d)).prod (μs n)).map (WithLp.toLp 2)) t)
      atTop (𝓝 (charFun (((μ : Measure (Space d)).prod μ).map (WithLp.toLp 2)) t))
    simp only [charFun_prod]
    exact (hchar1 (WithLp.ofLp t).1).mul (hchar1 (WithLp.ofLp t).2)
  have hcont_ofLp : Continuous (WithLp.ofLp : WithLp 2 (Space d × Space d) → Space d × Space d) :=
    by fun_prop
  have hcont_toLp : Continuous (WithLp.toLp 2 : Space d × Space d → WithLp 2 (Space d × Space d)) :=
    by fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlp hcont_ofLp
  have hid : ∀ ν : ProbabilityMeasure (Space d),
      ((prodProbSeq ν).map (WithLp.toLp 2)).map WithLp.ofLp = prodProbSeq ν := by
    intro ν
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hcont_ofLp.measurable hcont_toLp.measurable]
    have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : Space d × Space d → Space d × Space d) = id :=
      rfl
    rw [hcomp, Measure.map_id]
  simpa only [hid] using hmap

private lemma tendsto_interactionEnergy_seq {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    {μs : ℕ → ProbabilityMeasure (Space d)} {μ : ProbabilityMeasure (Space d)}
    (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ interactionEnergy g (μs n)) atTop (𝓝 (interactionEnergy g μ)) := by
  let G : Space d × Space d →ᵇ ℝ :=
    ⟨⟨fun p ↦ g (p.1 - p.2), hg.continuous.comp (continuous_fst.sub continuous_snd)⟩,
      ⟨2 * g 0, fun p q ↦ by
        have hp0 : 0 ≤ g (p.1 - p.2) := hg.nonneg _
        have hq0 : 0 ≤ g (q.1 - q.2) := hg.nonneg _
        have hp1 : g (p.1 - p.2) ≤ g 0 := hg.le_zero _
        have hq1 : g (q.1 - q.2) ≤ g 0 := hg.le_zero _
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith⟩⟩
  simpa [interactionEnergy_def, prodProbSeq, G] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_prodProbSeq h)) G

lemma meanFieldEnergy_le_liminf_thermalEnergy {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {θ : ℕ → ℝ} (hθ_ge : ∀ n, α₀ ≤ θ n) (hθ_top : Tendsto θ atTop atTop)
    {μs : ℕ → ProbabilityMeasure (Space d)}
    (hV_int_n : ∀ n, Integrable V (μs n : Measure (Space d)))
    {μ : ProbabilityMeasure (Space d)} (hμs_tend : Tendsto μs atTop (𝓝 μ))
    {C₁ : ℝ} (hE_bdd : ∀ n, thermalEnergy g V (θ n) (μs n : Measure (Space d)) ≤ (C₁ : EReal)) :
    Integrable V (μ : Measure (Space d)) ∧
      meanFieldEnergy g V (μ : Measure (Space d)) ≤
        liminf (fun n ↦ (thermalEnergy g V (θ n) (μs n : Measure (Space d))).toReal) atTop := by
  set π₀ : Measure (Space d) := refExpMeasure V α₀
  have _ : IsFiniteMeasure π₀ := isFiniteMeasure_refExpMeasure hV
  have hV_enn_lsc : LowerSemicontinuous fun x : Space d ↦ ENNReal.ofReal (V x) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    rcases eq_top_or_lt_top c with rfl | hc
    · simp
    · have heq : (fun x : Space d ↦ ENNReal.ofReal (V x)) ⁻¹' Set.Ioi c =
          V ⁻¹' Set.Ioi c.toReal := by
        ext x
        simp [ENNReal.lt_ofReal_iff_toReal_lt hc.ne]
      rw [heq]
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hV.lsc) c.toReal
  have hliminf_enn := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hV_enn_lsc hμs_tend
  have h_enn_eq : ∀ n, ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μs n : Measure (Space d)) =
      ENNReal.ofReal (∫ x : Space d, V x ∂(μs n : Measure (Space d))) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hV_int_n n) (ae_of_all _ hV.nonneg)).symm
  have hE_real_eq : ∀ n,
      (thermalEnergy g V (θ n) (μs n : Measure (Space d))).toReal =
        interactionEnergy g (μs n : Measure (Space d)) +
          (1 - α₀ / θ n) * ∫ x, V x ∂(μs n : Measure (Space d)) -
          (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) +
          (θ n)⁻¹ * (klDiv (μs n : Measure (Space d)) π₀).toReal := by
    intro n
    have hθpos : 0 < θ n := lt_of_lt_of_le hV.alpha_pos (hθ_ge n)
    have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθ_ge n) (μs n) (hV_int_n n)
    have hkl_ne : klDiv (μs n : Measure (Space d)) π₀ ≠ ⊤ := by
      intro htop
      have h0 := hE_bdd n
      rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
        EReal.coe_add_top] at h0
      exact not_le_of_gt (EReal.coe_lt_top C₁) h0
    rw [hkl, ← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rfl
  have hV_upper : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * ∫ x : Space d, V x ∂(μs n : Measure (Space d)) ≤
        C₁ + 1 + max 1 α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
    have hev_θ : ∀ᶠ n in atTop, 2 * α₀ ≤ θ n ∧ 1 ≤ θ n :=
      (hθ_top.eventually_ge_atTop (2 * α₀)).and (hθ_top.eventually_ge_atTop 1)
    filter_upwards [hev_θ] with n ⟨h2α, h1⟩
    have hθpos : 0 < θ n := lt_of_lt_of_le zero_lt_one h1
    have hhalf : (1 / 2 : ℝ) ≤ 1 - α₀ / θ n := by
      have hdiv : α₀ / θ n ≤ 1 / 2 := by
        rw [div_le_iff₀ hθpos]
        linarith
      linarith
    have hVnn : 0 ≤ ∫ x : Space d, V x ∂(μs n : Measure (Space d)) :=
      integral_nonneg hV.nonneg
    have hE_le : (thermalEnergy g V (θ n) (μs n : Measure (Space d))).toReal ≤ C₁ := by
      have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθ_ge n) (μs n) (hV_int_n n)
      have hkl_ne : klDiv (μs n : Measure (Space d)) π₀ ≠ ⊤ := by
        intro htop
        have h0 := hE_bdd n
        rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
          EReal.coe_add_top] at h0
        exact not_le_of_gt (EReal.coe_lt_top C₁) h0
      have h0 := hE_bdd n
      conv_rhs at hkl =>
        rw [← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add]
      rw [hkl] at h0 ⊢
      rw [EReal.toReal_coe]
      exact EReal.coe_le_coe_iff.mp h0
    rw [hE_real_eq n] at hE_le
    have hinter := interactionEnergy_nonneg hg (μs n : Measure (Space d))
    have hkl_nn : 0 ≤ (θ n)⁻¹ * (klDiv (μs n : Measure (Space d)) π₀).toReal :=
      mul_nonneg (inv_nonneg.mpr hθpos.le) ENNReal.toReal_nonneg
    have hinv_le :
        (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ max 1 α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      have hinv1 : (θ n)⁻¹ ≤ max 1 α₀⁻¹ := (inv_le_one_of_one_le₀ h1).trans (le_max_left _ _)
      have hmax_nn : 0 ≤ max 1 α₀⁻¹ := zero_le_one.trans (le_max_left _ _)
      nlinarith [inv_nonneg.mpr hθpos.le, mul_le_mul_of_nonneg_right hinv1 hpi_nn]
    nlinarith
  set M_V : ℝ := 2 * (C₁ + 1 + max 1 α₀⁻¹ * ((π₀ Set.univ).toReal + 1))
  have hM_V_pos : 0 < M_V := by
    have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
    have hC₁_nn : 0 < C₁ + 1 + max 1 α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
      have h0 := hE_bdd 0
      have hθ0 : 0 < θ 0 := lt_of_lt_of_le hV.alpha_pos (hθ_ge 0)
      have hkl0 := thermalEnergy_eq_klDiv (g := g) hV (hθ_ge 0) (μs 0) (hV_int_n 0)
      have hkl0_ne : klDiv (μs 0 : Measure (Space d)) π₀ ≠ ⊤ := by
        intro htop
        rw [hkl0, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθ0),
          EReal.coe_add_top] at h0
        exact not_le_of_gt (EReal.coe_lt_top C₁) h0
      rw [hkl0, ← ENNReal.ofReal_toReal hkl0_ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h0
      have hinter0 := interactionEnergy_nonneg hg (μs 0 : Measure (Space d))
      have hV0 : 0 ≤ ∫ x, V x ∂(μs 0 : Measure (Space d)) := integral_nonneg hV.nonneg
      have h1a : 0 ≤ 1 - α₀ / θ 0 := sub_nonneg.mpr ((div_le_one hθ0).mpr (hθ_ge 0))
      have hkl0_nn : 0 ≤ (θ 0)⁻¹ * (klDiv (μs 0 : Measure (Space d)) π₀).toReal :=
        mul_nonneg (inv_nonneg.mpr hθ0.le) ENNReal.toReal_nonneg
      have hinv0 :
          (θ 0)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ max 1 α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
        have hinv_le0 : (θ 0)⁻¹ ≤ max 1 α₀⁻¹ :=
          (inv_anti₀ hV.alpha_pos (hθ_ge 0)).trans (le_max_right _ _)
        nlinarith [inv_nonneg.mpr hθ0.le, inv_nonneg.mpr hV.alpha_pos.le,
          mul_le_mul_of_nonneg_right hinv_le0 hpi_nn]
      have hprod0 : 0 ≤ (1 - α₀ / θ 0) * ∫ x, V x ∂(μs 0 : Measure (Space d)) :=
        mul_nonneg h1a hV0
      change interactionEnergy g (μs 0 : Measure (Space d)) +
        (1 - α₀ / θ 0) * ∫ x, V x ∂(μs 0 : Measure (Space d)) -
        (θ 0)⁻¹ * ((π₀ Set.univ).toReal - 1) +
        (θ 0)⁻¹ * (klDiv (μs 0 : Measure (Space d)) π₀).toReal ≤ C₁ at h0
      linarith
    dsimp only [M_V]
    linarith
  have h_enn_le : ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μ : Measure (Space d)) ≤
      ENNReal.ofReal M_V := by
    refine le_trans hliminf_enn (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨n, hn, hbn⟩ := (hV_upper.and hb).exists
    rw [h_enn_eq n] at hbn
    exact hbn.trans (ENNReal.ofReal_le_ofReal (by dsimp only [M_V]; linarith))
  have hV_int_μ : Integrable V (μ : Measure (Space d)) := by
    refine ⟨hV.lsc.measurable.aestronglyMeasurable, ?_⟩
    have hnorm_eq : (fun x : Space d ↦ ‖V x‖ₑ) = fun x ↦ ENNReal.ofReal (V x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV.nonneg x)]
    rw [hasFiniteIntegral_iff_eNorm, hnorm_eq]
    exact lt_of_le_of_lt h_enn_le ENNReal.ofReal_lt_top
  refine ⟨hV_int_μ, ?_⟩
  have hμ_enn : ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μ : Measure (Space d)) =
      ENNReal.ofReal (∫ x : Space d, V x ∂(μ : Measure (Space d))) :=
    (ofReal_integral_eq_lintegral_ofReal hV_int_μ (ae_of_all _ hV.nonneg)).symm
  rw [hμ_enn] at hliminf_enn
  have hinter_tend := tendsto_interactionEnergy_seq hg hμs_tend
  have hbdd_E : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ (thermalEnergy g V (θ n) (μs n : Measure (Space d))).toReal) := by
    refine ⟨-((π₀ Set.univ).toReal + 1) * α₀⁻¹, eventually_map.mpr ?_⟩
    filter_upwards with n
    have hθpos : 0 < θ n := lt_of_lt_of_le hV.alpha_pos (hθ_ge n)
    rw [hE_real_eq n]
    have hinter := interactionEnergy_nonneg hg (μs n : Measure (Space d))
    have hVnn : 0 ≤ ∫ x, V x ∂(μs n : Measure (Space d)) := integral_nonneg hV.nonneg
    have h1a : 0 ≤ 1 - α₀ / θ n := sub_nonneg.mpr ((div_le_one hθpos).mpr (hθ_ge n))
    have hkl : 0 ≤ (θ n)⁻¹ * (klDiv (μs n : Measure (Space d)) π₀).toReal :=
      mul_nonneg (inv_nonneg.mpr hθpos.le) ENNReal.toReal_nonneg
    have hinv : (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ ((π₀ Set.univ).toReal + 1) * α₀⁻¹ := by
      have hinv_le : (θ n)⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθ_ge n)
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      nlinarith [inv_nonneg.mpr hθpos.le, inv_nonneg.mpr hV.alpha_pos.le,
        mul_le_mul_of_nonneg_right hinv_le hpi_nn]
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hV_scale : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * ∫ x : Space d, V x ∂(μ : Measure (Space d)) ≤
        liminf (fun n ↦ (1 - δ) * ∫ x : Space d, V x ∂(μs n : Measure (Space d))) atTop := by
    intro δ hδ hδ1
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have hbdd_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d))) := by
      refine ⟨(1 - δ) * M_V, eventually_map.mpr (hV_upper.mono fun n hn ↦ ?_)⟩
      have hVn : ∫ x, V x ∂(μs n : Measure (Space d)) ≤ M_V := by dsimp only [M_V]; linarith
      exact mul_le_mul_of_nonneg_left hVn h1δ_pos.le
    refine le_of_forall_lt fun b hb ↦ ?_
    by_cases hb0 : b < 0
    · exact hb0.trans_le (le_liminf_of_le hbdd_hi.isCoboundedUnder_ge
        (Eventually.of_forall fun n ↦ mul_nonneg h1δ_pos.le (integral_nonneg hV.nonneg)))
    · push Not at hb0
      set c : ℝ := (b + (1 - δ) * ∫ x, V x ∂(μ : Measure (Space d))) / 2
      have hbc : b < c := by dsimp only [c]; linarith
      have hc_lt : c < (1 - δ) * ∫ x, V x ∂(μ : Measure (Space d)) := by dsimp only [c]; linarith
      have hc_nn : 0 ≤ c := by linarith
      have hlt_enn : ENNReal.ofReal (c / (1 - δ)) <
          ENNReal.ofReal (∫ x, V x ∂(μ : Measure (Space d))) := by
        refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hc_nn h1δ_pos.le)).mpr ?_
        rw [div_lt_iff₀ h1δ_pos]
        linarith
      have hliminf_enn' : ENNReal.ofReal (∫ x, V x ∂(μ : Measure (Space d))) ≤
          liminf (fun i ↦ ENNReal.ofReal (∫ x, V x ∂(μs i : Measure (Space d)))) atTop := by
        simpa only [h_enn_eq] using hliminf_enn
      have hev_gt : ∀ᶠ n in atTop,
          ENNReal.ofReal (c / (1 - δ)) < ENNReal.ofReal (∫ x, V x ∂(μs n : Measure (Space d))) :=
        eventually_lt_of_lt_liminf (hlt_enn.trans_le hliminf_enn')
      have hev_le : ∀ᶠ n in atTop, c ≤ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) := by
        filter_upwards [hev_gt] with n hngt
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hc_nn h1δ_pos.le),
          div_lt_iff₀ h1δ_pos] at hngt
        linarith
      exact lt_of_lt_of_le hbc (le_liminf_of_le hbdd_hi.isCoboundedUnder_ge hev_le)
  set δ : ℝ := min (1 / 2) (ε / (∫ x, V x ∂(μ : Measure (Space d)) + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by
    linarith [integral_nonneg (f := V) (μ := (μ : Measure (Space d))) hV.nonneg]))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_mul : δ * ∫ x, V x ∂(μ : Measure (Space d)) ≤ ε := by
    have hVnn : 0 ≤ ∫ x, V x ∂(μ : Measure (Space d)) := integral_nonneg hV.nonneg
    calc δ * ∫ x, V x ∂(μ : Measure (Space d))
        ≤ (ε / (∫ x, V x ∂(μ : Measure (Space d)) + 1)) *
            (∫ x, V x ∂(μ : Measure (Space d)) + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε := div_mul_cancel₀ _ (by linarith)
  have hev_cmp : ∀ᶠ n in atTop,
      interactionEnergy g (μs n : Measure (Space d)) +
        (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) -
        (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤
      (thermalEnergy g V (θ n) (μs n : Measure (Space d))).toReal := by
    have hev_θ := hθ_top.eventually_ge_atTop (α₀ / δ)
    filter_upwards [hev_θ] with n hn
    have hθpos : 0 < θ n := lt_of_lt_of_le hV.alpha_pos (hθ_ge n)
    have hα_le : α₀ / θ n ≤ δ := by
      rw [div_le_iff₀ hθpos]
      rw [div_le_iff₀ hδ_pos] at hn
      linarith
    have hVnn : 0 ≤ ∫ x, V x ∂(μs n : Measure (Space d)) := integral_nonneg hV.nonneg
    have hkl : 0 ≤ (θ n)⁻¹ * (klDiv (μs n : Measure (Space d)) π₀).toReal :=
      mul_nonneg (inv_nonneg.mpr hθpos.le) ENNReal.toReal_nonneg
    rw [hE_real_eq n]
    nlinarith
  have hbdd_lhs_lo : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ interactionEnergy g (μs n : Measure (Space d)) +
        (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) -
        (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1)) := by
    refine ⟨-(α₀⁻¹ * ((π₀ Set.univ).toReal + 1)),
      eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    have hθpos : 0 < θ n := lt_of_lt_of_le hV.alpha_pos (hθ_ge n)
    have hinter := interactionEnergy_nonneg hg (μs n : Measure (Space d))
    have hVnn : 0 ≤ ∫ x, V x ∂(μs n : Measure (Space d)) := integral_nonneg hV.nonneg
    have hinv : (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
      have hinv_le : (θ n)⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθ_ge n)
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      nlinarith [inv_nonneg.mpr hθpos.le, inv_nonneg.mpr hV.alpha_pos.le,
        mul_le_mul_of_nonneg_right hinv_le hpi_nn]
    have hprod : 0 ≤ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) :=
      mul_nonneg (by linarith) hVnn
    linarith
  have hbdd_E_ub : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (thermalEnergy g V (θ n) (μs n : Measure (Space d))).toReal) := by
    refine ⟨C₁, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    have hθpos : 0 < θ n := lt_of_lt_of_le hV.alpha_pos (hθ_ge n)
    have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθ_ge n) (μs n) (hV_int_n n)
    have hkl_ne : klDiv (μs n : Measure (Space d)) π₀ ≠ ⊤ := by
      intro htop
      have h0 := hE_bdd n
      rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
        EReal.coe_add_top] at h0
      exact not_le_of_gt (EReal.coe_lt_top C₁) h0
    have h0 := hE_bdd n
    conv_rhs at hkl =>
      rw [← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add]
    rw [hkl] at h0 ⊢
    rw [EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.mp h0
  have h_liminf_le :=
    liminf_le_liminf hev_cmp hbdd_lhs_lo hbdd_E_ub.isCoboundedUnder_ge
  have h_sub_tend : Tendsto (fun n ↦ interactionEnergy g (μs n : Measure (Space d)) -
      (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1)) atTop
      (𝓝 (interactionEnergy g (μ : Measure (Space d)))) := by
    have hinv_zero : Tendsto (fun n ↦ (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hθ_top).mul_const ((π₀ Set.univ).toReal - 1)
    simpa using hinter_tend.sub hinv_zero
  have h_add_liminf : interactionEnergy g (μ : Measure (Space d)) +
      liminf (fun n ↦ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d))) atTop ≤
      liminf (fun n ↦ interactionEnergy g (μs n : Measure (Space d)) +
        (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) -
        (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1)) atTop := by
    have hrew : (fun n ↦ interactionEnergy g (μs n : Measure (Space d)) +
        (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) -
        (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1)) =
        fun n ↦ (interactionEnergy g (μs n : Measure (Space d)) -
          (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1)) +
          (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)) := by
      ext n; ring
    rw [hrew]
    have hV_scale_lo : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n ↦ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d))) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
        mul_nonneg (by linarith) (integral_nonneg hV.nonneg))⟩
    have hV_scale_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d))) := by
      refine ⟨(1 - δ) * M_V, eventually_map.mpr (hV_upper.mono fun n hn ↦ ?_)⟩
      have hVn : ∫ x, V x ∂(μs n : Measure (Space d)) ≤ M_V := by dsimp only [M_V]; linarith
      exact mul_le_mul_of_nonneg_left hVn (by linarith)
    exact le_of_eq_of_le (by rw [h_sub_tend.liminf_eq])
      (le_liminf_add
        (u := fun n ↦ interactionEnergy g (μs n : Measure (Space d)) -
          (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1))
        (v := fun n ↦ (1 - δ) * ∫ x, V x ∂(μs n : Measure (Space d)))
        h_sub_tend.isBoundedUnder_ge h_sub_tend.isBoundedUnder_le
        hV_scale_lo hV_scale_hi.isCoboundedUnder_ge)
  have h1 := hV_scale δ hδ_pos (by linarith)
  have h2 := h_add_liminf.trans h_liminf_le
  rw [meanFieldEnergy_def]
  linarith

/-- **Lemma 3.6, Step 1 (Weak convergence of `μ_θ` to `μ_V`).**
Assume `g` is weakly interacting, `V` is admissible, and `ent[μ_V] < ∞`. Then along any
sequence `θ_n → ∞` (`α₀ < θ_n`), `thermalEquilibriumMeasure hg hV (hθ n)` converges weakly to
`equilibriumMeasure hg hV` in `ProbabilityMeasure (Space d)`. -/
theorem tendsto_thermalEquilibriumMeasure {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n) (hθ_top : Tendsto θ atTop atTop) :
    Tendsto (fun n ↦ thermalEquilibriumMeasure hg hV (hθ n)) atTop
      (𝓝 (equilibriumMeasure hg hV)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
  set μV := equilibriumMeasure hg hV
  have hVμV := integrable_potential_equilibriumMeasure hg hV
  set π₀ : Measure (Space d) := refExpMeasure V α₀
  have _ : IsFiniteMeasure π₀ := isFiniteMeasure_refExpMeasure hV
  let μs : ℕ → ProbabilityMeasure (Space d) := fun k ↦
    thermalEquilibriumMeasure hg hV (hθ (φ k))
  let θs : ℕ → ℝ := fun k ↦ θ (φ k)
  have hθs_top : Tendsto θs atTop atTop := hθ_top.comp hφ_mono
  have hθs_ge : ∀ k, α₀ < θs k := fun k ↦ hθ (φ k)
  set entV : ℝ := (boltzmannEntropy (μV : Measure (Space d))).toReal
  have hentV_coe : boltzmannEntropy (μV : Measure (Space d)) = (entV : EReal) := by
    dsimp only [entV]
    rw [boltzmannEntropy_eq_integral_of_lt_top hent, EReal.toReal_coe]
  set C₁ : ℝ := meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0
  have hE_bdd : ∀ k, thermalEnergy g V (θs k) (μs k : Measure (Space d)) ≤ (C₁ : EReal) := by
    intro k
    have hθpos : 0 < θs k := lt_trans hV.alpha_pos (hθs_ge k)
    have hmin := thermalEquilibriumMeasure_isMin hg hV (hθs_ge k) μV hVμV
    refine hmin.trans ?_
    rw [thermalEnergy_def]
    rw [hentV_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinv_le : (θs k)⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθs_ge k).le
    have hent_le : entV ≤ max entV 0 := le_max_left _ _
    have hmax_nn : 0 ≤ max entV 0 := le_max_right _ _
    dsimp only [C₁]
    nlinarith [inv_pos.mpr hθpos]
  have hV_sup : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ k, ∫ x : Space d, V x ∂(μs k : Measure (Space d)) ≤ M₁ := by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hθs_top.eventually_ge_atTop (2 * α₀))
    let M_tail : ℝ := 2 * (C₁ + α₀⁻¹ * ((π₀ Set.univ).toReal + 1))
    let M_init : ℝ := ∑ k ∈ Finset.range K₀, ∫ x : Space d, V x ∂(μs k : Measure (Space d))
    have hM_init_nn : 0 ≤ M_init := Finset.sum_nonneg fun j _ ↦ integral_nonneg hV.nonneg
    refine ⟨max M_tail M_init + 1, by linarith [le_max_right M_tail M_init], fun k ↦ ?_⟩
    by_cases hk : K₀ ≤ k
    · have hθpos : 0 < θs k := lt_trans hV.alpha_pos (hθs_ge k)
      have hhalf : (1 / 2 : ℝ) ≤ 1 - α₀ / θs k := by
        have h2α : 2 * α₀ ≤ θs k := hK₀ k hk
        have hdiv : α₀ / θs k ≤ 1 / 2 := by
          rw [div_le_iff₀ hθpos]
          linarith
        linarith
      have hE := hE_bdd k
      have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθs_ge k).le (μs k)
        (thermalEquilibriumMeasure_integrable_potential hg hV (hθs_ge k))
      have hkl_ne : klDiv (μs k : Measure (Space d)) π₀ ≠ ⊤ := by
        intro htop
        rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
          EReal.coe_add_top] at hE
        exact not_le_of_gt (EReal.coe_lt_top C₁) hE
      rw [hkl, ← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hE
      have hinter := interactionEnergy_nonneg hg (μs k : Measure (Space d))
      have hVnn : 0 ≤ ∫ x, V x ∂(μs k : Measure (Space d)) := integral_nonneg hV.nonneg
      have hkl_nn : 0 ≤ (θs k)⁻¹ * (klDiv (μs k : Measure (Space d)) π₀).toReal :=
        mul_nonneg (inv_nonneg.mpr hθpos.le) ENNReal.toReal_nonneg
      have hinv : (θs k)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
        have hinv_le : (θs k)⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθs_ge k).le
        have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
        nlinarith [inv_nonneg.mpr hθpos.le, inv_nonneg.mpr hV.alpha_pos.le,
          mul_le_mul_of_nonneg_right hinv_le hpi_nn]
      have hle_tail : ∫ x, V x ∂(μs k : Measure (Space d)) ≤ M_tail := by
        dsimp only [M_tail]; nlinarith
      exact hle_tail.trans ((le_max_left _ _).trans (by linarith))
    · push Not at hk
      have hle_sum : ∫ x, V x ∂(μs k : Measure (Space d)) ≤ M_init :=
        Finset.single_le_sum (f := fun j ↦ ∫ x : Space d, V x ∂(μs j : Measure (Space d)))
          (fun j _ ↦ integral_nonneg hV.nonneg) (Finset.mem_range.mpr hk)
      exact hle_sum.trans ((le_max_right _ _).trans (by linarith))
  obtain ⟨M₁, hM₁_nn, hV_le_M₁⟩ := hV_sup
  set C_kl : ℝ := max entV 0 + α₀ * M₁ + ((π₀ Set.univ).toReal + 1)
  have hC_kl_pos : 0 < C_kl := by
    have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
    dsimp only [C_kl]
    nlinarith [le_max_right entV 0, hV.alpha_pos]
  have hkl_bdd : ∀ k, klDiv (μs k : Measure (Space d)) π₀ ≤ ENNReal.ofReal C_kl := by
    intro k
    have hθpos : 0 < θs k := lt_trans hV.alpha_pos (hθs_ge k)
    have hE := hE_bdd k
    have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθs_ge k).le (μs k)
      (thermalEquilibriumMeasure_integrable_potential hg hV (hθs_ge k))
    have hkl_ne : klDiv (μs k : Measure (Space d)) π₀ ≠ ⊤ := by
      intro htop
      rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
        EReal.coe_add_top] at hE
      exact not_le_of_gt (EReal.coe_lt_top C₁) hE
    have hbolt_le := boltzmannEntropy_thermalEquilibriumMeasure_le hg hV (hθs_ge k) hent
    have hent_k_ne : boltzmannEntropy (μs k : Measure (Space d)) ≠ ⊤ := by
      intro htop
      rw [htop] at hbolt_le
      exact not_le_of_gt (EReal.coe_lt_top entV) (hentV_coe ▸ hbolt_le)
    have hent_k_lt : boltzmannEntropy (μs k : Measure (Space d)) < ⊤ :=
      lt_top_iff_ne_top.mpr hent_k_ne
    have hent_k_real : (boltzmannEntropy (μs k : Measure (Space d))).toReal ≤ entV := by
      rw [boltzmannEntropy_eq_integral_of_lt_top hent_k_lt, hentV_coe, EReal.coe_le_coe_iff]
        at hbolt_le
      simpa [boltzmannEntropy_eq_integral_of_lt_top hent_k_lt] using hbolt_le
    rw [thermalEnergy_def, boltzmannEntropy_eq_integral_of_lt_top hent_k_lt, ← EReal.coe_mul,
      ← EReal.coe_add, ← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hkl
    have hkl_eq : (klDiv (μs k : Measure (Space d)) π₀).toReal =
        (boltzmannEntropy (μs k : Measure (Space d))).toReal +
          α₀ * ∫ x, V x ∂(μs k : Measure (Space d)) + ((π₀ Set.univ).toReal - 1) := by
      have hmul := congrArg (fun z : ℝ ↦ θs k * z) hkl
      rw [meanFieldEnergy_def] at hmul
      rw [boltzmannEntropy_eq_integral_of_lt_top hent_k_lt, EReal.toReal_coe]
      have hθne : θs k ≠ 0 := hθpos.ne'
      field_simp [hθne] at hmul
      linarith
    have hkl_le_C : (klDiv (μs k : Measure (Space d)) π₀).toReal ≤ C_kl := by
      rw [hkl_eq]
      have hV_mul : α₀ * ∫ x, V x ∂(μs k : Measure (Space d)) ≤ α₀ * M₁ :=
        mul_le_mul_of_nonneg_left (hV_le_M₁ k) hV.alpha_pos.le
      have hent_le : (boltzmannEntropy (μs k : Measure (Space d))).toReal ≤ max entV 0 :=
        hent_k_real.trans (le_max_left _ _)
      dsimp only [C_kl]
      linarith
    rw [← ENNReal.ofReal_toReal hkl_ne]
    exact ENNReal.ofReal_le_ofReal hkl_le_C
  have htight :
      IsTightMeasureSet {m : Measure (Space d) | ∃ k : ℕ, (μs k : Measure (Space d)) = m} :=
    IsTightMeasureSet.subset (TauCeti.isTightMeasureSet_setOf_klDiv_le
      (isTightMeasureSet_singleton (μ := π₀)) ENNReal.ofReal_ne_top)
      (by rintro _ ⟨k, rfl⟩; exact ⟨inferInstance, hkl_bdd k⟩)
  have htight' :
      IsTightMeasureSet ((fun μ : ProbabilityMeasure (Space d) ↦ (μ : Measure (Space d))) ''
        {μs k | k : ℕ}) := by
    refine htight.subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨μ_lim, -, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight').isSeqCompact fun k ↦ subset_closure ⟨k, rfl⟩
  obtain ⟨hV_lim, hE_lim⟩ := meanFieldEnergy_le_liminf_thermalEnergy hg hV
    (fun m ↦ (hθs_ge (ψ m)).le) (hθs_top.comp hψ_mono.tendsto_atTop)
    (fun m ↦ thermalEquilibriumMeasure_integrable_potential hg hV (hθs_ge (ψ m)))
    hψ_tend (fun m ↦ hE_bdd (ψ m))
  have hE_bdd_lo : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun m ↦ (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal) := by
    refine ⟨-(α₀⁻¹ * ((π₀ Set.univ).toReal + 1)),
      eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
    have hθpos : 0 < θs (ψ m) := lt_trans hV.alpha_pos (hθs_ge (ψ m))
    have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθs_ge (ψ m)).le (μs (ψ m))
      (thermalEquilibriumMeasure_integrable_potential hg hV (hθs_ge (ψ m)))
    have hkl_ne : klDiv (μs (ψ m) : Measure (Space d)) π₀ ≠ ⊤ := by
      intro htop
      have hE := hE_bdd (ψ m)
      rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
        EReal.coe_add_top] at hE
      exact not_le_of_gt (EReal.coe_lt_top C₁) hE
    rw [hkl, ← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hinter := interactionEnergy_nonneg hg (μs (ψ m) : Measure (Space d))
    have hVnn : 0 ≤ ∫ x, V x ∂(μs (ψ m) : Measure (Space d)) := integral_nonneg hV.nonneg
    have h1a : 0 ≤ 1 - α₀ / θs (ψ m) := sub_nonneg.mpr ((div_le_one hθpos).mpr (hθs_ge (ψ m)).le)
    have hkl_nn : 0 ≤ (θs (ψ m))⁻¹ * (klDiv (μs (ψ m) : Measure (Space d)) π₀).toReal :=
      mul_nonneg (inv_nonneg.mpr hθpos.le) ENNReal.toReal_nonneg
    have hinv : (θs (ψ m))⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
      have hinv_le : (θs (ψ m))⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθs_ge (ψ m)).le
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      nlinarith [inv_nonneg.mpr hθpos.le, inv_nonneg.mpr hV.alpha_pos.le,
        mul_le_mul_of_nonneg_right hinv_le hpi_nn]
    nlinarith
  have hE_bdd_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal) := by
    refine ⟨C₁, eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
    have hθpos : 0 < θs (ψ m) := lt_trans hV.alpha_pos (hθs_ge (ψ m))
    have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθs_ge (ψ m)).le (μs (ψ m))
      (thermalEquilibriumMeasure_integrable_potential hg hV (hθs_ge (ψ m)))
    have hkl_ne : klDiv (μs (ψ m) : Measure (Space d)) π₀ ≠ ⊤ := by
      intro htop
      have hE := hE_bdd (ψ m)
      rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
        EReal.coe_add_top] at hE
      exact not_le_of_gt (EReal.coe_lt_top C₁) hE
    have hE := hE_bdd (ψ m)
    conv_rhs at hkl =>
      rw [← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add]
    change (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal ≤ C₁
    rw [hkl] at hE ⊢
    rw [EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.mp hE
  have hE_limsup :
      limsup (fun m ↦ (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal)
        atTop ≤ meanFieldEnergy g V (μV : Measure (Space d)) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ m in atTop,
        (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal ≤
          meanFieldEnergy g V (μV : Measure (Space d)) + ε := by
      have htend_rhs : Tendsto (fun k ↦ meanFieldEnergy g V (μV : Measure (Space d)) +
          (θs (ψ k))⁻¹ * max entV 0) atTop (𝓝 (meanFieldEnergy g V (μV : Measure (Space d)))) := by
        have hz : Tendsto (fun k ↦ (θs (ψ k))⁻¹ * max entV 0) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (hθs_top.comp hψ_mono.tendsto_atTop)).mul_const (max entV 0)
        simpa using tendsto_const_nhds.add hz
      have hlt_eps : meanFieldEnergy g V (μV : Measure (Space d)) <
          meanFieldEnergy g V (μV : Measure (Space d)) + ε := by linarith
      filter_upwards [htend_rhs.eventually (gt_mem_nhds hlt_eps)] with m hm
      have hmin_m : thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d)) ≤
          thermalEnergy g V (θs (ψ m)) (μV : Measure (Space d)) :=
        thermalEquilibriumMeasure_isMin hg hV (hθs_ge (ψ m)) μV hVμV
      have hθpos : 0 < θs (ψ m) := lt_trans hV.alpha_pos (hθs_ge (ψ m))
      have hkl := thermalEnergy_eq_klDiv (g := g) hV (hθs_ge (ψ m)).le (μs (ψ m))
        (thermalEquilibriumMeasure_integrable_potential hg hV (hθs_ge (ψ m)))
      have hkl_ne : klDiv (μs (ψ m) : Measure (Space d)) π₀ ≠ ⊤ := by
        intro htop
        have hE := hE_bdd (ψ m)
        rw [hkl, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hθpos),
          EReal.coe_add_top] at hE
        exact not_le_of_gt (EReal.coe_lt_top C₁) hE
      conv_rhs at hkl =>
        rw [← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add]
      rw [hkl] at hmin_m ⊢
      rw [thermalEnergy_def] at hmin_m
      rw [hentV_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_m
      have hinv_le : (θs (ψ m))⁻¹ * entV ≤ (θs (ψ m))⁻¹ * max entV 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hθpos.le)
      rw [EReal.toReal_coe]
      linarith
    exact limsup_le_of_le hE_bdd_lo.isCoboundedUnder_le hev
  have hE_liminf_le_limsup :
      liminf (fun m ↦ (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal) atTop ≤
      limsup (fun m ↦ (thermalEnergy g V (θs (ψ m)) (μs (ψ m) : Measure (Space d))).toReal) atTop :=
    liminf_le_limsup hE_bdd_hi hE_bdd_lo
  have hμ_eq_μV : μ_lim = μV := by
    refine equilibriumMeasure_unique hg hV hV_lim fun ν hVν ↦ ?_
    have h1 := isMin_meanFieldEnergy_equilibriumMeasure hg hV hVν
    linarith [hE_lim.trans (hE_liminf_le_limsup.trans hE_limsup)]
  refine ⟨ψ, ?_⟩
  simpa [Function.comp_def, μs, hμ_eq_μV] using hψ_tend

end WeakConvergence

/-! ### Steps 2 and 3 of Lemma 3.6: Entropy, `L^1`, `L^∞`, and microscopic convergence -/

section DensityAndPotentialConvergence

variable {d : ℕ}

/-- **Lemma 3.6, Step 2a (Convergence of Boltzmann–Gibbs entropy, eq. `\label{eq:convent}`).**
Assume `g` is weakly interacting, `V` is admissible, and `ent[μ_V] < ∞`. Then along any
sequence `θ_n → ∞` (`α₀ < θ_n`), `ent[μ_{θ_n}] → ent[μ_V]`. -/
theorem tendsto_boltzmannEntropy_thermal {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n) (hθ_top : Tendsto θ atTop atTop) :
    Tendsto (fun n ↦
        (boltzmannEntropy (thermalEquilibriumMeasure hg hV (hθ n) : Measure (Space d))).toReal)
      atTop (𝓝 (boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d))).toReal) := by
  set μV := equilibriumMeasure hg hV
  have hVμV := integrable_potential_equilibriumMeasure hg hV
  set π₀ : Measure (Space d) := refExpMeasure V α₀
  have _ : IsFiniteMeasure π₀ := isFiniteMeasure_refExpMeasure hV
  let μs : ℕ → ProbabilityMeasure (Space d) := fun n ↦ thermalEquilibriumMeasure hg hV (hθ n)
  have hweak := tendsto_thermalEquilibriumMeasure hg hV hent hθ hθ_top
  set entV : ℝ := (boltzmannEntropy (μV : Measure (Space d))).toReal
  have hentV_coe : boltzmannEntropy (μV : Measure (Space d)) = (entV : EReal) := by
    dsimp only [entV]
    rw [boltzmannEntropy_eq_integral_of_lt_top hent, EReal.toReal_coe]
  have hent_n_lt : ∀ n, boltzmannEntropy (μs n : Measure (Space d)) < ⊤ := by
    intro n
    have hle := boltzmannEntropy_thermalEquilibriumMeasure_le hg hV (hθ n) hent
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop] at hle
    exact not_le_of_gt (EReal.coe_lt_top entV) (hentV_coe ▸ hle)
  have hent_n_le : ∀ n, (boltzmannEntropy (μs n : Measure (Space d))).toReal ≤ entV := by
    intro n
    have hle := boltzmannEntropy_thermalEquilibriumMeasure_le hg hV (hθ n) hent
    rw [boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n), hentV_coe, EReal.coe_le_coe_iff]
      at hle
    simpa [boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n)] using hle
  have hkl_n_ne : ∀ n, klDiv (μs n : Measure (Space d)) π₀ ≠ ⊤ := fun n ↦
    (klDiv_refExpMeasure_ne_top_iff hV (μs n)
      (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))).mpr (hent_n_lt n).ne
  have hklV_ne : klDiv (μV : Measure (Space d)) π₀ ≠ ⊤ :=
    (klDiv_refExpMeasure_ne_top_iff hV μV hVμV).mpr hent.ne
  have hkl_formula : ∀ (ν : ProbabilityMeasure (Space d))
      (hVν : Integrable V (ν : Measure (Space d)))
      (hb : boltzmannEntropy (ν : Measure (Space d)) < ⊤),
      (klDiv (ν : Measure (Space d)) π₀).toReal =
        (boltzmannEntropy (ν : Measure (Space d))).toReal +
          α₀ * ∫ x, V x ∂(ν : Measure (Space d)) + ((π₀ Set.univ).toReal - 1) := by
    intro ν hVν hb
    have hkl := thermalEnergy_eq_klDiv (g := g) hV le_rfl ν hVν
    have hkl_ne : klDiv (ν : Measure (Space d)) π₀ ≠ ⊤ :=
      (klDiv_refExpMeasure_ne_top_iff hV ν hVν).mpr hb.ne
    rw [thermalEnergy_def, boltzmannEntropy_eq_integral_of_lt_top hb, ← EReal.coe_mul,
      ← EReal.coe_add] at hkl
    rw [← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hkl
    have hmul := congrArg (fun z : ℝ ↦ α₀ * z) hkl
    rw [meanFieldEnergy_def] at hmul
    rw [boltzmannEntropy_eq_integral_of_lt_top hb, EReal.toReal_coe]
    have hαne : α₀ ≠ 0 := hV.alpha_pos.ne'
    field_simp [hαne] at hmul
    linarith
  have hkl_ent_lower : ∀ n,
      -(α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) + ((π₀ Set.univ).toReal - 1)) ≤
        (boltzmannEntropy (μs n : Measure (Space d))).toReal := by
    intro n
    have hnn : 0 ≤ (klDiv (μs n : Measure (Space d)) π₀).toReal := ENNReal.toReal_nonneg
    rw [hkl_formula (μs n) (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))
      (hent_n_lt n)] at hnn
    linarith
  have hV_tend : Tendsto (fun n ↦ ∫ x : Space d, V x ∂(μs n : Measure (Space d))) atTop
      (𝓝 (∫ x : Space d, V x ∂(μV : Measure (Space d)))) := by
    have hinter_tend := tendsto_interactionEnergy_seq hg hweak
    have hEV_lower : ∀ n, meanFieldEnergy g V (μV : Measure (Space d)) ≤
        meanFieldEnergy g V (μs n : Measure (Space d)) := fun n ↦
      isMin_meanFieldEnergy_equilibriumMeasure hg hV
        (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))
    set C_ent : ℝ := 2 * (max entV 0 + α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) +
      α₀⁻¹ * max entV 0) + 2 * ((π₀ Set.univ).toReal + 1))
    have hEV_upper : ∀ᶠ n in atTop, meanFieldEnergy g V (μs n : Measure (Space d)) ≤
        meanFieldEnergy g V (μV : Measure (Space d)) + (θ n)⁻¹ * C_ent := by
      filter_upwards [hθ_top.eventually_ge_atTop (2 * α₀)] with n h2α
      have hθpos : 0 < θ n := lt_trans hV.alpha_pos (hθ n)
      have hmin := thermalEquilibriumMeasure_isMin hg hV (hθ n) μV hVμV
      rw [thermalEnergy_def, thermalEnergy_def] at hmin
      rw [boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n), hentV_coe,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin
      have h1 := hkl_ent_lower n
      rw [boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n), EReal.toReal_coe] at h1
      have hVle : ∫ x, V x ∂(μs n : Measure (Space d)) ≤
          meanFieldEnergy g V (μs n : Measure (Space d)) := by
        rw [meanFieldEnergy_def]
        linarith [interactionEnergy_nonneg hg (μs n : Measure (Space d))]
      have hinv_le : (θ n)⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθ n).le
      have hhalf : (θ n)⁻¹ * α₀ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ hθpos]; linarith
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      have hEV_nn : 0 ≤ meanFieldEnergy g V (μs n : Measure (Space d)) := by
        rw [meanFieldEnergy_def]
        linarith [interactionEnergy_nonneg hg (μs n : Measure (Space d)),
          integral_nonneg (f := V) (μ := (μs n : Measure (Space d))) hV.nonneg]
      have h_inv_I :
          -(1 / 2 : ℝ) * meanFieldEnergy g V (μs n : Measure (Space d)) -
            α₀⁻¹ * ((π₀ Set.univ).toReal + 1) ≤
          (θ n)⁻¹ * (∫ x, ((μs n : Measure (Space d)).rnDeriv volume x).toReal *
            Real.log ((μs n : Measure (Space d)).rnDeriv volume x).toReal) := by
        have hmul1 : (θ n)⁻¹ * (-(α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) +
            ((π₀ Set.univ).toReal - 1))) ≤
            (θ n)⁻¹ * (∫ x, ((μs n : Measure (Space d)).rnDeriv volume x).toReal *
              Real.log ((μs n : Measure (Space d)).rnDeriv volume x).toReal) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθpos.le)
        have h_a : ((θ n)⁻¹ * α₀) * ∫ x, V x ∂(μs n : Measure (Space d)) ≤
            (1 / 2 : ℝ) * meanFieldEnergy g V (μs n : Measure (Space d)) := by
          nlinarith [integral_nonneg (f := V) (μ := (μs n : Measure (Space d))) hV.nonneg]
        have h_b : (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) ≤ α₀⁻¹ * ((π₀ Set.univ).toReal + 1) := by
          nlinarith [inv_nonneg.mpr hθpos.le]
        have hexp : (θ n)⁻¹ * (-(α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) +
            ((π₀ Set.univ).toReal - 1))) =
            -(((θ n)⁻¹ * α₀) * ∫ x, V x ∂(μs n : Measure (Space d))) -
              (θ n)⁻¹ * ((π₀ Set.univ).toReal - 1) := by ring
        linarith
      have h_inv_ent : (θ n)⁻¹ * entV ≤ α₀⁻¹ * max entV 0 := by
        calc (θ n)⁻¹ * entV ≤ (θ n)⁻¹ * max entV 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hθpos.le)
          _ ≤ α₀⁻¹ * max entV 0 :=
              mul_le_mul_of_nonneg_right hinv_le (le_max_right _ _)
      have hEV_coarse : meanFieldEnergy g V (μs n : Measure (Space d)) ≤
          2 * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0 +
            α₀⁻¹ * ((π₀ Set.univ).toReal + 1)) := by
        linarith
      have hsub_ent : entV - (∫ x, ((μs n : Measure (Space d)).rnDeriv volume x).toReal *
          Real.log ((μs n : Measure (Space d)).rnDeriv volume x).toReal) ≤ C_ent := by
        have hV_bound : α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) ≤
            2 * α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0 +
              α₀⁻¹ * ((π₀ Set.univ).toReal + 1)) := by
          nlinarith [hV.alpha_pos]
        have h_cancel : α₀ * (α₀⁻¹ * max entV 0) = max entV 0 :=
          mul_inv_cancel_left₀ hV.alpha_pos.ne' _
        have h_cancel2 : α₀ * (α₀⁻¹ * ((π₀ Set.univ).toReal + 1)) = (π₀ Set.univ).toReal + 1 :=
          mul_inv_cancel_left₀ hV.alpha_pos.ne' _
        have hV_bound' : α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) ≤
            2 * (α₀ * meanFieldEnergy g V (μV : Measure (Space d)) + max entV 0 +
              ((π₀ Set.univ).toReal + 1)) := by
          calc α₀ * ∫ x, V x ∂(μs n : Measure (Space d))
              ≤ 2 * α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0 +
                  α₀⁻¹ * ((π₀ Set.univ).toReal + 1)) := hV_bound
            _ = 2 * (α₀ * meanFieldEnergy g V (μV : Measure (Space d)) +
                  α₀ * (α₀⁻¹ * max entV 0) + α₀ * (α₀⁻¹ * ((π₀ Set.univ).toReal + 1))) := by ring
            _ = 2 * (α₀ * meanFieldEnergy g V (μV : Measure (Space d)) + max entV 0 +
                  ((π₀ Set.univ).toReal + 1)) := by rw [h_cancel, h_cancel2]
        have h1' : -(∫ x, ((μs n : Measure (Space d)).rnDeriv volume x).toReal *
            Real.log ((μs n : Measure (Space d)).rnDeriv volume x).toReal) ≤
            α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) + ((π₀ Set.univ).toReal - 1) := by
          linarith
        have hC_ent_eq : C_ent =
            2 * (α₀ * meanFieldEnergy g V (μV : Measure (Space d)) + 2 * max entV 0 +
              2 * ((π₀ Set.univ).toReal + 1)) := by
          dsimp only [C_ent]
          linear_combination 2 * h_cancel
        rw [hC_ent_eq]
        linarith [le_max_left entV 0, le_max_right entV 0, hpi_nn]
      have hmul_sub : (θ n)⁻¹ * (entV - (∫ x, ((μs n : Measure (Space d)).rnDeriv volume x).toReal *
          Real.log ((μs n : Measure (Space d)).rnDeriv volume x).toReal)) ≤ (θ n)⁻¹ * C_ent :=
        mul_le_mul_of_nonneg_left hsub_ent (inv_nonneg.mpr hθpos.le)
      linarith
    have hEV_tend : Tendsto (fun n ↦ meanFieldEnergy g V (μs n : Measure (Space d))) atTop
        (𝓝 (meanFieldEnergy g V (μV : Measure (Space d)))) := by
      have h_ub_tend : Tendsto (fun n ↦ meanFieldEnergy g V (μV : Measure (Space d)) +
          (θ n)⁻¹ * C_ent) atTop (𝓝 (meanFieldEnergy g V (μV : Measure (Space d)))) := by
        simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hθ_top).mul_const C_ent)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub_tend
        (Eventually.of_forall hEV_lower) hEV_upper
    have hrew : (fun n ↦ ∫ x : Space d, V x ∂(μs n : Measure (Space d))) =
        fun n ↦ meanFieldEnergy g V (μs n : Measure (Space d)) -
          interactionEnergy g (μs n : Measure (Space d)) := by
      ext n; rw [meanFieldEnergy_def]; ring
    rw [hrew, show ∫ x : Space d, V x ∂(μV : Measure (Space d)) =
      meanFieldEnergy g V (μV : Measure (Space d)) - interactionEnergy g (μV : Measure (Space d))
      from by rw [meanFieldEnergy_def]; ring]
    exact hEV_tend.sub hinter_tend
  have hkl_liminf : klDiv (μV : Measure (Space d)) π₀ ≤
      liminf (fun n ↦ klDiv (μs n : Measure (Space d)) π₀) atTop := by
    let p : ℕ → FiniteMeasure (Space d) × FiniteMeasure (Space d) :=
      fun n ↦ ((μs n).toFiniteMeasure, (⟨π₀, inferInstance⟩ : FiniteMeasure (Space d)))
    let p₀ : FiniteMeasure (Space d) × FiniteMeasure (Space d) :=
      (μV.toFiniteMeasure, (⟨π₀, inferInstance⟩ : FiniteMeasure (Space d)))
    have hp_tend : Tendsto p atTop (𝓝 p₀) := by
      have h1 : Tendsto (fun n ↦ (μs n).toFiniteMeasure) atTop (𝓝 μV.toFiniteMeasure) := by
        rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
      exact Filter.Tendsto.prodMk_nhds h1 tendsto_const_nhds
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := hc.ne_top
    have hc_lt_real : c.toReal < (klDiv (μV : Measure (Space d)) π₀).toReal :=
      ENNReal.toReal_strict_mono hklV_ne hc
    set m : ℝ := (c.toReal + (klDiv (μV : Measure (Space d)) π₀).toReal) / 2
    have hcm_real : c.toReal < m := by dsimp only [m]; linarith
    have hmV_real : m < (klDiv (μV : Measure (Space d)) π₀).toReal := by dsimp only [m]; linarith
    have hm_nn : 0 ≤ m := by linarith [ENNReal.toReal_nonneg (a := c)]
    have hc_lt_m : c < ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_toReal hc_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hcm_real
    have hm_lt_V : ENNReal.ofReal m < klDiv (μV : Measure (Space d)) π₀ := by
      rw [← ENNReal.ofReal_toReal hklV_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm_nn).mpr hmV_real
    have hopen : IsOpen {q : FiniteMeasure (Space d) × FiniteMeasure (Space d) |
        ENNReal.ofReal m < klDiv (q.1 : Measure (Space d)) (q.2 : Measure (Space d))} :=
      TauCeti.lowerSemicontinuous_klDiv_finiteMeasure.isOpen_preimage (ENNReal.ofReal m)
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal m < klDiv (μs n : Measure (Space d)) π₀ :=
      hp_tend.eventually (hopen.mem_nhds hm_lt_V)
    exact hc_lt_m.trans_le (le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ hn ↦ hn.le))
  have hent_liminf : entV ≤
      liminf (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) atTop := by
    have hkl_rew : (fun n ↦ (klDiv (μs n : Measure (Space d)) π₀).toReal) =
        (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) +
          fun n ↦ (α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) + ((π₀ Set.univ).toReal - 1)) := by
      ext n
      dsimp only [Pi.add_apply]
      rw [hkl_formula (μs n) (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))
        (hent_n_lt n)]
      ring
    have htail_tend : Tendsto (fun n ↦ α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) +
        ((π₀ Set.univ).toReal - 1)) atTop
        (𝓝 (α₀ * ∫ x, V x ∂(μV : Measure (Space d)) + ((π₀ Set.univ).toReal - 1))) :=
      (tendsto_const_nhds.mul hV_tend).add tendsto_const_nhds
    set M_V_ent : ℝ := ∫ x, V x ∂(μV : Measure (Space d)) + 1
    have hbdd_kl_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (klDiv (μs n : Measure (Space d)) π₀).toReal) := by
      refine ⟨entV + α₀ * M_V_ent + ((π₀ Set.univ).toReal + 1), eventually_map.mpr ?_⟩
      have hlt_M : ∫ x, V x ∂(μV : Measure (Space d)) < M_V_ent := by
        change ∫ x, V x ∂(μV : Measure (Space d)) < ∫ x, V x ∂(μV : Measure (Space d)) + 1
        linarith
      filter_upwards [hV_tend.eventually (gt_mem_nhds hlt_M)] with n hn
      rw [hkl_formula (μs n) (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))
        (hent_n_lt n)]
      have h1 := hent_n_le n
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      nlinarith [hV.alpha_pos]
    have hklV_le : (klDiv (μV : Measure (Space d)) π₀).toReal ≤
        liminf (fun n ↦ (klDiv (μs n : Measure (Space d)) π₀).toReal) atTop := by
      refine le_of_forall_lt fun b hb ↦ ?_
      by_cases hb0 : b < 0
      · exact hb0.trans_le (le_liminf_of_le hbdd_kl_hi.isCoboundedUnder_ge
          (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg))
      · push Not at hb0
        set c : ℝ := (b + (klDiv (μV : Measure (Space d)) π₀).toReal) / 2
        have hbc : b < c := by dsimp only [c]; linarith
        have hc_lt : c < (klDiv (μV : Measure (Space d)) π₀).toReal := by dsimp only [c]; linarith
        have hpos : 0 < (klDiv (μV : Measure (Space d)) π₀).toReal := by linarith
        have hlt : ENNReal.ofReal (max c 0) < klDiv (μV : Measure (Space d)) π₀ := by
          rw [← ENNReal.ofReal_toReal hklV_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right c 0)).mpr (max_lt hc_lt hpos)
        have hev_gt : ∀ᶠ n in atTop,
            ENNReal.ofReal (max c 0) < klDiv (μs n : Measure (Space d)) π₀ :=
          eventually_lt_of_lt_liminf (hlt.trans_le hkl_liminf)
        have hev_le : ∀ᶠ n in atTop, c ≤ (klDiv (μs n : Measure (Space d)) π₀).toReal := by
          filter_upwards [hev_gt] with n hngt
          rw [← ENNReal.ofReal_toReal (hkl_n_ne n),
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right c 0)] at hngt
          linarith [le_max_left c 0]
        exact lt_of_lt_of_le hbc (le_liminf_of_le hbdd_kl_hi.isCoboundedUnder_ge hev_le)
    have hbdd_ent_lo : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) := by
      refine ⟨-(α₀ * M_V_ent + ((π₀ Set.univ).toReal + 1)), eventually_map.mpr ?_⟩
      have hlt_M : ∫ x, V x ∂(μV : Measure (Space d)) < M_V_ent := by
        change ∫ x, V x ∂(μV : Measure (Space d)) < ∫ x, V x ∂(μV : Measure (Space d)) + 1
        linarith
      filter_upwards [hV_tend.eventually (gt_mem_nhds hlt_M)] with n hn
      have h1 := hkl_ent_lower n
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      nlinarith [hV.alpha_pos]
    have hbdd_ent_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) :=
      ⟨entV, eventually_map.mpr (Eventually.of_forall hent_n_le)⟩
    have hliminf_add := liminf_add_le
      (u := fun n ↦ α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) + ((π₀ Set.univ).toReal - 1))
      (v := fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal)
      htail_tend.isBoundedUnder_ge htail_tend.isBoundedUnder_le
      hbdd_ent_lo hbdd_ent_hi.isCoboundedUnder_ge
    rw [hkl_rew, add_comm] at hklV_le
    have htail_limsup : limsup (fun n ↦ α₀ * ∫ x, V x ∂(μs n : Measure (Space d)) +
        ((π₀ Set.univ).toReal - 1)) atTop =
        α₀ * ∫ x, V x ∂(μV : Measure (Space d)) + ((π₀ Set.univ).toReal - 1) :=
      htail_tend.limsup_eq
    have hklV_eq := hkl_formula μV hVμV hent
    have hkl_le_sum := hklV_le.trans hliminf_add
    rw [hklV_eq, htail_limsup] at hkl_le_sum
    linarith
  have hent_limsup : limsup (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) atTop ≤
      entV := by
    have hbdd_ent_lo : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) := by
      set M_V_ent : ℝ := ∫ x, V x ∂(μV : Measure (Space d)) + 1
      refine ⟨-(α₀ * M_V_ent + ((π₀ Set.univ).toReal + 1)), eventually_map.mpr ?_⟩
      have hlt_M : ∫ x, V x ∂(μV : Measure (Space d)) < M_V_ent := by
        change ∫ x, V x ∂(μV : Measure (Space d)) < ∫ x, V x ∂(μV : Measure (Space d)) + 1
        linarith
      filter_upwards [hV_tend.eventually (gt_mem_nhds hlt_M)] with n hn
      have h1 := hkl_ent_lower n
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      nlinarith [hV.alpha_pos]
    exact limsup_le_of_le hbdd_ent_lo.isCoboundedUnder_le (Eventually.of_forall hent_n_le)
  have hbdd_ent_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) :=
    ⟨entV, eventually_map.mpr (Eventually.of_forall hent_n_le)⟩
  set M_V_ent : ℝ := ∫ x, V x ∂(μV : Measure (Space d)) + 1
  have hbdd_ent_lo' : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ (boltzmannEntropy (μs n : Measure (Space d))).toReal) := by
    refine ⟨-(α₀ * M_V_ent + ((π₀ Set.univ).toReal + 1)), eventually_map.mpr ?_⟩
    have hlt_M : ∫ x, V x ∂(μV : Measure (Space d)) < M_V_ent := by
      change ∫ x, V x ∂(μV : Measure (Space d)) < ∫ x, V x ∂(μV : Measure (Space d)) + 1
      linarith
    filter_upwards [hV_tend.eventually (gt_mem_nhds hlt_M)] with n hn
    have h1 := hkl_ent_lower n
    have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
    nlinarith [hV.alpha_pos]
  exact tendsto_of_le_liminf_of_limsup_le hent_liminf hent_limsup hbdd_ent_hi hbdd_ent_lo'

end DensityAndPotentialConvergence

end Papers.arxiv_2405_02625
