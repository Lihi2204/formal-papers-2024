module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.VlasovGevrey
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Papers.arxiv_2404_10159.SphericalHarmonics
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuum Scaled RTE and BDF Time Discretization

Formalizes Sections 2.1 and 2.3 of `arXiv:2404.10159v1` on the unit 3-torus $\mathbb{T}^3 = [0,1)^3$
with angular domain $\mathbb{S}^2$, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Scaled RTE & Standing Assumptions**: scaled scattering cross-section
   $\sigma_{\mathrm{s},\varepsilon} = \sigma_{\mathrm{t}} - \varepsilon^2 \sigma_{\mathrm{a}}$,
   standing $L^\infty$/$L^2$ and coercivity assumptions `\eqref{as:rte_scale}`, and classical
   solution predicates `\eqref{eq:rte_scale_all}` and `\eqref{eq:rte_scale_time_all}`.
2. **BDF Time Discretization & Steady-State Equivalence**: $s$-step BDF step
   `\eqref{eq:rte_scale_time_disc}`, equivalence `\eqref{eq:steady-state-equiv}` with effective
   cross-sections and source, preservation of `RTEStandingAssumptions`, bridge to
   `LinearMultistep.multistepDefect`, and concrete `bdf1`--`bdf3` instantiations.

Reduced-geometry reductions and diffusion equation sign analysis live in
`Papers.«arxiv-2404.10159».ReducedGeometryDiffusion`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Angular Average Linearity, Scaled Cross-Sections, and RTE Solutions -/

/-- Linearity of `angularAvg` under addition of integrable functions. -/
theorem angularAvg_add {u v : S2 → ℝ}
    (hu : Integrable u sphereMeas) (hv : Integrable v sphereMeas) :
    angularAvg (fun ω ↦ u ω + v ω) = angularAvg u + angularAvg v := by
  simp only [angularAvg_def, integral_add hu hv, mul_add]

/-- Homogeneity of `angularAvg` under scalar multiplication. -/
theorem angularAvg_smul (c : ℝ) (v : S2 → ℝ) :
    angularAvg (fun ω ↦ c * v ω) = c * angularAvg v := by
  simp only [angularAvg_def, integral_const_mul]
  ring

/-- Scaled scattering cross-section $\sigma_{\mathrm{s},\varepsilon}(x) =
\sigma_{\mathrm{t}}(x) - \varepsilon^2 \sigma_{\mathrm{a}}(x)$. -/
def sigmaScattEps (σ_t σ_a : T3 → ℝ) (ε : ℝ) (x : T3) : ℝ :=
  σ_t x - ε ^ 2 * σ_a x

lemma sigmaScattEps_def (σ_t σ_a : T3 → ℝ) (ε : ℝ) :
    sigmaScattEps σ_t σ_a ε = fun x ↦ σ_t x - ε ^ 2 * σ_a x := by rfl

@[simp, grind =]
lemma sigmaScattEps_apply (σ_t σ_a : T3 → ℝ) (ε : ℝ) (x : T3) :
    sigmaScattEps σ_t σ_a ε x = σ_t x - ε ^ 2 * σ_a x := by rfl

/-- Standing assumptions `\eqref{as:rte_scale}` on the diffusive scaling parameter $\varepsilon$,
cross-sections $\sigma_{\mathrm{t}}, \sigma_{\mathrm{a}}$, and angular source $f$. -/
structure RTEStandingAssumptions (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ) : Prop where
  /-- Scaling parameter positivity $\varepsilon > 0$. -/
  eps_pos : 0 < ε
  /-- Diffusive regime bound $\varepsilon < 1$. -/
  eps_lt_one : ε < 1
  /-- Bounded total cross-section $\sigma_{\mathrm{t}} \in L^\infty(\mathbb{T}^3)$. -/
  sigmaT_memLp_top : MemLp σ_t ⊤ volume
  /-- Bounded absorption cross-section $\sigma_{\mathrm{a}} \in L^\infty(\mathbb{T}^3)$. -/
  sigmaA_memLp_top : MemLp σ_a ⊤ volume
  /-- Uniform positive lower bound $\sigma_{\mathrm{s},\varepsilon} \ge
  \sigma_{\mathrm{s}}^{\min} > 0$. -/
  sigmaS_pos_bound : ∃ σs_min > (0 : ℝ), ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε x
  /-- Uniform positive lower bound $\sigma_{\mathrm{a}} \ge \sigma_{\mathrm{a}}^{\min} > 0$. -/
  sigmaA_pos_bound : ∃ σa_min > (0 : ℝ), ∀ᵐ x ∂volume, σa_min ≤ σ_a x
  /-- Square-integrable source $f \in L^2(\mathbb{T}^3 \times \mathbb{S}^2)$. -/
  source_memLp_two : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)

/-- Uniform a.e. lower bound on $\sigma_{\mathrm{t}}$ implied by `RTEStandingAssumptions`. -/
theorem RTEStandingAssumptions.sigmaT_pos_bound {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∃ σt_min > (0 : ℝ), ∀ᵐ x ∂volume, σt_min ≤ σ_t x := by
  obtain ⟨σs_min, hs_pos, hs_ae⟩ := h.sigmaS_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
  refine ⟨σs_min + ε ^ 2 * σa_min, by positivity, ?_⟩
  filter_upwards [hs_ae, ha_ae] with x hs ha
  simp only [sigmaScattEps_apply] at hs
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  linarith [mul_le_mul_of_nonneg_left ha hε2]

/-- Strict a.e. positivity $\sigma_{\mathrm{t}} > 0$ implied by `RTEStandingAssumptions`. -/
theorem RTEStandingAssumptions.sigmaT_pos_ae {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∀ᵐ x ∂volume, 0 < σ_t x := by
  obtain ⟨σt_min, ht_pos, ht_ae⟩ := h.sigmaT_pos_bound
  filter_upwards [ht_ae] with x hx
  exact ht_pos.trans_le hx

/-- Strict a.e. positivity $\sigma_{\mathrm{a}} > 0$ implied by `RTEStandingAssumptions`. -/
theorem RTEStandingAssumptions.sigmaA_pos_ae {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∀ᵐ x ∂volume, 0 < σ_a x := by
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
  filter_upwards [ha_ae] with x hx
  exact ha_pos.trans_le hx

/-- Strict a.e. positivity $\sigma_{\mathrm{s},\varepsilon} > 0$ implied by
`RTEStandingAssumptions`. -/
theorem RTEStandingAssumptions.sigmaScattEps_pos_ae {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∀ᵐ x ∂volume, 0 < sigmaScattEps σ_t σ_a ε x := by
  obtain ⟨σs_min, hs_pos, hs_ae⟩ := h.sigmaS_pos_bound
  filter_upwards [hs_ae] with x hx
  exact hs_pos.trans_le hx

/-- Classical solution predicate for the scaled steady-state RTE `\eqref{eq:rte_scale_all}` on
$\mathbb{T}^3 \times \mathbb{S}^2$. -/
def IsSteadyRTESolution (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f u : T3 → S2 → ℝ) : Prop :=
  (∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ u (x + toUnitAddTorus h) ω) 0) ∧
  (∀ x, Integrable (u x) sphereMeas) ∧
  ∀ x ω,
    torusFDeriv (fun y ↦ u y ω) x (ω : E3) + (σ_t x / ε) * u x ω =
      (σ_t x / ε - ε * σ_a x) * angularAvg (u x) + ε * f x ω

lemma isSteadyRTESolution_def (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f u : T3 → S2 → ℝ) :
    IsSteadyRTESolution ε σ_t σ_a f u =
      ((∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ u (x + toUnitAddTorus h) ω) 0) ∧
      (∀ x, Integrable (u x) sphereMeas) ∧
      ∀ x ω,
        torusFDeriv (fun y ↦ u y ω) x (ω : E3) + (σ_t x / ε) * u x ω =
          (σ_t x / ε - ε * σ_a x) * angularAvg (u x) + ε * f x ω) := by
  rfl

lemma isSteadyRTESolution_iff {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f u : T3 → S2 → ℝ} :
    IsSteadyRTESolution ε σ_t σ_a f u ↔
      (∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ u (x + toUnitAddTorus h) ω) 0) ∧
      (∀ x, Integrable (u x) sphereMeas) ∧
      ∀ x ω,
        torusFDeriv (fun y ↦ u y ω) x (ω : E3) + (σ_t x / ε) * u x ω =
          (σ_t x / ε - ε * σ_a x) * angularAvg (u x) + ε * f x ω := by
  rfl

/-- Classical solution predicate for the scaled time-dependent RTE `\eqref{eq:rte_scale_time_all}`
with initial datum $\psi(0, x, \omega) = \psi_0(x, \omega)$. -/
def IsTimeDepRTESolution (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f ψ₀ : T3 → S2 → ℝ)
    (ψ : ℝ → T3 → S2 → ℝ) : Prop :=
  (∀ t, 0 < t → ∀ x ω, DifferentiableAt ℝ (fun s ↦ ψ s x ω) t) ∧
  (∀ t, 0 < t → ∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψ t (x + toUnitAddTorus h) ω) 0) ∧
  (∀ t, 0 < t → ∀ x, Integrable (ψ t x) sphereMeas) ∧
  (∀ t, 0 < t → ∀ x ω,
    ε * deriv (fun s ↦ ψ s x ω) t + torusFDeriv (fun y ↦ ψ t y ω) x (ω : E3) +
        (σ_t x / ε) * ψ t x ω =
      (σ_t x / ε - ε * σ_a x) * angularAvg (ψ t x) + ε * f x ω) ∧
  ∀ x ω, ψ 0 x ω = ψ₀ x ω

lemma isTimeDepRTESolution_def (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f ψ₀ : T3 → S2 → ℝ)
    (ψ : ℝ → T3 → S2 → ℝ) :
    IsTimeDepRTESolution ε σ_t σ_a f ψ₀ ψ =
      ((∀ t, 0 < t → ∀ x ω, DifferentiableAt ℝ (fun s ↦ ψ s x ω) t) ∧
      (∀ t, 0 < t → ∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψ t (x + toUnitAddTorus h) ω) 0) ∧
      (∀ t, 0 < t → ∀ x, Integrable (ψ t x) sphereMeas) ∧
      (∀ t, 0 < t → ∀ x ω,
        ε * deriv (fun s ↦ ψ s x ω) t + torusFDeriv (fun y ↦ ψ t y ω) x (ω : E3) +
            (σ_t x / ε) * ψ t x ω =
          (σ_t x / ε - ε * σ_a x) * angularAvg (ψ t x) + ε * f x ω) ∧
      ∀ x ω, ψ 0 x ω = ψ₀ x ω) := by
  rfl

lemma isTimeDepRTESolution_iff {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f ψ₀ : T3 → S2 → ℝ}
    {ψ : ℝ → T3 → S2 → ℝ} :
    IsTimeDepRTESolution ε σ_t σ_a f ψ₀ ψ ↔
      (∀ t, 0 < t → ∀ x ω, DifferentiableAt ℝ (fun s ↦ ψ s x ω) t) ∧
      (∀ t, 0 < t → ∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψ t (x + toUnitAddTorus h) ω) 0) ∧
      (∀ t, 0 < t → ∀ x, Integrable (ψ t x) sphereMeas) ∧
      (∀ t, 0 < t → ∀ x ω,
        ε * deriv (fun s ↦ ψ s x ω) t + torusFDeriv (fun y ↦ ψ t y ω) x (ω : E3) +
            (σ_t x / ε) * ψ t x ω =
          (σ_t x / ε - ε * σ_a x) * angularAvg (ψ t x) + ε * f x ω) ∧
      ∀ x ω, ψ 0 x ω = ψ₀ x ω := by
  rfl

/-! ### Section 2: BDF Time Discretization and Steady-State Equivalence -/

/-- Past-step coefficient $\beta_{s, p+1} = -\alpha_{s - 1 - p}$ extracted from an $s$-step
`LinearMultistep` method for lag $p \in \mathrm{Fin}\,s$ ($p = 0$ corresponds to $\psi^{(n-1)}$). -/
def bdfStepCoeff {s : ℕ} (M : LinearMultistep s) (p : Fin s) : ℝ :=
  -M.alpha (Fin.castSucc (Fin.rev p))

lemma bdfStepCoeff_def {s : ℕ} (M : LinearMultistep s) :
    bdfStepCoeff M = fun p ↦ -M.alpha (Fin.castSucc (Fin.rev p)) := by rfl

@[simp, grind =]
lemma bdfStepCoeff_apply {s : ℕ} (M : LinearMultistep s) (p : Fin s) :
    bdfStepCoeff M p = -M.alpha (Fin.castSucc (Fin.rev p)) := by rfl

/-- Leading implicit coefficient $\gamma_s = \beta_s$ extracted from an $s$-step
`LinearMultistep` method. -/
def bdfGamma {s : ℕ} (M : LinearMultistep s) : ℝ :=
  M.beta (Fin.last s)

lemma bdfGamma_def {s : ℕ} (M : LinearMultistep s) :
    bdfGamma M = M.beta (Fin.last s) := by rfl

@[simp]
theorem bdfGamma_bdf1 : bdfGamma LinearMultistep.bdf1 = 1 := by
  rw [bdfGamma_def]; rfl

@[simp]
theorem bdfGamma_bdf2 : bdfGamma LinearMultistep.bdf2 = 2 / 3 := by
  rw [bdfGamma_def]; rfl

@[simp]
theorem bdfGamma_bdf3 : bdfGamma LinearMultistep.bdf3 = 6 / 11 := by
  rw [bdfGamma_def]; rfl

theorem bdfStepCoeff_bdf1_zero : bdfStepCoeff LinearMultistep.bdf1 0 = 1 := by
  rw [bdfStepCoeff_apply]; change -(-1 : ℝ) = 1; norm_num

theorem bdfStepCoeff_bdf2_zero : bdfStepCoeff LinearMultistep.bdf2 0 = 4 / 3 := by
  rw [bdfStepCoeff_apply]; change -(-4 / 3 : ℝ) = 4 / 3; norm_num

theorem bdfStepCoeff_bdf2_one : bdfStepCoeff LinearMultistep.bdf2 1 = -(1 / 3) := by
  rw [bdfStepCoeff_apply]; change -(1 / 3 : ℝ) = -(1 / 3); norm_num

theorem bdfStepCoeff_bdf3_zero : bdfStepCoeff LinearMultistep.bdf3 0 = 18 / 11 := by
  rw [bdfStepCoeff_apply]; change -(-18 / 11 : ℝ) = 18 / 11; norm_num

theorem bdfStepCoeff_bdf3_one : bdfStepCoeff LinearMultistep.bdf3 1 = -(9 / 11) := by
  rw [bdfStepCoeff_apply]; change -(9 / 11 : ℝ) = -(9 / 11); norm_num

theorem bdfStepCoeff_bdf3_two : bdfStepCoeff LinearMultistep.bdf3 2 = 2 / 11 := by
  rw [bdfStepCoeff_apply]; change -(-2 / 11 : ℝ) = 2 / 11; norm_num

/-- Solution predicate for one $s$-step BDF time step `\eqref{eq:rte_scale_time_disc}` with
previous states `ψPrev` ($p = 0$ is $\psi^{(n-1)}$). -/
def IsBDFStepSolution {s : ℕ} (M : LinearMultistep s) (γ Δt ε : ℝ)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ) (ψPrev : Fin s → T3 → S2 → ℝ)
    (ψCurr : T3 → S2 → ℝ) : Prop :=
  (∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψCurr (x + toUnitAddTorus h) ω) 0) ∧
  (∀ x, Integrable (ψCurr x) sphereMeas) ∧
  ∀ x ω,
    ε * ψCurr x ω =
      ε * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω +
        (γ * Δt) *
          (-torusFDeriv (fun y ↦ ψCurr y ω) x (ω : E3) - (σ_t x / ε) * ψCurr x ω +
            (σ_t x / ε - ε * σ_a x) * angularAvg (ψCurr x) + ε * f x ω)

lemma isBDFStepSolution_def {s : ℕ} (M : LinearMultistep s) (γ Δt ε : ℝ)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ) (ψPrev : Fin s → T3 → S2 → ℝ)
    (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution M γ Δt ε σ_t σ_a f ψPrev ψCurr =
      ((∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψCurr (x + toUnitAddTorus h) ω) 0) ∧
      (∀ x, Integrable (ψCurr x) sphereMeas) ∧
      ∀ x ω,
        ε * ψCurr x ω =
          ε * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω +
            (γ * Δt) *
              (-torusFDeriv (fun y ↦ ψCurr y ω) x (ω : E3) - (σ_t x / ε) * ψCurr x ω +
                (σ_t x / ε - ε * σ_a x) * angularAvg (ψCurr x) + ε * f x ω)) := by
  rfl

lemma isBDFStepSolution_iff {s : ℕ} {M : LinearMultistep s} {γ Δt ε : ℝ}
    {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ} {ψPrev : Fin s → T3 → S2 → ℝ}
    {ψCurr : T3 → S2 → ℝ} :
    IsBDFStepSolution M γ Δt ε σ_t σ_a f ψPrev ψCurr ↔
      (∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψCurr (x + toUnitAddTorus h) ω) 0) ∧
      (∀ x, Integrable (ψCurr x) sphereMeas) ∧
      ∀ x ω,
        ε * ψCurr x ω =
          ε * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω +
            (γ * Δt) *
              (-torusFDeriv (fun y ↦ ψCurr y ω) x (ω : E3) - (σ_t x / ε) * ψCurr x ω +
                (σ_t x / ε - ε * σ_a x) * angularAvg (ψCurr x) + ε * f x ω) := by
  rfl

/-- Effective total cross-section $\sigma_{\mathrm{t}}^{(n)} =
\sigma_{\mathrm{t}} + \frac{\varepsilon^2}{\gamma \Delta t}$. -/
def effectiveSigmaT (σ_t : T3 → ℝ) (ε γ Δt : ℝ) (x : T3) : ℝ :=
  σ_t x + ε ^ 2 / (γ * Δt)

lemma effectiveSigmaT_def (σ_t : T3 → ℝ) (ε γ Δt : ℝ) :
    effectiveSigmaT σ_t ε γ Δt = fun x ↦ σ_t x + ε ^ 2 / (γ * Δt) := by rfl

@[simp, grind =]
lemma effectiveSigmaT_apply (σ_t : T3 → ℝ) (ε γ Δt : ℝ) (x : T3) :
    effectiveSigmaT σ_t ε γ Δt x = σ_t x + ε ^ 2 / (γ * Δt) := by rfl

/-- Effective absorption cross-section $\sigma_{\mathrm{a}}^{(n)} =
\sigma_{\mathrm{a}} + (\gamma \Delta t)^{-1}$, preserving the scaled scattering cross-section. -/
def effectiveSigmaA (σ_a : T3 → ℝ) (γ Δt : ℝ) (x : T3) : ℝ :=
  σ_a x + (γ * Δt)⁻¹

lemma effectiveSigmaA_def (σ_a : T3 → ℝ) (γ Δt : ℝ) :
    effectiveSigmaA σ_a γ Δt = fun x ↦ σ_a x + (γ * Δt)⁻¹ := by rfl

@[simp, grind =]
lemma effectiveSigmaA_apply (σ_a : T3 → ℝ) (γ Δt : ℝ) (x : T3) :
    effectiveSigmaA σ_a γ Δt x = σ_a x + (γ * Δt)⁻¹ := by rfl

/-- Effective source $f^{(n)} = f + \frac{1}{\gamma \Delta t} \sum_{p=1}^s
\beta_{s,p} \psi^{(n-p)}$. -/
def effectiveSource {s : ℕ} (M : LinearMultistep s) (γ Δt : ℝ)
    (f : T3 → S2 → ℝ) (ψPrev : Fin s → T3 → S2 → ℝ) (x : T3) (ω : S2) : ℝ :=
  f x ω + (γ * Δt)⁻¹ * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω

lemma effectiveSource_def {s : ℕ} (M : LinearMultistep s) (γ Δt : ℝ)
    (f : T3 → S2 → ℝ) (ψPrev : Fin s → T3 → S2 → ℝ) :
    effectiveSource M γ Δt f ψPrev =
      fun x ω ↦ f x ω + (γ * Δt)⁻¹ * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω := by
  rfl

@[simp, grind =]
lemma effectiveSource_apply {s : ℕ} (M : LinearMultistep s) (γ Δt : ℝ)
    (f : T3 → S2 → ℝ) (ψPrev : Fin s → T3 → S2 → ℝ) (x : T3) (ω : S2) :
    effectiveSource M γ Δt f ψPrev x ω =
      f x ω + (γ * Δt)⁻¹ * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω := by
  rfl

/-- Equivalence between one $s$-step BDF step and the rewritten steady-state form
`\eqref{eq:steady-state-equiv}`. -/
theorem isBDFStepSolution_iff_steady_equiv {s : ℕ} (M : LinearMultistep s)
    {γ Δt ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hΔt : 0 < Δt)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (ψPrev : Fin s → T3 → S2 → ℝ) (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution M γ Δt ε σ_t σ_a f ψPrev ψCurr ↔
      (∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψCurr (x + toUnitAddTorus h) ω) 0) ∧
      (∀ x, Integrable (ψCurr x) sphereMeas) ∧
      ∀ x ω,
        torusFDeriv (fun y ↦ ψCurr y ω) x (ω : E3) +
            (effectiveSigmaT σ_t ε γ Δt x / ε) * ψCurr x ω =
          (σ_t x / ε - ε * σ_a x) * angularAvg (ψCurr x) +
            ε * effectiveSource M γ Δt f ψPrev x ω := by
  have hγΔ : γ * Δt ≠ 0 := (mul_pos hγ hΔt).ne'
  have hεne : ε ≠ 0 := hε.ne'
  simp only [isBDFStepSolution_iff, effectiveSigmaT_apply, effectiveSource_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x ω ↦ ?_
  constructor <;> intro h
  · have h1 := congrArg (fun z ↦ (γ * Δt)⁻¹ * z) h
    field_simp [hγΔ, hεne] at h1 ⊢
    linarith
  · have h1 := congrArg (fun z ↦ (γ * Δt) * z) h
    field_simp [hγΔ, hεne] at h1 ⊢
    linarith

/-- Equivalence between one $s$-step BDF step and `IsSteadyRTESolution` with effective
cross-sections and source. -/
theorem isBDFStepSolution_iff_steady {s : ℕ} (M : LinearMultistep s)
    {γ Δt ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hΔt : 0 < Δt)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (ψPrev : Fin s → T3 → S2 → ℝ) (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution M γ Δt ε σ_t σ_a f ψPrev ψCurr ↔
      IsSteadyRTESolution ε (effectiveSigmaT σ_t ε γ Δt) (effectiveSigmaA σ_a γ Δt)
        (effectiveSource M γ Δt f ψPrev) ψCurr := by
  rw [isBDFStepSolution_iff_steady_equiv M hε hγ hΔt, isSteadyRTESolution_iff]
  have hγΔ : γ * Δt ≠ 0 := (mul_pos hγ hΔt).ne'
  have hεne : ε ≠ 0 := hε.ne'
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x ω ↦ ?_
  have hcoeff :
      effectiveSigmaT σ_t ε γ Δt x / ε - ε * effectiveSigmaA σ_a γ Δt x =
        σ_t x / ε - ε * σ_a x := by
    simp only [effectiveSigmaT_apply, effectiveSigmaA_apply]
    field_simp [hγΔ, hεne]
    ring
  rw [hcoeff]

/-- Adding $\varepsilon^2 / (\gamma \Delta t)$ to $\sigma_{\mathrm{t}}$ does not decrease
$\sigma_{\mathrm{s},\varepsilon}$ when $\gamma \Delta t \ge 0$. -/
theorem effectiveSigmaT_scatt_ge (σ_t σ_a : T3 → ℝ) {ε γ Δt : ℝ} (hγΔ : 0 ≤ γ * Δt) (x : T3) :
    sigmaScattEps σ_t σ_a ε x ≤ sigmaScattEps (effectiveSigmaT σ_t ε γ Δt) σ_a ε x := by
  simp only [sigmaScattEps_apply, effectiveSigmaT_apply]
  have hnn : 0 ≤ ε ^ 2 / (γ * Δt) := div_nonneg (sq_nonneg ε) hγΔ
  linarith

/-- Jointly shifting $(\sigma_{\mathrm{t}}, \sigma_{\mathrm{a}})$ preserves
$\sigma_{\mathrm{s},\varepsilon}$ identically. -/
theorem effectiveSigmaT_effectiveSigmaA_scatt_eq (σ_t σ_a : T3 → ℝ) (ε γ Δt : ℝ) (x : T3) :
    sigmaScattEps (effectiveSigmaT σ_t ε γ Δt) (effectiveSigmaA σ_a γ Δt) ε x =
      sigmaScattEps σ_t σ_a ε x := by
  simp only [sigmaScattEps_apply, effectiveSigmaT_apply, effectiveSigmaA_apply, div_eq_mul_inv]
  ring

/-- `RTEStandingAssumptions` is preserved by the BDF effective parameters whenever previous steps
belong to $L^2(\mathbb{T}^3 \times \mathbb{S}^2)$. -/
theorem RTEStandingAssumptions.bdfEffective {s : ℕ} (M : LinearMultistep s)
    {ε γ Δt : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) (hγ : 0 < γ) (hΔt : 0 < Δt)
    {ψPrev : Fin s → T3 → S2 → ℝ}
    (hPrev : ∀ p : Fin s, MemLp (Function.uncurry (ψPrev p)) 2 (volume.prod sphereMeas)) :
    RTEStandingAssumptions ε (effectiveSigmaT σ_t ε γ Δt) (effectiveSigmaA σ_a γ Δt)
      (effectiveSource M γ Δt f ψPrev) where
  eps_pos := h.eps_pos
  eps_lt_one := h.eps_lt_one
  sigmaT_memLp_top := by
    have heq : effectiveSigmaT σ_t ε γ Δt = σ_t + fun _ ↦ ε ^ 2 / (γ * Δt) := rfl
    rw [heq]
    exact h.sigmaT_memLp_top.add (memLp_const _)
  sigmaA_memLp_top := by
    have heq : effectiveSigmaA σ_a γ Δt = σ_a + fun _ ↦ (γ * Δt)⁻¹ := rfl
    rw [heq]
    exact h.sigmaA_memLp_top.add (memLp_const _)
  sigmaS_pos_bound := by
    obtain ⟨σs_min, hs_pos, hs_ae⟩ := h.sigmaS_pos_bound
    refine ⟨σs_min, hs_pos, ?_⟩
    filter_upwards [hs_ae] with x hs
    rwa [effectiveSigmaT_effectiveSigmaA_scatt_eq σ_t σ_a ε γ Δt x]
  sigmaA_pos_bound := by
    obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
    have hinv : 0 ≤ (γ * Δt)⁻¹ := inv_nonneg.mpr (mul_pos hγ hΔt).le
    refine ⟨σa_min, ha_pos, ?_⟩
    filter_upwards [ha_ae] with x ha
    simp only [effectiveSigmaA_apply]
    linarith
  source_memLp_two := by
    have hsum :
        MemLp (fun q : T3 × S2 ↦
          ∑ p : Fin s, bdfStepCoeff M p * Function.uncurry (ψPrev p) q) 2
          (volume.prod sphereMeas) :=
      memLp_finsetSum Finset.univ fun p _ ↦ (hPrev p).const_mul (bdfStepCoeff M p)
    have hscaled := hsum.const_mul (γ * Δt)⁻¹
    have heq : Function.uncurry (effectiveSource M γ Δt f ψPrev) =
        fun q : T3 × S2 ↦
          Function.uncurry f q +
            (γ * Δt)⁻¹ * ∑ p : Fin s, bdfStepCoeff M p * Function.uncurry (ψPrev p) q := by
      ext ⟨x, ω⟩
      simp [Function.uncurry, effectiveSource_apply]
    rw [heq]
    exact h.source_memLp_two.add hscaled

/-- Bridge connecting `IsBDFStepSolution` to `LinearMultistep.multistepDefect` for any
normalized implicit BDF method ($\alpha_s = 1$, $\beta_j = 0$ for $j < s$) with time step
$\Delta t > 0$. -/
theorem isBDFStepSolution_iff_multistepDefect {s : ℕ} (M : LinearMultistep s)
    (hNorm : M.IsNormalized) (hPastBeta : ∀ j : Fin s, M.beta j.castSucc = 0)
    {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (ψPrev : Fin s → T3 → S2 → ℝ) (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution M (bdfGamma M) Δt ε σ_t σ_a f ψPrev ψCurr ↔
      (∀ x ω, DifferentiableAt ℝ (fun h : E3 ↦ ψCurr (x + toUnitAddTorus h) ω) 0) ∧
      (∀ x, Integrable (ψCurr x) sphereMeas) ∧
      ∀ x ω,
        M.multistepDefect
          (fun τ ↦ if h : ∃ j : Fin s, τ = (j : ℝ) * Δt then
            ψPrev (Fin.rev h.choose) x ω else ψCurr x ω)
          (fun _ ↦ ε⁻¹ * (-torusFDeriv (fun y ↦ ψCurr y ω) x (ω : E3) -
            (σ_t x / ε) * ψCurr x ω +
            (σ_t x / ε - ε * σ_a x) * angularAvg (ψCurr x) + ε * f x ω))
          0 Δt = 0 := by
  classical
  simp only [isBDFStepSolution_iff, LinearMultistep.multistepDefect_apply, zero_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x ω ↦ ?_
  set rhs : ℝ :=
    -torusFDeriv (fun y ↦ ψCurr y ω) x (ω : E3) - (σ_t x / ε) * ψCurr x ω +
      (σ_t x / ε - ε * σ_a x) * angularAvg (ψCurr x) + ε * f x ω
  let y : ℝ → ℝ := fun τ ↦
    if h : ∃ j : Fin s, τ = (j : ℝ) * Δt then ψPrev (Fin.rev h.choose) x ω else ψCurr x ω
  have hy_past (j : Fin s) : y (((j.castSucc : Fin (s + 1)) : ℝ) * Δt) =
      ψPrev (Fin.rev j) x ω := by
    have hex : ∃ k : Fin s, (((j.castSucc : Fin (s + 1)) : ℕ) : ℝ) * Δt = (k : ℝ) * Δt :=
      ⟨j, rfl⟩
    dsimp only [y]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hmul : (hex.choose : ℝ) * Δt = (j : ℝ) * Δt := hex.choose_spec.symm
    have hnat : (hex.choose : ℕ) = j :=
      Nat.cast_injective (mul_right_cancel₀ hΔt.ne' hmul)
    rw [Fin.ext hnat]
  have hy_curr : y (((Fin.last s : Fin (s + 1)) : ℝ) * Δt) = ψCurr x ω := by
    have hno : ¬ ∃ k : Fin s, (((Fin.last s : Fin (s + 1)) : ℕ) : ℝ) * Δt = (k : ℝ) * Δt := by
      rintro ⟨k, hk⟩
      have hnat : s = k := Nat.cast_injective (mul_right_cancel₀ hΔt.ne' hk)
      exact absurd hnat (Nat.ne_of_gt k.isLt)
    dsimp only [y]
    rw [dite_eq_right_of_eq_false (eq_false hno)]
  have hsum :
      (∑ j : Fin (s + 1),
        (M.alpha j • y ((j : ℝ) * Δt) - (Δt * M.beta j) • (ε⁻¹ * rhs))) =
      ψCurr x ω - (∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω) -
        (bdfGamma M * Δt) * (ε⁻¹ * rhs) := by
    rw [Fin.sum_univ_castSucc]
    have hpast :
        (∑ j : Fin s,
          (M.alpha j.castSucc • y (((j.castSucc : Fin (s + 1)) : ℝ) * Δt) -
            (Δt * M.beta j.castSucc) • (ε⁻¹ * rhs))) =
        -(∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω) := by
      have hterm (j : Fin s) :
          M.alpha j.castSucc • y (((j.castSucc : Fin (s + 1)) : ℝ) * Δt) -
            (Δt * M.beta j.castSucc) • (ε⁻¹ * rhs) =
          -(bdfStepCoeff M (Fin.rev j) * ψPrev (Fin.rev j) x ω) := by
        rw [hy_past j, hPastBeta j, mul_zero, zero_smul, sub_zero, smul_eq_mul,
          bdfStepCoeff_apply, Fin.rev_rev, neg_mul, neg_neg]
      simp_rw [hterm, Finset.sum_neg_distrib]
      congr 1
      exact Equiv.sum_comp Fin.revPerm (fun p : Fin s ↦ bdfStepCoeff M p * ψPrev p x ω)
    rw [hpast, hy_curr, LinearMultistep.isNormalized_iff.mp hNorm, one_smul, smul_eq_mul,
      bdfGamma_def, mul_comm Δt (M.beta (Fin.last s))]
    ring
  change _ ↔ (∑ j : Fin (s + 1),
    (M.alpha j • y ((j : ℝ) * Δt) - (Δt * M.beta j) • (ε⁻¹ * rhs))) = 0
  rw [hsum]
  have hεne : ε ≠ 0 := hε.ne'
  constructor <;> intro h
  · have hmul : ε * (ψCurr x ω - ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω -
        bdfGamma M * Δt * (ε⁻¹ * rhs)) = 0 := by
      calc ε * (ψCurr x ω - ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω -
              bdfGamma M * Δt * (ε⁻¹ * rhs))
          = ε * ψCurr x ω - (ε * ∑ p : Fin s, bdfStepCoeff M p * ψPrev p x ω +
              bdfGamma M * Δt * rhs) := by field_simp [hεne]; ring
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_eq_zero.mp hmul).resolve_left hεne
  · have hmul := congrArg (fun z ↦ ε * z) h
    simp only [mul_zero] at hmul
    field_simp [hεne] at hmul
    linarith

theorem isBDFStepSolution_bdf1_iff_steady {Δt ε : ℝ} (hε : 0 < ε) (hΔt : 0 < Δt)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (ψPrev : Fin 1 → T3 → S2 → ℝ) (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution LinearMultistep.bdf1 (bdfGamma LinearMultistep.bdf1) Δt ε
        σ_t σ_a f ψPrev ψCurr ↔
      IsSteadyRTESolution ε (effectiveSigmaT σ_t ε 1 Δt) (effectiveSigmaA σ_a 1 Δt)
        (fun x ω ↦ f x ω + Δt⁻¹ * ψPrev 0 x ω) ψCurr := by
  rw [isBDFStepSolution_iff_steady LinearMultistep.bdf1 hε (by simp) hΔt]
  simp only [bdfGamma_bdf1, effectiveSource_def, Fin.sum_univ_one, bdfStepCoeff_bdf1_zero,
    one_mul]

theorem isBDFStepSolution_bdf2_iff_steady {Δt ε : ℝ} (hε : 0 < ε) (hΔt : 0 < Δt)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (ψPrev : Fin 2 → T3 → S2 → ℝ) (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution LinearMultistep.bdf2 (bdfGamma LinearMultistep.bdf2) Δt ε
        σ_t σ_a f ψPrev ψCurr ↔
      IsSteadyRTESolution ε (effectiveSigmaT σ_t ε (2 / 3) Δt)
        (effectiveSigmaA σ_a (2 / 3) Δt)
        (fun x ω ↦ f x ω + ((2 / 3 : ℝ) * Δt)⁻¹ *
          ((4 / 3 : ℝ) * ψPrev 0 x ω - (1 / 3 : ℝ) * ψPrev 1 x ω)) ψCurr := by
  rw [isBDFStepSolution_iff_steady LinearMultistep.bdf2 hε (by norm_num) hΔt]
  simp only [bdfGamma_bdf2, effectiveSource_def, Fin.sum_univ_two, Fin.isValue,
    bdfStepCoeff_bdf2_zero, bdfStepCoeff_bdf2_one]
  refine iff_of_eq ?_
  congr 1; ext x ω; ring

theorem isBDFStepSolution_bdf3_iff_steady {Δt ε : ℝ} (hε : 0 < ε) (hΔt : 0 < Δt)
    (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (ψPrev : Fin 3 → T3 → S2 → ℝ) (ψCurr : T3 → S2 → ℝ) :
    IsBDFStepSolution LinearMultistep.bdf3 (bdfGamma LinearMultistep.bdf3) Δt ε
        σ_t σ_a f ψPrev ψCurr ↔
      IsSteadyRTESolution ε (effectiveSigmaT σ_t ε (6 / 11) Δt)
        (effectiveSigmaA σ_a (6 / 11) Δt)
        (fun x ω ↦ f x ω + ((6 / 11 : ℝ) * Δt)⁻¹ *
          ((18 / 11 : ℝ) * ψPrev 0 x ω - (9 / 11 : ℝ) * ψPrev 1 x ω +
            (2 / 11 : ℝ) * ψPrev 2 x ω)) ψCurr := by
  rw [isBDFStepSolution_iff_steady LinearMultistep.bdf3 hε (by norm_num) hΔt]
  simp only [bdfGamma_bdf3, effectiveSource_def, Fin.sum_univ_three, Fin.isValue,
    bdfStepCoeff_bdf3_zero, bdfStepCoeff_bdf3_one, bdfStepCoeff_bdf3_two]
  refine iff_of_eq ?_
  congr 1; ext x ω; ring

end Papers.arxiv_2404_10159
