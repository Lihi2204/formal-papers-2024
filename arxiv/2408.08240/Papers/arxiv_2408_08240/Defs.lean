module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fractional Ornstein–Uhlenbeck Process: Definitions, Gaussianity, and Hitting Times

This module formalizes the foundational definitions, pathwise formulas, Gaussian process
properties, hitting-time event inclusions, and linear `H = 1` benchmark model for
`main.tex` (arXiv:2408.08240v1) under standard Lean axioms:

1. **Pathwise fractional Ornstein–Uhlenbeck process**: defines `fracOrnsteinUhlenbeck` and
   `fracOrnsteinUhlenbeckStd` (`λ = 1, x₀ = 0`) via `ProbabilityTheory.ornsteinUhlenbeckPathwise`,
   proving sample-path continuity, Cheridito–Kawaguchi–Maejima integration by parts, and unique
   continuous solution of the pathwise Langevin integral equation.
2. **Pathwise supremum inequalities**: defines `processAbsRunningMax` and proves both the forward
   absolute-supremum estimate `\eqref{est_for_X}` and its pathwise converse domination bound
   `ε * B_t ≤ (1 + T) * sup_{s ∈ [0, T]} X^ε_s`.
3. **Gaussianity, measurability, and centeredness**: via equidistant `L²(P)` Riemann sums and
   characteristic functions, proves `IsGaussianProcess (fracOrnsteinUhlenbeck lam ε x₀ B) P`,
   `L²`-integrability, and zero mean for `fracOrnsteinUhlenbeckStd` from any
   `IsFractionalBrownianMotion H B P` (`0 < H`), plus `AEMeasurable` of running maxima.
4. **Hitting time `τ_u` and event relations**: defines `hittingTimeFOU` via
   `ProbabilityTheory.levelPassageTime`, proves `{sup_{[0, T]} X_t > u} ⊆ {τ_u < T} ⊆
   {sup_{[0, T]} X_t ≥ u}` (`0 < T`), constructs an explicit continuous fOU witness showing strict
   inclusion on paths attaining `u` without exceeding `u`, and proves probability upper-bound
   transfer from `{sup > v}` (`v < u`) to `{τ_u < T}`.
5. **Closed-form `H = 1` linear fBM model**: defines `linearFbm`, verifies
   `IsFractionalBrownianMotion 1 linearFbm (gaussianReal 0 1)`, evaluates `fracOrnsteinUhlenbeckStd`
   and its running maximum and expectation in closed form, and identifies `{τ_u < T}` with
   `{sup_{[0, T]} X^ε_t > u} = Ioi (u / (ε * (1 - exp (-T))))`.

## Main declarations

* `Papers.«arxiv-2408.08240».fracOrnsteinUhlenbeck`,
  `Papers.«arxiv-2408.08240».fracOrnsteinUhlenbeckStd`,
  `Papers.«arxiv-2408.08240».fracOrnsteinUhlenbeck_eq_ibp`,
  `Papers.«arxiv-2408.08240».fracOrnsteinUhlenbeckStd_eq_ibp`,
  `Papers.«arxiv-2408.08240».existsUnique_continuous_fracOrnsteinUhlenbeck_langevin`.
* `Papers.«arxiv-2408.08240».processAbsRunningMax`,
  `Papers.«arxiv-2408.08240».processAbsRunningMax_fracOrnsteinUhlenbeckStd_le`,
  `Papers.«arxiv-2408.08240».processRunningMax_fracOrnsteinUhlenbeckStd_le`,
  `Papers.«arxiv-2408.08240».mul_le_one_add_mul_processRunningMax_fracOrnsteinUhlenbeckStd`,
  `Papers.«arxiv-2408.08240».mul_processRunningMax_le_one_add_mul_processRunningMax_fracOUStd`.
* `Papers.«arxiv-2408.08240».isGaussianProcess_fracOrnsteinUhlenbeck`,
  `Papers.«arxiv-2408.08240».isGaussianProcess_fracOrnsteinUhlenbeckStd`,
  `Papers.«arxiv-2408.08240».integral_fracOrnsteinUhlenbeck`,
  `Papers.«arxiv-2408.08240».integral_fracOrnsteinUhlenbeckStd_eq_zero`,
  `Papers.«arxiv-2408.08240».aemeasurable_processRunningMax`.
* `Papers.«arxiv-2408.08240».hittingTimeFOU`,
  `Papers.«arxiv-2408.08240».lt_processRunningMax_subset_hittingTimeFOU_lt`,
  `Papers.«arxiv-2408.08240».hittingTimeFOU_lt_subset_le_processRunningMax`,
  `Papers.«arxiv-2408.08240».exists_continuous_hittingTimeFOU_lt_and_processRunningMax_le`,
  `Papers.«arxiv-2408.08240».measureReal_hittingTimeFOU_lt_le_of_forall_lt`.
* `Papers.«arxiv-2408.08240».linearFbm`,
  `Papers.«arxiv-2408.08240».isFractionalBrownianMotion_linearFbm`,
  `Papers.«arxiv-2408.08240».fracOrnsteinUhlenbeckStd_linearFbm`,
  `Papers.«arxiv-2408.08240».processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm`,
  `Papers.«arxiv-2408.08240».integral_processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm`,
  `Papers.«arxiv-2408.08240».hittingTimeFOU_lt_linearFbm_eq_lt_processRunningMax`.

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * `\section{Introduction}` (lines 143–156): `fracOrnsteinUhlenbeck`,
    `fracOrnsteinUhlenbeckStd`, `fracOrnsteinUhlenbeck_eq_ibp`, `fracOrnsteinUhlenbeckStd_eq_ibp`,
    `fracOrnsteinUhlenbeck_eq_langevin_integral`,
    `existsUnique_continuous_fracOrnsteinUhlenbeck_langevin`, `hittingTimeFOU`,
    `lt_processRunningMax_subset_hittingTimeFOU_lt`,
    `hittingTimeFOU_lt_subset_le_processRunningMax`.
  * `\eqref{est_for_X}` (lines 244–253): `processAbsRunningMax`,
    `processAbsRunningMax_fracOrnsteinUhlenbeckStd_le`,
    `processRunningMax_fracOrnsteinUhlenbeckStd_le`.

-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Pathwise fractional Ornstein–Uhlenbeck process -/

section PathwiseFOU

variable {Ω : Type*}

/-- The pathwise **fractional Ornstein–Uhlenbeck process** solving
`dX_t = -lam * X_t dt + ε dB_t` with initial condition `X_0 = x₀`, defined via
`ProbabilityTheory.ornsteinUhlenbeckPathwise`. -/
noncomputable def fracOrnsteinUhlenbeck (lam ε x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ProbabilityTheory.ornsteinUhlenbeckPathwise lam 0 ε x₀ B t ω

/-- Definitional function equality for `fracOrnsteinUhlenbeck`. -/
theorem fracOrnsteinUhlenbeck_def (lam ε x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    fracOrnsteinUhlenbeck lam ε x₀ B =
      ProbabilityTheory.ornsteinUhlenbeckPathwise lam 0 ε x₀ B := rfl

/-- Pointwise evaluation formula for `fracOrnsteinUhlenbeck`. -/
@[simp, grind =]
theorem fracOrnsteinUhlenbeck_apply (lam ε x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fracOrnsteinUhlenbeck lam ε x₀ B t ω =
      Real.exp (-lam * (t : ℝ)) * x₀ + ε * (B t ω - B 0 ω) -
        lam * ε * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-lam * ((t : ℝ) - s)) * (B s.toNNReal ω - B 0 ω) := by
  simp [fracOrnsteinUhlenbeck]

/-- Equivalence between `fracOrnsteinUhlenbeck` and `ornsteinUhlenbeckPathwise`. -/
theorem fracOrnsteinUhlenbeck_eq_ornsteinUhlenbeckPathwise (lam ε x₀ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fracOrnsteinUhlenbeck lam ε x₀ B t ω =
      ProbabilityTheory.ornsteinUhlenbeckPathwise lam 0 ε x₀ B t ω := rfl

/-- At initial time `t = 0`, `fracOrnsteinUhlenbeck` equals `x₀`. -/
theorem fracOrnsteinUhlenbeck_zero (lam ε x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fracOrnsteinUhlenbeck lam ε x₀ B 0 ω = x₀ := by simp

/-- The **standard fractional Ornstein–Uhlenbeck process** with mean-reversion rate `lam = 1`,
initial state `x₀ = 0`, and noise intensity `ε`. -/
noncomputable def fracOrnsteinUhlenbeckStd (ε : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  fracOrnsteinUhlenbeck 1 ε 0 B t ω

/-- Definitional function equality for `fracOrnsteinUhlenbeckStd`. -/
theorem fracOrnsteinUhlenbeckStd_def (ε : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    fracOrnsteinUhlenbeckStd ε B = fracOrnsteinUhlenbeck 1 ε 0 B := rfl

/-- Pointwise evaluation formula for `fracOrnsteinUhlenbeckStd`. -/
@[simp, grind =]
theorem fracOrnsteinUhlenbeckStd_apply (ε : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fracOrnsteinUhlenbeckStd ε B t ω =
      ε * (B t ω - B 0 ω) -
        ε * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (s - (t : ℝ)) * (B s.toNNReal ω - B 0 ω) := by
  simp [fracOrnsteinUhlenbeckStd]

/-- At initial time `t = 0`, `fracOrnsteinUhlenbeckStd` equals `0`. -/
theorem fracOrnsteinUhlenbeckStd_zero (ε : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fracOrnsteinUhlenbeckStd ε B 0 ω = 0 := by simp

/-- Sample-path continuity of `fracOrnsteinUhlenbeck` from path continuity of `B`. -/
theorem continuous_fracOrnsteinUhlenbeck (lam ε x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (B · ω)) :
    Continuous (fracOrnsteinUhlenbeck lam ε x₀ B · ω) :=
  ProbabilityTheory.continuous_ornsteinUhlenbeckPathwise lam 0 ε x₀ hB

/-- Sample-path continuity of `fracOrnsteinUhlenbeckStd` from path continuity of `B`. -/
theorem continuous_fracOrnsteinUhlenbeckStd (ε : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (B · ω)) :
    Continuous (fracOrnsteinUhlenbeckStd ε B · ω) :=
  continuous_fracOrnsteinUhlenbeck 1 ε 0 hB

/-- **Cheridito–Kawaguchi–Maejima integration-by-parts representation** of
`fracOrnsteinUhlenbeck` whenever the driving path starts at `B 0 ω = 0`. -/
theorem fracOrnsteinUhlenbeck_eq_ibp (lam ε x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB0 : B 0 ω = 0) (t : ℝ≥0) :
    fracOrnsteinUhlenbeck lam ε x₀ B t ω =
      Real.exp (-lam * (t : ℝ)) * x₀ + ε * B t ω -
        lam * ε * Real.exp (-lam * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (lam * s) * B s.toNNReal ω := by
  rw [fracOrnsteinUhlenbeck_apply]
  have hint :
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) * (B s.toNNReal ω - B 0 ω)) =
        Real.exp (-lam * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (lam * s) * B s.toNNReal ω := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hB0, sub_zero, show Real.exp (-lam * ((t : ℝ) - s)) =
      Real.exp (-lam * (t : ℝ)) * Real.exp (lam * s) by rw [← Real.exp_add]; congr 1; ring,
      mul_assoc]
  rw [hint, hB0, sub_zero]; ring

/-- **Integration-by-parts representation** of `fracOrnsteinUhlenbeckStd` when `B 0 ω = 0`. -/
theorem fracOrnsteinUhlenbeckStd_eq_ibp (ε : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB0 : B 0 ω = 0) (t : ℝ≥0) :
    fracOrnsteinUhlenbeckStd ε B t ω =
      ε * (B t ω - Real.exp (-(t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω) := by
  have h := fracOrnsteinUhlenbeck_eq_ibp 1 ε 0 hB0 t
  change fracOrnsteinUhlenbeckStd ε B t ω = _ at h
  simp only [mul_zero, neg_mul, one_mul] at h; rw [h]; ring

/-- **Pathwise integral Langevin equation**: for every continuous driving trajectory `B · ω`,
`fracOrnsteinUhlenbeck` solves
`X_t = x₀ - lam * ∫_0^t X_s ds + ε * (B_t - B_0)`. -/
theorem fracOrnsteinUhlenbeck_eq_langevin_integral (lam ε x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (B · ω)) (t : ℝ≥0) :
    fracOrnsteinUhlenbeck lam ε x₀ B t ω =
      x₀ - lam * (∫ s in (0 : ℝ)..(t : ℝ), fracOrnsteinUhlenbeck lam ε x₀ B s.toNNReal ω) +
        ε * (B t ω - B 0 ω) := by
  simpa [fracOrnsteinUhlenbeck_eq_ornsteinUhlenbeckPathwise] using
    ProbabilityTheory.ornsteinUhlenbeckPathwise_eq_integral lam 0 ε x₀ hB t

/-- **Pathwise integral Langevin equation** for `fracOrnsteinUhlenbeckStd`. -/
theorem fracOrnsteinUhlenbeckStd_eq_langevin_integral (ε : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (B · ω)) (t : ℝ≥0) :
    fracOrnsteinUhlenbeckStd ε B t ω =
      -(∫ s in (0 : ℝ)..(t : ℝ), fracOrnsteinUhlenbeckStd ε B s.toNNReal ω) +
        ε * (B t ω - B 0 ω) := by
  have h := fracOrnsteinUhlenbeck_eq_langevin_integral 1 ε 0 hB t
  rw [← fracOrnsteinUhlenbeckStd_def] at h; linarith

/-- **Existence and uniqueness of the continuous pathwise Langevin solution**: for any continuous
driving trajectory `B · ω`, `fracOrnsteinUhlenbeck lam ε x₀ B · ω` is the unique continuous
function on `ℝ≥0` satisfying the integral Langevin equation. -/
theorem existsUnique_continuous_fracOrnsteinUhlenbeck_langevin (lam ε x₀ : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (B · ω)) :
    ∃! Y : ℝ≥0 → ℝ, Continuous Y ∧
      ∀ t : ℝ≥0, Y t =
        x₀ - lam * (∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal) + ε * (B t ω - B 0 ω) := by
  simpa only [sub_zero] using
    ProbabilityTheory.existsUnique_continuous_langevin_integral_eq lam 0 ε x₀ hB

end PathwiseFOU

/-! ### 2. Pathwise Supremum Inequalities -/

section SupremumInequalities

variable {Ω : Type*}

/-- **Absolute running maximum** `sup_{t ∈ [0, T]} |X_t(ω)|` of a real process `X` over
`Icc 0 T`. -/
noncomputable def processAbsRunningMax (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ProbabilityTheory.processRunningMax (fun t ω' ↦ |X t ω'|) T ω

/-- Definitional unfolding of `processAbsRunningMax`. -/
theorem processAbsRunningMax_def (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processAbsRunningMax X T ω =
      ProbabilityTheory.processRunningMax (fun t ω' ↦ |X t ω'|) T ω := rfl

/-- At horizon `T = 0`, `processAbsRunningMax X 0 ω` equals `|X 0 ω|`. -/
@[simp, grind =]
theorem processAbsRunningMax_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    processAbsRunningMax X 0 ω = |X 0 ω| := by simp [processAbsRunningMax_def]

/-- Pointwise bound `|X t ω| ≤ processAbsRunningMax X T ω` for `t ∈ Icc 0 T` on a continuous
path. -/
theorem le_processAbsRunningMax_of_mem_Icc {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {t T : ℝ≥0} (ht : t ∈ Icc 0 T) :
    |X t ω| ≤ processAbsRunningMax X T ω := by
  rw [processAbsRunningMax_def]
  exact ProbabilityTheory.le_processRunningMax_of_mem_Icc (X := fun t ω' ↦ |X t ω'|) hcont.abs ht

/-- Attainment of `processAbsRunningMax X T ω` at some `t ∈ Icc 0 T` on a continuous path. -/
theorem exists_mem_Icc_eq_processAbsRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    ∃ t ∈ Icc 0 T, |X t ω| = processAbsRunningMax X T ω := by
  rw [processAbsRunningMax_def]
  exact ProbabilityTheory.exists_mem_Icc_eq_processRunningMax (X := fun t ω' ↦ |X t ω'|)
    hcont.abs T

/-- Upper-bound characterization `processAbsRunningMax X T ω ≤ a ↔ ∀ t ∈ Icc 0 T, |X t ω| ≤ a`
on a continuous path. -/
theorem processAbsRunningMax_le_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (a : ℝ) :
    processAbsRunningMax X T ω ≤ a ↔ ∀ t ∈ Icc 0 T, |X t ω| ≤ a :=
  ProbabilityTheory.processRunningMax_le_iff hcont.abs T a

/-- On a continuous path, `processAbsRunningMax X T ω` is nonnegative. -/
theorem processAbsRunningMax_nonneg {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    0 ≤ processAbsRunningMax X T ω :=
  (abs_nonneg _).trans (le_processAbsRunningMax_of_mem_Icc hcont ⟨le_rfl, bot_le⟩)

/-- Domination of the running maximum by the absolute running maximum on continuous paths. -/
theorem processRunningMax_le_processAbsRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    ProbabilityTheory.processRunningMax X T ω ≤ processAbsRunningMax X T ω := by
  obtain ⟨t, ht, heq⟩ := ProbabilityTheory.exists_mem_Icc_eq_processRunningMax hcont T
  rw [← heq]; exact (le_abs_self _).trans (le_processAbsRunningMax_of_mem_Icc hcont ht)

/-- Borel measurability of `processAbsRunningMax X T` whenever each `X t` is measurable and
sample paths are everywhere continuous. -/
@[fun_prop]
theorem measurable_processAbsRunningMax {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) :
    Measurable (processAbsRunningMax X T) :=
  ProbabilityTheory.measurable_processRunningMax (fun t ↦ continuous_abs.measurable.comp (hmeas t))
    (fun ω ↦ (hcont ω).abs) T

/-- **Pathwise absolute-supremum estimate for `fracOrnsteinUhlenbeckStd`**: for `0 ≤ ε` and a
continuous path `B · ω` with `B 0 ω = 0`,
`sup_{t ∈ [0, T]} |X^ε_t(ω)| ≤ ε * sup_{t ∈ [0, T]} |B_t(ω)| + ε * ∫_0^T |B_u(ω)| du`. -/
theorem processAbsRunningMax_fracOrnsteinUhlenbeckStd_le {ε : ℝ} (hε : 0 ≤ ε)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (B · ω)) (hB0 : B 0 ω = 0) (T : ℝ≥0) :
    processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ≤
      ε * processAbsRunningMax B T ω + ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := by
  rw [processAbsRunningMax_le_iff (continuous_fracOrnsteinUhlenbeckStd ε hB) T]
  intro t ht
  rw [fracOrnsteinUhlenbeckStd_eq_ibp ε hB0 t, abs_mul, abs_of_nonneg hε]
  have hsub :
      |B t ω - Real.exp (-(t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| ≤
        |B t ω| + Real.exp (-(t : ℝ)) *
          |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| := by
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_sub (B t ω)
      (Real.exp (-(t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω)
  have hint_abs :
      |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| ≤
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * |B s.toNNReal ω| := by
    calc |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω|
        ≤ ∫ s in (0 : ℝ)..(t : ℝ), |Real.exp s * B s.toNNReal ω| :=
          intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg
      _ = ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * |B s.toNNReal ω| :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcont_abs : Continuous fun s : ℝ ↦ |B s.toNNReal ω| :=
    (hB.comp continuous_real_toNNReal).abs
  have hint_exp :
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * |B s.toNNReal ω| ≤
        Real.exp (t : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on t.coe_nonneg
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (abs_nonneg _)
  have hint_mono :
      ∫ u in (0 : ℝ)..(t : ℝ), |B u.toNNReal ω| ≤
        ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| :=
    intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg
      (NNReal.coe_le_coe.mpr ht.2) (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hcont_abs.intervalIntegrable _ _)
  have hbound :
      Real.exp (-(t : ℝ)) * |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| ≤
        ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := by
    calc Real.exp (-(t : ℝ)) * |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω|
        ≤ Real.exp (-(t : ℝ)) *
            (Real.exp (t : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω|) :=
          mul_le_mul_of_nonneg_left (hint_abs.trans hint_exp) (Real.exp_pos _).le
      _ = ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω| := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := hint_mono
  have hB_le : |B t ω| ≤ processAbsRunningMax B T ω := le_processAbsRunningMax_of_mem_Icc hB ht
  nlinarith

/-- **Pathwise running-maximum estimate for `fracOrnsteinUhlenbeckStd`**: for `0 ≤ ε` and a
continuous path `B · ω` with `B 0 ω = 0`,
`sup_{t ∈ [0, T]} X^ε_t(ω) ≤ ε * sup_{t ∈ [0, T]} |B_t(ω)| + ε * ∫_0^T |B_u(ω)| du`. -/
theorem processRunningMax_fracOrnsteinUhlenbeckStd_le {ε : ℝ} (hε : 0 ≤ ε)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (B · ω)) (hB0 : B 0 ω = 0) (T : ℝ≥0) :
    ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ≤
      ε * processAbsRunningMax B T ω + ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| :=
  (processRunningMax_le_processAbsRunningMax (continuous_fracOrnsteinUhlenbeckStd ε hB) T).trans
    (processAbsRunningMax_fracOrnsteinUhlenbeckStd_le hε hB hB0 T)

/-- **Converse pathwise domination bound**: for any continuous path `B · ω` with `B 0 ω = 0`
and any `t ≤ T`, `ε * B t ω ≤ (1 + T) * sup_{s ∈ [0, T]} X^ε_s(ω)`. -/
theorem mul_le_one_add_mul_processRunningMax_fracOrnsteinUhlenbeckStd (ε : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (B · ω)) (hB0 : B 0 ω = 0)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ε * B t ω ≤
      (1 + (T : ℝ)) * ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω := by
  let X := fracOrnsteinUhlenbeckStd ε B
  let M : ℝ := ProbabilityTheory.processRunningMax X T ω
  have hXc : Continuous (X · ω) := continuous_fracOrnsteinUhlenbeckStd ε hB
  have hM0 : 0 ≤ M := by
    simpa only [X, fracOrnsteinUhlenbeckStd_zero] using
      ProbabilityTheory.le_processRunningMax_of_mem_Icc hXc
        (⟨le_rfl, bot_le⟩ : (0 : ℝ≥0) ∈ Icc 0 T)
  have hXt : X t ω ≤ M := ProbabilityTheory.le_processRunningMax_of_mem_Icc hXc ⟨bot_le, ht⟩
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), X s.toNNReal ω) ≤ (T : ℝ) * M := by
    have hint_le : (∫ s in (0 : ℝ)..(t : ℝ), X s.toNNReal ω) ≤ ∫ _ in (0 : ℝ)..(t : ℝ), M :=
      intervalIntegral.integral_mono_on t.coe_nonneg
        ((hXc.comp continuous_real_toNNReal).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s hs ↦
        ProbabilityTheory.le_processRunningMax_of_mem_Icc hXc
          ⟨bot_le, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    exact hint_le.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hM0)
  have hlangevin := fracOrnsteinUhlenbeckStd_eq_langevin_integral ε hB t
  rw [hB0, sub_zero] at hlangevin
  have hεB : ε * B t ω = X t ω + ∫ s in (0 : ℝ)..(t : ℝ), X s.toNNReal ω := by
    change X t ω = -(∫ s in (0 : ℝ)..(t : ℝ), X s.toNNReal ω) + ε * B t ω at hlangevin; linarith
  nlinarith

/-- **Converse running-maximum domination bound**: for any continuous path `B · ω` with
`B 0 ω = 0`, `ε * sup_{t ∈ [0, T]} B_t(ω) ≤ (1 + T) * sup_{t ∈ [0, T]} X^ε_t(ω)`. -/
theorem mul_processRunningMax_le_one_add_mul_processRunningMax_fracOUStd
    (ε : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (B · ω)) (hB0 : B 0 ω = 0)
    (T : ℝ≥0) :
    ε * ProbabilityTheory.processRunningMax B T ω ≤
      (1 + (T : ℝ)) * ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω := by
  rcases le_or_gt 0 ε with hε | hε
  · obtain ⟨t, ht, heq⟩ := ProbabilityTheory.exists_mem_Icc_eq_processRunningMax hB T
    rw [← heq]; exact mul_le_one_add_mul_processRunningMax_fracOrnsteinUhlenbeckStd ε hB hB0 ht.2
  · have hB_max : 0 ≤ ProbabilityTheory.processRunningMax B T ω := by
      simpa only [hB0] using ProbabilityTheory.le_processRunningMax_of_mem_Icc hB
        (⟨le_rfl, bot_le⟩ : (0 : ℝ≥0) ∈ Icc 0 T)
    have hX_max : 0 ≤ ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω := by
      simpa only [fracOrnsteinUhlenbeckStd_zero] using
        ProbabilityTheory.le_processRunningMax_of_mem_Icc
          (continuous_fracOrnsteinUhlenbeckStd ε hB) (⟨le_rfl, bot_le⟩ : (0 : ℝ≥0) ∈ Icc 0 T)
    exact (mul_nonpos_of_nonpos_of_nonneg hε.le hB_max).trans (mul_nonneg (by positivity) hX_max)

end SupremumInequalities

/-! ### 3. Gaussianity, Measurability, and Centeredness -/

section GaussianityAndMeasurability

private lemma map_eq_gaussianReal_of_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hG : ∀ n, HasGaussianLaw (Z_seq n) P) (hmean : ∀ n, P[Z_seq n] = 0)
    (hvar : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 v))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω))) :
    P.map Z = gaussianReal 0 v.toNNReal := by
  have hZ_aemeas : AEMeasurable Z P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hG n).aemeasurable) htend
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hchar_seq (n : ℕ) :
      charFun (P.map (Z_seq n)) u = Complex.exp (-(Var[Z_seq n; P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have hlaw : P.map (Z_seq n) = gaussianReal 0 (Var[Z_seq n; P]).toNNReal := by
      have h := (hG n).isGaussian_map.eq_gaussianReal
      have hm : (P.map (Z_seq n))[id] = 0 := by
        rw [integral_map (hG n).aemeasurable measurable_id.aestronglyMeasurable]; exact hmean n
      have hvn : Var[id; P.map (Z_seq n)] = Var[Z_seq n; P] := by
        rw [variance_map measurable_id.aemeasurable (hG n).aemeasurable]; rfl
      rwa [hm, hvn] at h
    rw [hlaw, charFun_gaussianReal]
    have hnn : (((Var[Z_seq n; P]).toNNReal : ℝ≥0) : ℝ) = Var[Z_seq n; P] :=
      Real.coe_toNNReal _ (variance_nonneg _ _)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hnn]; congr 1; ring
  have hchar_lim_rhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
    simp_rw [hchar_seq]; rw [charFun_gaussianReal]
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)) := by
      fun_prop
    have hlim := (hcont.tendsto v).comp hvar
    have hlim_eq : Complex.exp ((u : ℂ) * (0 : ℝ) * Complex.I -
        ((v.toNNReal : ℝ≥0) : ℂ) * (u : ℂ) ^ 2 / 2) =
        Complex.exp (-(v : ℂ) * (u : ℂ) ^ 2 / 2) := by
      congr 1
      have hv_c : ((v.toNNReal : ℝ≥0) : ℂ) = (v : ℂ) := by exact_mod_cast Real.coe_toNNReal v hv
      rw [hv_c]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; ring
    rwa [hlim_eq]
  have hchar_lim_lhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (P.map Z) u)) := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by
      fun_prop
    have hrewrite (n : ℕ) : charFun (P.map (Z_seq n)) u =
        ∫ ω, Complex.exp ((u : ℂ) * (Z_seq n ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hG n).aemeasurable hc.aestronglyMeasurable]
    have hrewrite_Z : charFun (P.map Z) u =
        ∫ ω, Complex.exp ((u : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_aemeas hc.aestronglyMeasurable]
    simp_rw [hrewrite, hrewrite_Z]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hc.measurable.comp_aemeasurable (hG n).aemeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [show (u : ℂ) * (Z_seq n ω : ℂ) * Complex.I = ((u * Z_seq n ω : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [htend] with ω hω
    exact (hc.tendsto (Z ω)).comp hω
  exact tendsto_nhds_unique hchar_lim_lhs hchar_lim_rhs

private lemma tendsto_leftRiemannSum_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) • f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) • f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u‖ ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) :=
      by linarith [hstep k, show 0 ≤ (t : ℝ) / ((n : ℝ) + 1) by positivity]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)), ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by field_simp]
  exact half_lt_self hε

private lemma lp_coeFn_finsetSum_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma lp_coeFn_finsetSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, ⇑(f i) x := by
  simpa only [one_smul, one_mul] using lp_coeFn_finsetSum_smul s (fun _ ↦ (1 : ℝ)) f

private lemma gridPoint_toNNReal (t : ℝ≥0) (n k : ℕ) :
    ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal = (k : ℝ≥0) * t / ((n : ℝ≥0) + 1) := by
  apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; simp [NNReal.coe_add]

private lemma tendsto_ouIntegral_riemann {Ω : Type*} (lam : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) *
        (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
          (B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω - B 0 ω))) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-lam * ((t : ℝ) - s)) * (B s.toNNReal ω - B 0 ω))) := by
  have hcont_f : Continuous fun s : ℝ ↦
      Real.exp (-lam * ((t : ℝ) - s)) * (B s.toNNReal ω - B 0 ω) :=
    (Continuous.rexp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((hcont.comp continuous_real_toNNReal).sub continuous_const)
  have hlim := tendsto_leftRiemannSum_normed hcont_f t
  have hlim_eq :
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) •
          (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
            (B ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal ω - B 0 ω))) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) *
          (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
            (B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω - B 0 ω)) := by
    refine funext fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, gridPoint_toNNReal]
  rwa [hlim_eq] at hlim

section FbmL2Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def fbmToL2 (hB : IsFractionalBrownianMotion H B P) (t : ℝ≥0) :
    Lp ℝ 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.toLp (B t)

private lemma coeFn_fbmToL2 (hB : IsFractionalBrownianMotion H B P) (t : ℝ≥0) :
    ⇑(fbmToL2 hB t) =ᵐ[P] B t :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.coeFn_toLp

private lemma norm_fbmToL2_sub_sq (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (s t : ℝ≥0) :
    ‖fbmToL2 hB t - fbmToL2 hB s‖ ^ 2 = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun ω ↦ ⟪⇑(fbmToL2 hB t - fbmToL2 hB s) ω,
      ⇑(fbmToL2 hB t - fbmToL2 hB s) ω⟫) =ᵐ[P] fun ω ↦ (B t ω - B s ω) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (fbmToL2 hB t) (fbmToL2 hB s),
      coeFn_fbmToL2 hB t, coeFn_fbmToL2 hB s] with ω hsub ht hs
    rw [hsub, Pi.sub_apply, ht, hs, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, hB.integral_sub_sq hH.ne' s t]

private lemma continuous_fbmToL2_toNNReal (hB : IsFractionalBrownianMotion H B P)
    (hH : 0 < H) :
    Continuous (fun u : ℝ ↦ fbmToL2 hB u.toNNReal) := by
  rw [continuous_iff_continuousAt]; intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun u : ℝ ↦ ‖fbmToL2 hB u.toNNReal - fbmToL2 hB u₀.toNNReal‖ ^ 2)
      (𝓝 u₀) (𝓝 0) := by
    have heq : (fun u : ℝ ↦ ‖fbmToL2 hB u.toNNReal - fbmToL2 hB u₀.toNNReal‖ ^ 2) =
        fun u : ℝ ↦ |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| ^ (2 * H) :=
      funext fun u ↦ norm_fbmToL2_sub_sq hB hH u₀.toNNReal u.toNNReal
    rw [heq]
    have hcont : Continuous fun u : ℝ ↦ |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| ^ (2 * H) :=
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr (by positivity)
    simpa [sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH.ne')] using
      hcont.tendsto u₀
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

private noncomputable def fouCenteredL2 (hB : IsFractionalBrownianMotion H B P)
    (lam ε : ℝ) (t : ℝ≥0) : Lp ℝ 2 P :=
  ε • fbmToL2 hB t -
    (lam * ε) • ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) • fbmToL2 hB s.toNNReal

private noncomputable def fouRiemannApprox (lam ε : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ε * B t ω - (lam * ε) * ∑ k ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) * (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
      B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω)

private noncomputable def fouRiemannApproxL2 (hB : IsFractionalBrownianMotion H B P)
    (lam ε : ℝ) (t : ℝ≥0) (n : ℕ) : Lp ℝ 2 P :=
  ε • fbmToL2 hB t - (lam * ε) • ∑ k ∈ Finset.range (n + 1),
    (((t : ℝ) / ((n : ℝ) + 1)) *
      Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))) •
        fbmToL2 hB ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1))

private lemma fouRiemannApproxL2_coeFn (hB : IsFractionalBrownianMotion H B P)
    (lam ε : ℝ) (t : ℝ≥0) (n : ℕ) :
    ⇑(fouRiemannApproxL2 hB lam ε t n) =ᵐ[P] fouRiemannApprox lam ε B t n := by
  let w (k : ℕ) : ℝ :=
    ((t : ℝ) / ((n : ℝ) + 1)) * Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
  let S_L2 : Lp ℝ 2 P :=
    ∑ k ∈ Finset.range (n + 1), w k • fbmToL2 hB ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1))
  have hsum := lp_coeFn_finsetSum_smul (Finset.range (n + 1)) w
    (fun k ↦ fbmToL2 hB ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)))
  have hk_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ⇑(fbmToL2 hB ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1))) ω =
        B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω :=
    ae_all_iff.mpr fun k ↦ coeFn_fbmToL2 hB ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1))
  filter_upwards [Lp.coeFn_sub (ε • fbmToL2 hB t) ((lam * ε) • S_L2),
    Lp.coeFn_smul ε (fbmToL2 hB t), coeFn_fbmToL2 hB t,
    Lp.coeFn_smul (lam * ε) S_L2, hsum, hk_all] with ω hsub hsm1 hBt hsm2 hS hk
  change ⇑(ε • fbmToL2 hB t - (lam * ε) • S_L2) ω = _
  rw [hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul, hBt, hsm2, Pi.smul_apply,
    smul_eq_mul, hS]
  dsimp only [fouRiemannApprox]; congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hk k]; dsimp only [w]; ring

private lemma tendsto_fouRiemannApproxL2 (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (lam ε : ℝ) (t : ℝ≥0) :
    Tendsto (fouRiemannApproxL2 hB lam ε t) atTop (𝓝 (fouCenteredL2 hB lam ε t)) := by
  have hcont_L2 :
      Continuous fun s : ℝ ↦ Real.exp (-lam * ((t : ℝ) - s)) • fbmToL2 hB s.toNNReal :=
    (Continuous.rexp (continuous_const.mul (continuous_const.sub continuous_id))).smul
      (continuous_fbmToL2_toNNReal hB hH)
  have hlim_int := tendsto_leftRiemannSum_normed hcont_L2 t
  have hlim_eq :
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) •
          (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) •
            fbmToL2 hB (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal))) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (((t : ℝ) / ((n : ℝ) + 1)) *
          Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))) •
            fbmToL2 hB ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) := by
    refine funext fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, gridPoint_toNNReal]
  rw [hlim_eq] at hlim_int
  exact tendsto_const_nhds.sub (tendsto_const_nhds.smul hlim_int)

private lemma tendsto_fouRiemannApprox_of_continuous (lam ε x₀ : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) (t : ℝ≥0) :
    Tendsto (fun n ↦ fouRiemannApprox lam ε B t n ω) atTop
      (𝓝 (fracOrnsteinUhlenbeck lam ε x₀ B t ω - Real.exp (-lam * (t : ℝ)) * x₀)) := by
  have hlim := tendsto_ouIntegral_riemann lam hcont t
  simp_rw [hB0, sub_zero] at hlim
  have htarget : fracOrnsteinUhlenbeck lam ε x₀ B t ω - Real.exp (-lam * (t : ℝ)) * x₀ =
      ε * B t ω - (lam * ε) *
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) * B s.toNNReal ω := by
    rw [fracOrnsteinUhlenbeck_apply, hB0, sub_zero]
    rw [intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_zero]]; ring
  rw [htarget]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim)

private lemma fracOrnsteinUhlenbeck_ae_eq_L2 (hB : IsFractionalBrownianMotion H B P)
    (hH : 0 < H) (lam ε x₀ : ℝ) (t : ℝ≥0) :
    fracOrnsteinUhlenbeck lam ε x₀ B t =ᵐ[P]
      fun ω ↦ Real.exp (-lam * (t : ℝ)) * x₀ + ⇑(fouCenteredL2 hB lam ε t) ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (tendsto_fouRiemannApproxL2 hB hH lam ε t)).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ⇑(fouRiemannApproxL2 hB lam ε t n) ω = fouRiemannApprox lam ε B t n ω :=
    ae_all_iff.mpr fun n ↦ fouRiemannApproxL2_coeFn hB lam ε t n
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH, hφ_ae, hcoe_all] with
    ω hcont h0 hL2 hcoe
  have hpath := (tendsto_fouRiemannApprox_of_continuous lam ε x₀ hcont h0 t).comp
    hφ_mono.tendsto_atTop
  have hL2_sub : Tendsto (fun k ↦ fouRiemannApprox lam ε B t (φ k) ω) atTop
      (𝓝 (⇑(fouCenteredL2 hB lam ε t) ω)) := by simpa only [hcoe] using hL2
  linarith [tendsto_nhds_unique hpath hL2_sub]

end FbmL2Helpers

section GaussianityPublic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- Every coordinate `fracOrnsteinUhlenbeck lam ε x₀ B t` belongs to `L²(P)` whenever `B` is
a fractional Brownian motion with Hurst parameter `0 < H`. -/
theorem memLp_fracOrnsteinUhlenbeck (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (lam ε x₀ : ℝ) (t : ℝ≥0) :
    MemLp (fracOrnsteinUhlenbeck lam ε x₀ B t) 2 P := by
  have := hB.isProbabilityMeasure
  exact ((memLp_const _).add (Lp.memLp (fouCenteredL2 hB lam ε t))).ae_eq
    (fracOrnsteinUhlenbeck_ae_eq_L2 hB hH lam ε x₀ t).symm

/-- Every coordinate `fracOrnsteinUhlenbeckStd ε B t` belongs to `L²(P)` whenever `B` is a
fractional Brownian motion with Hurst parameter `0 < H`. -/
theorem memLp_fracOrnsteinUhlenbeckStd (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (ε : ℝ) (t : ℝ≥0) :
    MemLp (fracOrnsteinUhlenbeckStd ε B t) 2 P :=
  memLp_fracOrnsteinUhlenbeck hB hH 1 ε 0 t

/-- Every coordinate `fracOrnsteinUhlenbeck lam ε x₀ B t` is `P`-integrable whenever `B` is a
fractional Brownian motion with Hurst parameter `0 < H`. -/
theorem integrable_fracOrnsteinUhlenbeck (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (lam ε x₀ : ℝ) (t : ℝ≥0) :
    Integrable (fracOrnsteinUhlenbeck lam ε x₀ B t) P := by
  have := hB.isProbabilityMeasure
  exact (memLp_fracOrnsteinUhlenbeck hB hH lam ε x₀ t).integrable one_le_two

/-- Every coordinate `fracOrnsteinUhlenbeckStd ε B t` is `P`-integrable whenever `B` is a
fractional Brownian motion with Hurst parameter `0 < H`. -/
theorem integrable_fracOrnsteinUhlenbeckStd (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (ε : ℝ) (t : ℝ≥0) :
    Integrable (fracOrnsteinUhlenbeckStd ε B t) P :=
  integrable_fracOrnsteinUhlenbeck hB hH 1 ε 0 t

private lemma integral_fouRiemannApprox (hB : IsFractionalBrownianMotion H B P)
    (lam ε : ℝ) (t : ℝ≥0) (n : ℕ) :
    ∫ ω, fouRiemannApprox lam ε B t n ω ∂P = 0 := by
  have hint_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) *
        (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
          B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω)) P :=
    integrable_finsetSum _ fun k _ ↦ ((hB.integrable_eval _).const_mul _).const_mul _
  dsimp only [fouRiemannApprox]
  rw [integral_sub ((hB.integrable_eval t).const_mul ε) (hint_sum.const_mul (lam * ε)),
    integral_const_mul, hB.integral_eval t, mul_zero, zero_sub, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ ((hB.integrable_eval _).const_mul _).const_mul _]
  simp [integral_const_mul, hB.integral_eval]

/-- **Exact expectation of `fracOrnsteinUhlenbeck`**:
`∫ ω, fracOrnsteinUhlenbeck lam ε x₀ B t ω ∂P = exp (-lam * t) * x₀` whenever `B` is a
fractional Brownian motion with `0 < H`. -/
theorem integral_fracOrnsteinUhlenbeck (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (lam ε x₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, fracOrnsteinUhlenbeck lam ε x₀ B t ω ∂P = Real.exp (-lam * (t : ℝ)) * x₀ := by
  have := hB.isProbabilityMeasure
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  let oneL2 : Lp ℝ 2 P := h1.toLp (fun _ ↦ (1 : ℝ))
  have hinner_eq (f : Lp ℝ 2 P) : ⟪oneL2, f⟫ = ∫ ω, ⇑f ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with ω hω
    simp only [oneL2, RCLike.inner_apply, conj_trivial, hω, mul_one]
  have hinner_n (n : ℕ) : ⟪oneL2, fouRiemannApproxL2 hB lam ε t n⟫ = 0 := by
    rw [hinner_eq, integral_congr_ae (fouRiemannApproxL2_coeFn hB lam ε t n),
      integral_fouRiemannApprox hB lam ε t n]
  have hlim_inner :
      Tendsto (fun n ↦ ⟪oneL2, fouRiemannApproxL2 hB lam ε t n⟫) atTop
        (𝓝 ⟪oneL2, fouCenteredL2 hB lam ε t⟫) :=
    ((innerSL ℝ oneL2).continuous.tendsto _).comp (tendsto_fouRiemannApproxL2 hB hH lam ε t)
  simp_rw [hinner_n] at hlim_inner
  have hcenter_zero : ∫ ω, ⇑(fouCenteredL2 hB lam ε t) ω ∂P = 0 := by
    rw [← hinner_eq]; exact tendsto_nhds_unique hlim_inner tendsto_const_nhds
  rw [integral_congr_ae (fracOrnsteinUhlenbeck_ae_eq_L2 hB hH lam ε x₀ t),
    integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two),
    integral_const, probReal_univ, one_smul, hcenter_zero, add_zero]

/-- **Centeredness of `fracOrnsteinUhlenbeckStd`**:
`∫ ω, fracOrnsteinUhlenbeckStd ε B t ω ∂P = 0` for any fractional Brownian motion `B` with
`0 < H`. -/
theorem integral_fracOrnsteinUhlenbeckStd_eq_zero (hB : IsFractionalBrownianMotion H B P)
    (hH : 0 < H) (ε : ℝ) (t : ℝ≥0) :
    ∫ ω, fracOrnsteinUhlenbeckStd ε B t ω ∂P = 0 := by
  change ∫ ω, fracOrnsteinUhlenbeck 1 ε 0 B t ω ∂P = 0
  rw [integral_fracOrnsteinUhlenbeck hB hH 1 ε 0 t, mul_zero]

/-- **Gaussian process theorem for `fracOrnsteinUhlenbeck`**: whenever `B` is a fractional
Brownian motion with Hurst parameter `0 < H`, `fracOrnsteinUhlenbeck lam ε x₀ B` is a
`ProbabilityTheory.IsGaussianProcess` under `P`. -/
theorem isGaussianProcess_fracOrnsteinUhlenbeck (hB : IsFractionalBrownianMotion H B P)
    (hH : 0 < H) (lam ε x₀ : ℝ) :
    IsGaussianProcess (fracOrnsteinUhlenbeck lam ε x₀ B) P where
  hasGaussianLaw I := by
    have := hB.isProbabilityMeasure
    let X_I : Ω → (I → ℝ) := fun ω ↦ I.restrict (fracOrnsteinUhlenbeck lam ε x₀ B · ω)
    have hX_I_aemeas : AEMeasurable X_I P := AEMeasurable.of_eval fun i ↦
      (memLp_fracOrnsteinUhlenbeck hB hH lam ε x₀ i.1).aestronglyMeasurable.aemeasurable
    refine ⟨hX_I_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let m_L : ℝ := ∑ i : I, c i * (Real.exp (-lam * (i.1 : ℝ)) * x₀)
    let Z : Ω → ℝ := fun ω ↦ L (X_I ω) - m_L
    let Z_seq : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : I, c i * fouRiemannApprox lam ε B i.1 n ω
    let Z_seq_L2 : ℕ → Lp ℝ 2 P := fun n ↦ ∑ i : I, c i • fouRiemannApproxL2 hB lam ε i.1 n
    let Z_L2 : Lp ℝ 2 P := ∑ i : I, c i • fouCenteredL2 hB lam ε i.1
    have hG_approx (n : ℕ) : IsGaussianProcess (fun t : ℝ≥0 ↦ fouRiemannApprox lam ε B t n) P := by
      refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
      let pts : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) * t / ((n : ℝ≥0) + 1)
      let J : Finset ℝ≥0 := insert t ((Finset.range (n + 1)).image pts)
      let K : (J → ℝ) →L[ℝ] ℝ :=
        { toFun x := ε * x ⟨t, Finset.mem_insert_self t _⟩ -
            (lam * ε) * ∑ k ∈ (Finset.range (n + 1)).attach, ((t : ℝ) / ((n : ℝ) + 1)) *
              (Real.exp (-lam * ((t : ℝ) - (k.1 : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
                x ⟨pts k.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩)
          map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' r x := by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hsum : r * (lam * ε * ∑ k ∈ (Finset.range (n + 1)).attach,
                ((t : ℝ) / ((n : ℝ) + 1)) *
                  (Real.exp (-lam * ((t : ℝ) - (k.1 : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
                    x ⟨pts k.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩)) =
              lam * ε * ∑ k ∈ (Finset.range (n + 1)).attach, ((t : ℝ) / ((n : ℝ) + 1)) *
                (Real.exp (-lam * ((t : ℝ) - (k.1 : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
                  (r * x ⟨pts k.1,
                    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩)) := by
              rw [← mul_assoc, mul_comm r (lam * ε), mul_assoc (lam * ε) r, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
            rw [mul_sub, hsum]; congr 1; ring }
      refine ⟨J, K, fun ω ↦ ?_⟩
      dsimp only [K, fouRiemannApprox, Finset.restrict_def, pts]; congr 2
      exact (Finset.sum_attach (Finset.range (n + 1)) fun k ↦ ((t : ℝ) / ((n : ℝ) + 1)) *
        (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
          B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω)).symm
    have hG_seq (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
      have hscaled :
          IsGaussianProcess (fun (i : I) ω ↦ c i * fouRiemannApprox lam ε B i.1 n ω) P :=
        ((hG_approx n).comp_right (fun i : I ↦ i.1)).smul c
      simpa only [Z_seq] using hscaled.hasGaussianLaw_fun_sum (I := Finset.univ)
    have hmean_seq (n : ℕ) : P[Z_seq n] = 0 := by
      have hint_i (i : I) : Integrable (fun ω ↦ c i * fouRiemannApprox lam ε B i.1 n ω) P :=
        Integrable.const_mul ((hB.integrable_eval _ |>.const_mul _).sub (Integrable.const_mul
          (integrable_finsetSum _ fun k _ ↦ ((hB.integrable_eval _).const_mul _).const_mul _)
          _)) _
      rw [integral_finsetSum _ fun i _ ↦ hint_i i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul, integral_fouRiemannApprox hB lam ε i.1 n, mul_zero]
    have hZ_coe_seq (n : ℕ) : ⇑(Z_seq_L2 n) =ᵐ[P] Z_seq n := by
      have hsum := lp_coeFn_finsetSum (Finset.univ : Finset I)
        (fun i ↦ c i • fouRiemannApproxL2 hB lam ε i.1 n)
      have hterm (i : I) : ⇑(c i • fouRiemannApproxL2 hB lam ε i.1 n) =ᵐ[P]
          fun ω ↦ c i * fouRiemannApprox lam ε B i.1 n ω := by
        filter_upwards [Lp.coeFn_smul (c i) (fouRiemannApproxL2 hB lam ε i.1 n),
          fouRiemannApproxL2_coeFn hB lam ε i.1 n] with ω h1 h2; simp [h1, h2]
      filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hωs hωt
      dsimp only [Z_seq_L2, Z_seq]; rw [hωs]; exact Finset.sum_congr rfl fun i _ ↦ hωt i
    have hvar_seq (n : ℕ) : Var[Z_seq n; P] = ‖Z_seq_L2 n‖ ^ 2 := by
      rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n, ← real_inner_self_eq_norm_sq,
        L2.inner_def]
      simp_rw [sub_zero]; refine integral_congr_ae ?_
      filter_upwards [hZ_coe_seq n] with ω hω; simp [hω, pow_two]
    have hlim_L2 : Tendsto Z_seq_L2 atTop (𝓝 Z_L2) := tendsto_finsetSum _ fun i _ ↦
      tendsto_const_nhds.smul (tendsto_fouRiemannApproxL2 hB hH lam ε i.1)
    have hvar_lim : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 (‖Z_L2‖ ^ 2)) := by
      simp_rw [hvar_seq]; exact hlim_L2.norm.pow 2
    have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω)) := by
      filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH] with ω hcont h0
      have hZ_eq : Z ω = ∑ i : I, c i *
          (fracOrnsteinUhlenbeck lam ε x₀ B i.1 ω - Real.exp (-lam * (i.1 : ℝ)) * x₀) := by
        dsimp only [Z, m_L, X_I]; rw [hL_eq, Finset.restrict_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hZ_eq]; exact tendsto_finsetSum _ fun i _ ↦
        tendsto_const_nhds.mul (tendsto_fouRiemannApprox_of_continuous lam ε x₀ hcont h0 i.1)
    have hZ_aemeas : AEMeasurable Z P :=
      aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hG_seq n).aemeasurable) htend_ae
    have hmap_Z : P.map Z = gaussianReal 0 (‖Z_L2‖ ^ 2).toNNReal :=
      map_eq_gaussianReal_of_tendsto_ae (sq_nonneg _) hG_seq hmean_seq hvar_lim htend_ae
    refine ⟨m_L, (‖Z_L2‖ ^ 2).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_I_aemeas]
    have hcomp_add : L ∘ X_I = (fun y : ℝ ↦ m_L + y) ∘ Z := funext fun ω ↦ by
      dsimp only [Z, Function.comp_apply]; ring
    rw [hcomp_add, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_aemeas,
      hmap_Z, gaussianReal_map_const_add, zero_add]

/-- **Gaussian process theorem for `fracOrnsteinUhlenbeckStd`**: whenever `B` is a fractional
Brownian motion with `0 < H`, `fracOrnsteinUhlenbeckStd ε B` is a Gaussian process under `P`. -/
theorem isGaussianProcess_fracOrnsteinUhlenbeckStd (hB : IsFractionalBrownianMotion H B P)
    (hH : 0 < H) (ε : ℝ) :
    IsGaussianProcess (fracOrnsteinUhlenbeckStd ε B) P :=
  isGaussianProcess_fracOrnsteinUhlenbeck hB hH 1 ε 0

/-- Borel measurability of `fracOrnsteinUhlenbeck lam ε x₀ B t` whenever each `B u` is
measurable and sample paths of `B` are everywhere continuous. -/
@[fun_prop]
theorem measurable_fracOrnsteinUhlenbeck (lam ε x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ u, Measurable (B u)) (hcont : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) :
    Measurable (fracOrnsteinUhlenbeck lam ε x₀ B t) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦
    Real.exp (-lam * (t : ℝ)) * x₀ + ε * (B t ω - B 0 ω) - (lam * ε) * ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) * (Real.exp (-lam * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
        (B ((k : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω - B 0 ω))
  have hS_meas (n : ℕ) : Measurable (S n) :=
    ((measurable_const.add (((hmeas t).sub (hmeas 0)).const_mul ε))).sub
      ((Finset.measurable_sum _ fun k _ ↦
        (((hmeas _).sub (hmeas 0)).const_mul _).const_mul _).const_mul _)
  refine measurable_of_tendsto_metrizable' atTop hS_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [fracOrnsteinUhlenbeck_apply]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_ouIntegral_riemann lam (hcont ω) t))

/-- Borel measurability of `fracOrnsteinUhlenbeckStd ε B t` whenever each `B u` is measurable
and sample paths of `B` are everywhere continuous. -/
@[fun_prop]
theorem measurable_fracOrnsteinUhlenbeckStd (ε : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ u, Measurable (B u)) (hcont : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) :
    Measurable (fracOrnsteinUhlenbeckStd ε B t) :=
  measurable_fracOrnsteinUhlenbeck 1 ε 0 hmeas hcont t

private lemma aemeasurable_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have heq : (fun ω ↦ (insert a (∅ : Finset ι)).sup' hs fun i ↦ f i ω) = f a :=
        funext fun ω ↦ by simp
      rw [heq]; exact hf a (Finset.mem_singleton_self a)
    · have ha_meas : AEMeasurable (f a) P := hf a (Finset.mem_insert_self a s)
      have hs_meas : AEMeasurable (fun ω ↦ s.sup' hs_ne (fun i ↦ f i ω)) P :=
        ih hs_ne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmax : (fun ω ↦ Finset.sup' (insert a s) hs (fun i ↦ f i ω)) =
          fun ω ↦ (f a ω + s.sup' hs_ne (fun i ↦ f i ω) +
            |f a ω - s.sup' hs_ne (fun i ↦ f i ω)|) / 2 := funext fun ω ↦ by
        rw [Finset.sup'_insert (H := hs_ne)]
        rcases le_total (f a ω) (s.sup' hs_ne (fun i ↦ f i ω)) with h | h
        · rw [sup_eq_right.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [sup_eq_left.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      rw [hmax]; exact ((ha_meas.add hs_meas).add
        (continuous_abs.measurable.comp_aemeasurable (ha_meas.sub hs_meas))).div_const 2

/-- **Almost-everywhere measurability of `processRunningMax`**: if each coordinate `X t` is
`AEMeasurable` and sample paths are `P`-almost surely continuous, then `processRunningMax X T` is
`AEMeasurable` under `P`. -/
theorem aemeasurable_processRunningMax {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, AEMeasurable (X t) P) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) (T : ℝ≥0) :
    AEMeasurable (ProbabilityTheory.processRunningMax X T) P := by
  let grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / ((n : ℝ≥0) + 1)
  have hgrid_mem (n : ℕ) {k : ℕ} (hk : k ∈ Finset.range (n + 2)) : grid n k ∈ Icc 0 T := by
    refine ⟨bot_le, ?_⟩
    have hk_le : (k : ℝ≥0) ≤ (n : ℝ≥0) + 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [grid]; rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 1)]
    exact (mul_le_mul_of_nonneg_right hk_le bot_le).trans_eq (mul_comm _ _)
  let gridMax (n : ℕ) (ω : Ω) : ℝ :=
    (Finset.range (n + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun k ↦ X (grid n k) ω
  have hgridMax_meas (n : ℕ) : AEMeasurable (gridMax n) P :=
    aemeasurable_finset_sup' (Finset.range (n + 2)) _ (fun k ω ↦ X (grid n k) ω)
      fun k _ ↦ hmeas (grid n k)
  refine aemeasurable_of_tendsto_metrizable_ae atTop hgridMax_meas ?_
  filter_upwards [hcont] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨t₀, ht₀, heq⟩ := ProbabilityTheory.exists_mem_Icc_eq_processRunningMax hω T
  have hle_M (n : ℕ) : gridMax n ω ≤ ProbabilityTheory.processRunningMax X T ω :=
    Finset.sup'_le _ _ fun k hk ↦
      ProbabilityTheory.le_processRunningMax_of_mem_Icc hω (hgrid_mem n hk)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := t₀)) ε hε
  rcases eq_or_ne T 0 with rfl | hT_ne
  · refine ⟨0, fun n _ ↦ ?_⟩
    have h0_eq : grid n 0 = 0 := by simp [grid]
    have hge : ProbabilityTheory.processRunningMax X 0 ω ≤ gridMax n ω := by
      rw [← heq, le_antisymm ht₀.2 bot_le, ← h0_eq]
      exact Finset.le_sup' (fun k ↦ X (grid n k) ω)
        (Finset.mem_range.mpr (Nat.zero_lt_succ (n + 1)))
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_M n))]; linarith
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT_ne)
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let k : ℕ := ⌊(t₀ : ℝ) / (T : ℝ) * ((n : ℝ) + 1)⌋₊
    have hk_le_real : (k : ℝ) ≤ (t₀ : ℝ) / (T : ℝ) * ((n : ℝ) + 1) :=
      Nat.floor_le (by positivity)
    have hk_lt_real : (t₀ : ℝ) / (T : ℝ) * ((n : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_mem : k ∈ Finset.range (n + 2) := Finset.mem_range.mpr <| Nat.lt_succ_of_le <| by
      have hdiv_le : (t₀ : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr ht₀.2)
      have hfloor_lt : (t₀ : ℝ) / (T : ℝ) * ((n : ℝ) + 1) < (n : ℝ) + 2 := by nlinarith
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hfloor_lt))
    have hstep_lt : (T : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
      have h1 : (T : ℝ) / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    have hdist_lt : dist (grid n k) t₀ < δ := by
      rw [NNReal.dist_eq, show (grid n k : ℝ) = (k : ℝ) * (T : ℝ) / ((n : ℝ) + 1) by
        simp [grid, NNReal.coe_add]]
      have hle_t₀ : (k : ℝ) * (T : ℝ) / ((n : ℝ) + 1) ≤ (t₀ : ℝ) := by
        rw [div_le_iff₀ hn1]
        have := mul_le_mul_of_nonneg_right hk_le_real hT_pos.le
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hT_pos.ne'] at this
      have hgt_t₀ : (t₀ : ℝ) - (T : ℝ) / ((n : ℝ) + 1) < (k : ℝ) * (T : ℝ) / ((n : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_right hk_lt_real hT_pos
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hT_pos.ne'] at this
        rw [lt_div_iff₀ hn1, sub_mul, div_mul_cancel₀ _ hn1.ne']; linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle_t₀)]; linarith
    have hX_close := hδ hdist_lt
    have hX_le : X (grid n k) ω ≤ gridMax n ω := Finset.le_sup' (fun j ↦ X (grid n j) ω) hk_mem
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_M n)), ← heq]
    linarith [(abs_lt.mp hX_close).1]

/-- **Almost-everywhere measurability of `processAbsRunningMax`**: if each coordinate `X t` is
`AEMeasurable` and sample paths are `P`-almost surely continuous, then `processAbsRunningMax X T`
is `AEMeasurable` under `P`. -/
theorem aemeasurable_processAbsRunningMax {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, AEMeasurable (X t) P) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) (T : ℝ≥0) :
    AEMeasurable (processAbsRunningMax X T) P :=
  aemeasurable_processRunningMax (fun t ↦ continuous_abs.measurable.comp_aemeasurable (hmeas t))
    (hcont.mono fun _ hω ↦ hω.abs) T

/-- `AEMeasurable` of `processRunningMax (fracOrnsteinUhlenbeck lam ε x₀ B) T` for any
fractional Brownian motion `B` with `0 < H`. -/
theorem aemeasurable_processRunningMax_fracOrnsteinUhlenbeck
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (lam ε x₀ : ℝ) (T : ℝ≥0) :
    AEMeasurable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeck lam ε x₀ B) T) P :=
  aemeasurable_processRunningMax
    (fun t ↦ (isGaussianProcess_fracOrnsteinUhlenbeck hB hH lam ε x₀).aemeasurable t)
    (hB.ae_continuous.mono fun _ hω ↦ continuous_fracOrnsteinUhlenbeck lam ε x₀ hω) T

/-- `AEMeasurable` of `processRunningMax (fracOrnsteinUhlenbeckStd ε B) T` for any fractional
Brownian motion `B` with `0 < H`. -/
theorem aemeasurable_processRunningMax_fracOrnsteinUhlenbeckStd
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (ε : ℝ) (T : ℝ≥0) :
    AEMeasurable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P :=
  aemeasurable_processRunningMax_fracOrnsteinUhlenbeck hB hH 1 ε 0 T

end GaussianityPublic

end GaussianityAndMeasurability

/-! ### 4. Hitting Time `τ_u` and Event Relations -/

section HittingTimes

variable {Ω : Type*}

/-- **First hitting time** `τ_u(ω) = inf {t ≥ 0 : X_t(ω) ≥ u}` of level `u` by process `X`,
defined as `ProbabilityTheory.levelPassageTime X u`. -/
noncomputable def hittingTimeFOU (X : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ProbabilityTheory.levelPassageTime X u ω

/-- Definitional unfolding of `hittingTimeFOU`. -/
theorem hittingTimeFOU_def (X : ℝ≥0 → Ω → ℝ) (u : ℝ) :
    hittingTimeFOU X u = ProbabilityTheory.levelPassageTime X u := rfl

/-- Pointwise evaluation of `hittingTimeFOU`. -/
@[simp, grind =]
theorem hittingTimeFOU_apply (X : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) :
    hittingTimeFOU X u ω = ProbabilityTheory.levelPassageTime X u ω := rfl

/-- Characterization of `hittingTimeFOU` as `MeasureTheory.hittingAfter X (Set.Ici u) 0`. -/
theorem hittingTimeFOU_eq_hittingAfter (X : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) :
    hittingTimeFOU X u ω = MeasureTheory.hittingAfter X (Set.Ici u) 0 ω := rfl

/-- Pathwise duality `hittingTimeFOU X u ω ≤ T ↔ u ≤ processRunningMax X T ω` on continuous
paths. -/
theorem hittingTimeFOU_le_iff_le_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (u : ℝ) :
    hittingTimeFOU X u ω ≤ T ↔ u ≤ ProbabilityTheory.processRunningMax X T ω :=
  ProbabilityTheory.levelPassageTime_le_iff_le_processRunningMax hcont T u

/-- Borel measurability of `hittingTimeFOU X u` whenever each `X t` is measurable and sample
paths are everywhere continuous. -/
@[fun_prop]
theorem measurable_hittingTimeFOU {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (u : ℝ) :
    Measurable (hittingTimeFOU X u) :=
  ProbabilityTheory.measurable_levelPassageTime hmeas hcont u

/-- For `0 < T` and a continuous path `X · ω`, strict exceedance `u < processRunningMax X T ω`
implies strict hitting before `T`: `hittingTimeFOU X u ω < (T : WithTop ℝ≥0)`. -/
theorem hittingTimeFOU_lt_of_lt_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {T : ℝ≥0} (hT : 0 < T) {u : ℝ}
    (hu : u < ProbabilityTheory.processRunningMax X T ω) :
    hittingTimeFOU X u ω < (T : WithTop ℝ≥0) := by
  obtain ⟨t, ht, heq⟩ := ProbabilityTheory.exists_mem_Icc_eq_processRunningMax hcont T
  have hu_lt : u < X t ω := heq ▸ hu
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · rw [ht_eq] at hu_lt
    obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := T))
      (X T ω - u) (sub_pos.mpr hu_lt)
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    let sR : ℝ := max ((T : ℝ) / 2) ((T : ℝ) - δ / 2)
    have hsR_pos : 0 < sR := lt_max_of_lt_left (half_pos hT_pos)
    have hsR_lt : sR < (T : ℝ) := max_lt (half_lt_self hT_pos) (by linarith)
    let s : ℝ≥0 := sR.toNNReal
    have hs_coe : (s : ℝ) = sR := Real.coe_toNNReal sR hsR_pos.le
    have hdist : dist s T < δ := by
      rw [NNReal.dist_eq, hs_coe, abs_of_neg (sub_neg.mpr hsR_lt)]
      linarith [le_max_right ((T : ℝ) / 2) ((T : ℝ) - δ / 2)]
    have hXs_gt : u < X s ω := by linarith [(abs_lt.mp (hδ hdist)).1]
    exact lt_of_le_of_lt
      (MeasureTheory.hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ s) (Set.mem_Ici.mpr hXs_gt.le))
      (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (hs_coe ▸ hsR_lt)))
  · exact lt_of_le_of_lt
      (MeasureTheory.hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (Set.mem_Ici.mpr hu_lt.le))
      (WithTop.coe_lt_coe.mpr ht_lt)

/-- Event inclusion `{sup_{t ∈ [0, T]} X_t > u} ⊆ {τ_u < T}` for `0 < T` and continuous sample
paths. -/
theorem lt_processRunningMax_subset_hittingTimeFOU_lt {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (X · ω)) {T : ℝ≥0} (hT : 0 < T) (u : ℝ) :
    {ω | u < ProbabilityTheory.processRunningMax X T ω} ⊆
      {ω | hittingTimeFOU X u ω < (T : WithTop ℝ≥0)} := fun ω hω ↦
  hittingTimeFOU_lt_of_lt_processRunningMax (hcont ω) hT hω

/-- On a continuous path, `hittingTimeFOU X u ω < (T : WithTop ℝ≥0)` implies
`u ≤ processRunningMax X T ω`. -/
theorem le_processRunningMax_of_hittingTimeFOU_lt {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {T : ℝ≥0} {u : ℝ}
    (h : hittingTimeFOU X u ω < (T : WithTop ℝ≥0)) :
    u ≤ ProbabilityTheory.processRunningMax X T ω :=
  (hittingTimeFOU_le_iff_le_processRunningMax hcont T u).mp h.le

/-- Event inclusion `{τ_u < T} ⊆ {sup_{t ∈ [0, T]} X_t ≥ u}` for continuous sample paths. -/
theorem hittingTimeFOU_lt_subset_le_processRunningMax {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) (u : ℝ) :
    {ω | hittingTimeFOU X u ω < (T : WithTop ℝ≥0)} ⊆
      {ω | u ≤ ProbabilityTheory.processRunningMax X T ω} := fun ω hω ↦
  le_processRunningMax_of_hittingTimeFOU_lt (hcont ω) hω

/-- **Probability upper-bound transfer**: if `X` has almost surely continuous paths,
`processRunningMax X T` is `AEMeasurable`, `B` approaches `B u` from the left, and
`P.real {ω | v < processRunningMax X T ω} ≤ B v` for all `v ∈ (v₀, u)`, then both
`P.real {ω | u ≤ processRunningMax X T ω} ≤ B u` and
`P.real {ω | hittingTimeFOU X u ω < T} ≤ B u`. -/
theorem measureReal_hittingTimeFOU_lt_le_of_forall_lt {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) {T : ℝ≥0}
    (hM : AEMeasurable (ProbabilityTheory.processRunningMax X T) P) {v₀ u : ℝ} (hvu : v₀ < u)
    {B : ℝ → ℝ} (hB_tend : Tendsto B (𝓝[<] u) (𝓝 (B u)))
    (hbound : ∀ v, v₀ < v → v < u →
      P.real {ω | v < ProbabilityTheory.processRunningMax X T ω} ≤ B v) :
    P.real {ω | u ≤ ProbabilityTheory.processRunningMax X T ω} ≤ B u ∧
      P.real {ω | hittingTimeFOU X u ω < (T : WithTop ℝ≥0)} ≤ B u := by
  let δ : ℝ := u - v₀
  have hδ : 0 < δ := sub_pos.mpr hvu
  let v : ℕ → ℝ := fun n ↦ u - δ / ((n : ℝ) + 2)
  have hv_gt (n : ℕ) : v₀ < v n := by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [v, δ]; linarith [div_lt_self hδ hden]
  have hv_lt (n : ℕ) : v n < u := by
    dsimp [v]; linarith [div_pos hδ (by positivity : 0 < (n : ℝ) + 2)]
  have hv_mono : Monotone v := fun m n hmn ↦ by
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    dsimp [v]; linarith [div_le_div_of_nonneg_left hδ.le (by positivity) hle]
  have hv_tend : Tendsto v atTop (𝓝 u) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  let s : ℕ → Set Ω := fun n ↦ {ω | v n < ProbabilityTheory.processRunningMax X T ω}
  have hs_inter : (⋂ n : ℕ, s n) = {ω | u ≤ ProbabilityTheory.processRunningMax X T ω} := by
    ext ω; simp only [mem_iInter, Set.mem_ofPred_eq, s]
    exact ⟨fun h ↦ le_of_tendsto_of_tendsto' hv_tend tendsto_const_nhds fun n ↦ (h n).le,
      fun hu n ↦ (hv_lt n).trans_le hu⟩
  have hmeas_tend : Tendsto (fun n ↦ P.real (s n)) atTop
      (𝓝 (P.real {ω | u ≤ ProbabilityTheory.processRunningMax X T ω})) := by
    have hP_tend := tendsto_measure_iInter_atTop
      (fun n ↦ nullMeasurableSet_lt aemeasurable_const hM)
      (fun _ _ hmn _ hω ↦ (hv_mono hmn).trans_lt hω) ⟨0, measure_ne_top P _⟩
    rw [hs_inter] at hP_tend
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hP_tend
  have hB_seq : Tendsto (fun n ↦ B (v n)) atTop (𝓝 (B u)) := hB_tend.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_tend (Eventually.of_forall hv_lt))
  have hle_max : P.real {ω | u ≤ ProbabilityTheory.processRunningMax X T ω} ≤ B u :=
    le_of_tendsto_of_tendsto' hmeas_tend hB_seq fun n ↦ hbound (v n) (hv_gt n) (hv_lt n)
  have hle_hit :
      P.real {ω | hittingTimeFOU X u ω < (T : WithTop ℝ≥0)} ≤
        P.real {ω | u ≤ ProbabilityTheory.processRunningMax X T ω} :=
    ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae
        (hcont.mono fun _ hω hhit ↦ le_processRunningMax_of_hittingTimeFOU_lt hω hhit))
  exact ⟨hle_max, hle_hit.trans hle_max⟩

end HittingTimes

/-! ### 5. Explicit `H = 1` Linear fBM and Closed-Form fOU Process -/

section LinearFbmModel

/-- **Deterministic-slope `H = 1` fractional Brownian motion** `B^1_t(z) = t * z` on the
standard Gaussian space `(ℝ, gaussianReal 0 1)`. -/
noncomputable def linearFbm (t : ℝ≥0) (z : ℝ) : ℝ := (t : ℝ) * z

/-- Definitional equality for `linearFbm`. -/
theorem linearFbm_def : linearFbm = fun (t : ℝ≥0) (z : ℝ) ↦ (t : ℝ) * z := rfl

/-- Pointwise evaluation of `linearFbm`. -/
@[simp, grind =]
theorem linearFbm_apply (t : ℝ≥0) (z : ℝ) : linearFbm t z = (t : ℝ) * z := rfl

/-- Sample-path continuity of `linearFbm`. -/
theorem continuous_linearFbm (z : ℝ) : Continuous (fun t ↦ linearFbm t z) := by
  simp_rw [linearFbm_apply]; exact NNReal.continuous_coe.mul continuous_const

/-- Measurability of `linearFbm t`. -/
@[fun_prop]
theorem measurable_linearFbm (t : ℝ≥0) : Measurable (linearFbm t) := by
  rw [linearFbm_def]; exact measurable_const.mul measurable_id

/-- **Verification of `IsFractionalBrownianMotion 1 linearFbm (gaussianReal 0 1)`**. -/
theorem isFractionalBrownianMotion_linearFbm :
    IsFractionalBrownianMotion 1 linearFbm (gaussianReal 0 1) where
  isGaussianProcess :=
    { hasGaussianLaw I := by
        let L : ℝ →L[ℝ] (I → ℝ) :=
          { toFun z i := (i.1 : ℝ) * z
            map_add' x y := by ext i; simp [mul_add]
            map_smul' c x := by ext i; simp; ring }
        have hcomp : (fun z : ℝ ↦ I.restrict (linearFbm · z)) = L ∘ id := by
          ext z i; simp [L, linearFbm_apply]
        rw [hcomp]; exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L }
  integral_eval t := by
    change ∫ z : ℝ, (t : ℝ) * z ∂gaussianReal 0 1 = 0
    rw [integral_const_mul]; simp
  covariance_eval s t := by
    change cov[fun z : ℝ ↦ (s : ℝ) * id z, fun z : ℝ ↦ (t : ℝ) * id z; gaussianReal 0 1] =
      fbmCov 1 s t
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self aemeasurable_id,
      variance_id_gaussianReal, NNReal.coe_one, mul_one, fbmCov_one]
  ae_continuous := Eventually.of_forall continuous_linearFbm

/-- **Exact closed form of `fracOrnsteinUhlenbeckStd` driven by `linearFbm`**:
`X^ε_t(z) = ε * (1 - exp (-t)) * z`. -/
theorem fracOrnsteinUhlenbeckStd_linearFbm (ε : ℝ) (t : ℝ≥0) (z : ℝ) :
    fracOrnsteinUhlenbeckStd ε linearFbm t z = ε * (1 - Real.exp (-(t : ℝ))) * z := by
  rw [fracOrnsteinUhlenbeckStd_eq_ibp ε (by simp : linearFbm 0 z = 0) t]
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * linearFbm s.toNNReal z) =
      z * ∫ s in (0 : ℝ)..(t : ℝ), s * Real.exp s := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [linearFbm_apply, Real.coe_toNNReal s hs.1.le]; ring
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt (fun r : ℝ ↦ (r - 1) * Real.exp r) (s * Real.exp s) s := fun s _ ↦
    (((hasDerivAt_id s).sub_const 1).mul (Real.hasDerivAt_exp s)).congr_deriv
      (by simp only [id_eq]; ring)
  have hint_eval :
      (∫ s in (0 : ℝ)..(t : ℝ), s * Real.exp s) = ((t : ℝ) - 1) * Real.exp (t : ℝ) + 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [zero_sub, Real.exp_zero]; ring
  rw [hint, hint_eval, linearFbm_apply]
  have hexp : Real.exp (-(t : ℝ)) * Real.exp (t : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -ε * z * ((t : ℝ) - 1) * hexp

/-- **Exact running maximum of `fracOrnsteinUhlenbeckStd ε linearFbm`**: for `0 ≤ ε`,
`sup_{t ∈ [0, T]} X^ε_t(z) = ε * (1 - exp (-T)) * max 0 z`. -/
theorem processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm {ε : ℝ} (hε : 0 ≤ ε)
    (T : ℝ≥0) (z : ℝ) :
    ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T z =
      ε * (1 - Real.exp (-(T : ℝ))) * max 0 z := by
  have hXc := continuous_fracOrnsteinUhlenbeckStd ε (continuous_linearFbm z)
  have h1m_nonneg : ∀ t : ℝ≥0, 0 ≤ 1 - Real.exp (-(t : ℝ)) := fun t ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))
  have h1m_mono : ∀ {t : ℝ≥0}, t ≤ T → 1 - Real.exp (-(t : ℝ)) ≤ 1 - Real.exp (-(T : ℝ)) :=
    fun h ↦ by linarith [Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr h))]
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz]
    refine le_antisymm ((ProbabilityTheory.processRunningMax_le_iff hXc T _).mpr fun t ht ↦ ?_) ?_
    · rw [fracOrnsteinUhlenbeckStd_linearFbm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1m_mono ht.2) hε) hz
    · rw [← fracOrnsteinUhlenbeckStd_linearFbm ε T z]
      exact ProbabilityTheory.le_processRunningMax_of_mem_Icc hXc ⟨bot_le, le_rfl⟩
  · rw [max_eq_left hz, mul_zero]
    refine le_antisymm ((ProbabilityTheory.processRunningMax_le_iff hXc T _).mpr fun t _ ↦ ?_) ?_
    · rw [fracOrnsteinUhlenbeckStd_linearFbm]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε (h1m_nonneg t)) hz
    · simpa only [fracOrnsteinUhlenbeckStd_zero] using
        ProbabilityTheory.le_processRunningMax_of_mem_Icc hXc
          (⟨le_rfl, bot_le⟩ : (0 : ℝ≥0) ∈ Icc 0 T)

/-- **Exact expectation of the running maximum for the `H = 1` linear fOU process**: for `0 ≤ ε`,
`∫ z, sup_{t ∈ [0, T]} X^ε_t(z) ∂gaussianReal 0 1 = ε * (1 - exp (-T)) / √(2 * π)`. -/
theorem integral_processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm {ε : ℝ} (hε : 0 ≤ ε)
    (T : ℝ≥0) :
    ∫ z, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T z
        ∂gaussianReal 0 1 =
      ε * (1 - Real.exp (-(T : ℝ))) / √(2 * Real.pi) := by
  simp_rw [processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm hε T]; rw [integral_const_mul]
  have hmax : (fun z : ℝ ↦ max 0 z) = fun z : ℝ ↦ (z + |z|) / 2 := funext fun z ↦ by
    rcases le_total z 0 with h | h
    · rw [max_eq_left h, abs_of_nonpos h]; ring
    · rw [max_eq_right h, abs_of_nonneg h]; ring
  have hint_pos : ∫ z : ℝ, max 0 z ∂gaussianReal 0 1 = √(2 / Real.pi) / 2 := by
    have hint_id : Integrable (fun a : ℝ ↦ a) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hint_zero : ∫ a : ℝ, a ∂gaussianReal 0 1 = 0 := by simp
    rw [hmax, integral_div,
      integral_add hint_id (TauCeti.Probability.integrable_abs_gaussianReal 0 1),
      hint_zero, zero_add, TauCeti.Probability.integral_abs_gaussianReal 1,
      NNReal.coe_one, mul_one]
  have hsqrt_id : √(2 / Real.pi) / 2 = 1 / √(2 * Real.pi) := by
    rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by positivity))]
    calc √(2 / Real.pi) / 2 * √(2 * Real.pi)
        = (√(2 / Real.pi) * √(2 * Real.pi)) / 2 := by ring
      _ = √((2 / Real.pi) * (2 * Real.pi)) / 2 := by rw [← Real.sqrt_mul (by positivity)]
      _ = √4 / 2 := by congr 2; field_simp [Real.pi_ne_zero]; norm_num
      _ = 1 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num
  rw [hint_pos, hsqrt_id]; ring

/-- Exceedance set `{sup_{t ∈ [0, T]} X^ε_t > u}` for the `H = 1` linear fOU process equals
`Set.Ioi (u / (ε * (1 - exp (-T))))` whenever `0 < ε`, `0 < T`, and `0 < u`. -/
theorem lt_processRunningMax_linearFbm_eq_Ioi {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0} (hT : 0 < T)
    {u : ℝ} (hu : 0 < u) :
    {z : ℝ | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T z} =
      Set.Ioi (u / (ε * (1 - Real.exp (-(T : ℝ))))) := by
  have hc_pos : 0 < ε * (1 - Real.exp (-(T : ℝ))) :=
    mul_pos hε (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hT))))
  ext z; rw [Set.mem_ofPred_eq, Set.mem_Ioi,
    processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm hε.le T z]
  constructor
  · intro hz
    have hdiv : u / (ε * (1 - Real.exp (-(T : ℝ)))) < max 0 z := (div_lt_iff₀' hc_pos).mpr hz
    have hpos : 0 < max 0 z := lt_trans (div_pos hu hc_pos) hdiv
    rwa [max_eq_right (le_of_not_ge fun hle ↦ hpos.ne' (max_eq_left hle))] at hdiv
  · intro hz
    rw [max_eq_right (lt_trans (div_pos hu hc_pos) hz).le]
    exact (div_lt_iff₀' hc_pos).mp hz

/-- Hitting-time event `{τ_u < T}` for the `H = 1` linear fOU process equals
`Set.Ioi (u / (ε * (1 - exp (-T))))` whenever `0 < ε`, `0 < T`, and `0 < u`. -/
theorem hittingTimeFOU_lt_linearFbm_eq_Ioi {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0} (hT : 0 < T)
    {u : ℝ} (hu : 0 < u) :
    {z : ℝ | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε linearFbm) u z < (T : WithTop ℝ≥0)} =
      Set.Ioi (u / (ε * (1 - Real.exp (-(T : ℝ))))) := by
  have hc_pos : 0 < ε * (1 - Real.exp (-(T : ℝ))) :=
    mul_pos hε (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hT))))
  ext z; rw [Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · intro hhit
    rw [hittingTimeFOU_eq_hittingAfter, MeasureTheory.hittingAfter_lt_iff] at hhit
    obtain ⟨t, ht, hle⟩ := hhit
    rw [Set.mem_Ici, fracOrnsteinUhlenbeckStd_linearFbm] at hle
    have h1mt_nonneg : 0 ≤ 1 - Real.exp (-(t : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))
    have hz_pos : 0 < z := by
      by_contra hz_le; push Not at hz_le
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε.le h1mt_nonneg) hz_le]
    have hexp_lt : Real.exp (-(T : ℝ)) < Real.exp (-(t : ℝ)) :=
      Real.exp_lt_exp.mpr (neg_lt_neg (NNReal.coe_lt_coe.mpr ht.2))
    exact (div_lt_iff₀' hc_pos).mpr (hle.trans_lt (by nlinarith))
  · intro hz
    have hlt_max :
        u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T z := by
      have hz_mem : z ∈ {w : ℝ |
          u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T w} := by
        rw [lt_processRunningMax_linearFbm_eq_Ioi hε hT hu, Set.mem_Ioi]; exact hz
      exact hz_mem
    exact hittingTimeFOU_lt_of_lt_processRunningMax
      (continuous_fracOrnsteinUhlenbeckStd ε (continuous_linearFbm z)) hT hlt_max

/-- **Exact hitting-time and running-maximum event identity** on the `H = 1` linear fOU
model: `{τ_u < T} = {sup_{t ∈ [0, T]} X^ε_t > u}` for `0 < ε`, `0 < T`, and `0 < u`. -/
theorem hittingTimeFOU_lt_linearFbm_eq_lt_processRunningMax {ε : ℝ} (hε : 0 < ε)
    {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    {z : ℝ | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε linearFbm) u z < (T : WithTop ℝ≥0)} =
      {z : ℝ |
        u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T z} :=
  (hittingTimeFOU_lt_linearFbm_eq_Ioi hε hT hu).trans
    (lt_processRunningMax_linearFbm_eq_Ioi hε hT hu).symm

/-- **Strict set-inclusion witness on a genuine continuous fractional Brownian motion**: there
exist a probability space `(Ω, P)`, Hurst parameter `H ∈ (0, 1]`, an everywhere-continuous
fractional Brownian motion `B` starting at `0`, noise intensity `ε > 0`, horizon `T > 0`, level
`u > 0`, and sample point `ω₀ : Ω` such that `X = fracOrnsteinUhlenbeckStd ε B` satisfies
`hittingTimeFOU X u ω₀ < T` while `processRunningMax X T ω₀ ≤ u` (so the set equality
`{τ_u < T} = {sup_{t ∈ [0, T]} X_t > u}` fails pathwise). -/
theorem exists_continuous_hittingTimeFOU_lt_and_processRunningMax_le :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (ε : ℝ) (T : ℝ≥0) (u : ℝ) (ω₀ : Ω),
      H ∈ Ioc (0 : ℝ) 1 ∧ IsFractionalBrownianMotion H B P ∧
      (∀ ω, Continuous (B · ω)) ∧ (∀ ω, B 0 ω = 0) ∧
      0 < ε ∧ 0 < T ∧ 0 < u ∧
      hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω₀ < (T : WithTop ℝ≥0) ∧
      ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω₀ ≤ u ∧
      {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≠
        {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} := by
  let Y : ℝ≥0 → ℝ := fun t ↦ 1 - |(t : ℝ) - 1|
  have hY_cont : Continuous Y := by dsimp [Y]; fun_prop
  let B₀ : ℝ≥0 → ℝ := fun t ↦ Y t + ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal
  have hB₀_cont : Continuous B₀ :=
    hY_cont.add ((intervalIntegral.continuous_primitive
      (fun a b ↦ (hY_cont.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe)
  let B : ℝ≥0 → ℝ → ℝ := fun t z ↦ if z = 0 then B₀ t else linearFbm t z
  have hB_cont (z : ℝ) : Continuous (B · z) := by
    by_cases hz : z = 0
    · simpa only [B, hz, ↓reduceIte] using hB₀_cont
    · simpa only [B, hz, ↓reduceIte] using continuous_linearFbm z
  have hB_zero (z : ℝ) : B 0 z = 0 := by
    by_cases hz : z = 0 <;> simp [B, B₀, Y, hz]
  have hae_ne : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
    rw [ae_iff]
    have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := 0)), lintegral_zero_measure]
    convert h0 using 2
    ext z; simp
  have hB_fbm : IsFractionalBrownianMotion 1 B (gaussianReal 0 1) :=
    isFractionalBrownianMotion_linearFbm.congr
      (fun t ↦ hae_ne.mono fun z hz ↦ by simp [B, hz])
      (Eventually.of_forall hB_cont)
  have hX_eq : (fun t ↦ fracOrnsteinUhlenbeckStd 1 B t 0) = Y := by
    refine (ProbabilityTheory.eq_ornsteinUhlenbeckPathwise_of_integral_eq 1 0 1 0
      (hB_cont 0) hY_cont fun t ↦ ?_).symm
    have hB0_t : B t 0 = Y t + ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal := by simp [B, B₀]
    simp only [hB_zero 0, hB0_t, sub_zero, one_mul, zero_sub]; ring
  have hhit : hittingTimeFOU (fracOrnsteinUhlenbeckStd 1 B) 1 0 < ((2 : ℝ≥0) : WithTop ℝ≥0) := by
    have h1 : fracOrnsteinUhlenbeckStd 1 B 1 0 ∈ Set.Ici (1 : ℝ) := by
      rw [congrFun hX_eq 1]; simp [Y]
    exact lt_of_le_of_lt (MeasureTheory.hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ 1) h1)
      (WithTop.coe_lt_coe.mpr (by norm_num))
  have hmax : ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 B) 2 0 ≤ 1 := by
    rw [ProbabilityTheory.processRunningMax_le_iff
      (continuous_fracOrnsteinUhlenbeckStd 1 (hB_cont 0)) 2]
    intro t _; rw [congrFun hX_eq t]; dsimp [Y]; linarith [abs_nonneg ((t : ℝ) - 1)]
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, 1, B, 1, 2, 1, 0,
    by norm_num, hB_fbm, hB_cont, hB_zero, one_pos, by norm_num, one_pos, hhit, hmax, ?_⟩
  intro heq
  have hmem : (0 : ℝ) ∈ {z |
      (1 : ℝ) < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 B) 2 z} :=
    heq ▸ hhit
  exact not_lt_of_ge hmax hmem

end LinearFbmModel

end Papers.arxiv_2408_08240
