module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00822.BetweenHostBetaRegimes
public import Papers.arxiv_2404_00822.HomogeneousAndGeneralExpected

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Between-Host Heterogeneous Infectivity and Beta Model `C₁`

This module formalizes General Model `C` (`subsec:ModelC`), exact Beta Model `C₁` (`sec:C1`),
quantitative Robbins-Stirling Gamma-ratio asymptotics via
`PaperLib.Analysis.SpecialFunctions.StirlingGamma`, and the exact boundary limits of
`P^{(C₁)}` (`eq:lim_PC1_mu+-`, `eq:limPC1_vx0`, `eq:limPC1_vxvmax`) from Section 4.4 of
Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under standard Lean
axioms. (The Stirling approximation `P^{(\tilde{C₁})}` and Proposition `pro:slope_C1` live in
`Papers.«arxiv-2404.00822».BetweenHostBetaApprox`.)

## Main declarations

* `Papers.«arxiv-2404.00822».betweenHostInfectionProb`,
  `Papers.«arxiv-2404.00822».betweenHostInfectionProbReal`,
  `Papers.«arxiv-2404.00822».betweenHostInfectionProb_eq_expectedInfectionProb_dirac`,
  `Papers.«arxiv-2404.00822».betweenHostInfectionProb_le_homogeneous`: general Model `C`
  expected infection probability across between-host infectivity distribution `μX`, `[0, 1]`
  bounds, reduction from `expectedInfectionProb` at zero dose variance (`v_n = 0`), and Jensen
  comparison against homogeneous infectivity.
* `Papers.«arxiv-2404.00822».betaModelInfectionProb`,
  `Papers.«arxiv-2404.00822».betaModelInfectionProbMV`,
  `Papers.«arxiv-2404.00822».betweenHostInfectionProb_betaMeasure`,
  `Papers.«arxiv-2404.00822».betaModelInfectionProb_strictMonoOn_left`,
  `Papers.«arxiv-2404.00822».betaModelInfectionProb_strictAntiOn_right`: Beta Model `C₁` closed
  form in `(α, β)` and `(μ_x, v_x)` coordinates, exact bridge to
  `ProbabilityTheory.betaMeasure`, `(0, 1)` range bounds, and strict monotonicity/antitonicity in
  `α`, `β`, and dose `n`.
* `Papers.«arxiv-2404.00822».exists_abs_log_Gamma_add_div_Gamma_mul_rpow_sub_le`,
  `Papers.«arxiv-2404.00822».exists_abs_Gamma_add_div_Gamma_mul_rpow_sub_one_le`,
  `Papers.«arxiv-2404.00822».tendsto_Gamma_add_div_Gamma_mul_rpow`: quantitative Stirling
  Gamma-ratio asymptotics.
* `Papers.«arxiv-2404.00822».tendsto_betaModelInfectionProbMV_meanLower`,
  `Papers.«arxiv-2404.00822».tendsto_betaModelInfectionProbMV_meanUpper`,
  `Papers.«arxiv-2404.00822».tendsto_betaModelInfectionProbMV_zero`,
  `Papers.«arxiv-2404.00822».tendsto_betaModelInfectionProbMV_vmax`: exact boundary limits of
  `P^{(C₁)}` at `μ_x^±(v_x)`, as `v_x ↘ 0` (recovering Model `A`), and as `v_x ↗ v_max(μ_x)`.

## Source correspondence

* Section 4.4 (`\label{subsec:ModelC}`, `\label{sec:C1}`), Eqs. `eq:Pinv_C`, `eq:Pinf_C1`,
  `eq:lim_PC1_mu+-`, `eq:limPC1_vx0`, and `eq:limPC1_vxvmax` of `arXiv:2404.00822v1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology

namespace Papers.arxiv_2404_00822

/-! ### General Model `C` (`subsec:ModelC`, Eq. `eq:Pinv_C`) -/

/-- Expected probability of infection `P^{(C)}(μX, n) = ∫ P^{(A)}(x, n) dμX(x)` for a
between-host infectivity distribution `μX : Measure ℝ` and homogeneous discrete dose `n`. -/
def betweenHostInfectionProb (μX : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x, homogeneousInfectionProb x n ∂μX

/-- Unfolding lemma for `betweenHostInfectionProb`. -/
theorem betweenHostInfectionProb_def (μX : Measure ℝ) (n : ℕ) :
    betweenHostInfectionProb μX n = ∫ x, homogeneousInfectionProb x n ∂μX := by
  rfl

/-- Real-exponent Model `C` expected probability of infection
`∫ (1 - (1 - x) ^ μ) dμX(x)`. -/
def betweenHostInfectionProbReal (μX : Measure ℝ) (μ : ℝ) : ℝ :=
  ∫ x, homogeneousInfectionProbReal x μ ∂μX

/-- Unfolding lemma for `betweenHostInfectionProbReal`. -/
theorem betweenHostInfectionProbReal_def (μX : Measure ℝ) (μ : ℝ) :
    betweenHostInfectionProbReal μX μ = ∫ x, homogeneousInfectionProbReal x μ ∂μX := by
  rfl

/-- Casting a natural-number dose to `ℝ` identifies `betweenHostInfectionProbReal` with
`betweenHostInfectionProb`. -/
@[simp]
theorem betweenHostInfectionProbReal_natCast (μX : Measure ℝ) (n : ℕ) :
    betweenHostInfectionProbReal μX (n : ℝ) = betweenHostInfectionProb μX n := by
  simp [betweenHostInfectionProbReal_def, betweenHostInfectionProb_def]

/-- Zero dose gives zero between-host infection probability. -/
@[simp, grind =]
theorem betweenHostInfectionProb_zero (μX : Measure ℝ) :
    betweenHostInfectionProb μX 0 = 0 := by
  simp [betweenHostInfectionProb_def]

/-- Zero real-valued dose gives zero between-host infection probability. -/
@[simp, grind =]
theorem betweenHostInfectionProbReal_zero (μX : Measure ℝ) :
    betweenHostInfectionProbReal μX 0 = 0 := by
  simp [betweenHostInfectionProbReal_def]

/-- A single-microbe dose gives expected infection probability equal to the mean infectivity. -/
@[simp]
theorem betweenHostInfectionProb_one (μX : Measure ℝ) :
    betweenHostInfectionProb μX 1 = ∫ x, x ∂μX := by
  simp [betweenHostInfectionProb_def]

private lemma integrable_homogeneousInfectionProb {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun x ↦ homogeneousInfectionProb x n) μX := by
  have hm : Measurable (fun x : ℝ ↦ homogeneousInfectionProb x n) := by
    simp only [homogeneousInfectionProb_def]
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hX] with x hx
  have hmem := homogeneousInfectionProb_mem_Icc hx n
  rw [Real.norm_of_nonneg hmem.1]
  exact hmem.2

private lemma integrable_homogeneousInfectionProbReal {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    Integrable (fun x ↦ homogeneousInfectionProbReal x μ) μX := by
  have hm : Measurable (fun x : ℝ ↦ homogeneousInfectionProbReal x μ) := by
    simp only [homogeneousInfectionProbReal_def]
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hX] with x hx
  have hmem := homogeneousInfectionProbReal_mem_Icc hx hμ
  rw [Real.norm_of_nonneg hmem.1]
  exact hmem.2

/-- Nonnegativity of `betweenHostInfectionProb` for probability measures carried on `[0, 1]`. -/
theorem betweenHostInfectionProb_nonneg (μX : Measure ℝ)
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ betweenHostInfectionProb μX n := by
  rw [betweenHostInfectionProb_def]
  exact integral_nonneg_of_ae (hX.mono fun _ hx ↦ homogeneousInfectionProb_nonneg hx n)

/-- Upper bound `≤ 1` for `betweenHostInfectionProb`. -/
theorem betweenHostInfectionProb_le_one (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    betweenHostInfectionProb μX n ≤ 1 := by
  rw [betweenHostInfectionProb_def]
  calc
    ∫ x, homogeneousInfectionProb x n ∂μX ≤ ∫ _ : ℝ, (1 : ℝ) ∂μX :=
      integral_mono_ae (integrable_homogeneousInfectionProb hX n) (integrable_const 1)
        (hX.mono fun _ hx ↦ homogeneousInfectionProb_le_one hx.2 n)
    _ = 1 := by simp

/-- `[0, 1]` range of `betweenHostInfectionProb`. -/
theorem betweenHostInfectionProb_mem_Icc (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    betweenHostInfectionProb μX n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨betweenHostInfectionProb_nonneg μX hX n, betweenHostInfectionProb_le_one μX hX n⟩

/-- Nonnegativity of `betweenHostInfectionProbReal` for `0 ≤ μ`. -/
theorem betweenHostInfectionProbReal_nonneg (μX : Measure ℝ)
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ betweenHostInfectionProbReal μX μ := by
  rw [betweenHostInfectionProbReal_def]
  exact integral_nonneg_of_ae (hX.mono fun _ hx ↦ homogeneousInfectionProbReal_nonneg hx hμ)

/-- Upper bound `≤ 1` for `betweenHostInfectionProbReal`. -/
theorem betweenHostInfectionProbReal_le_one (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    betweenHostInfectionProbReal μX μ ≤ 1 := by
  rw [betweenHostInfectionProbReal_def]
  calc
    ∫ x, homogeneousInfectionProbReal x μ ∂μX ≤ ∫ _ : ℝ, (1 : ℝ) ∂μX :=
      integral_mono_ae (integrable_homogeneousInfectionProbReal hX hμ) (integrable_const 1)
        (hX.mono fun _ hx ↦ homogeneousInfectionProbReal_le_one hx.2 μ)
    _ = 1 := by simp

/-- `[0, 1]` range of `betweenHostInfectionProbReal`. -/
theorem betweenHostInfectionProbReal_mem_Icc (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    betweenHostInfectionProbReal μX μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨betweenHostInfectionProbReal_nonneg μX hX hμ, betweenHostInfectionProbReal_le_one μX hX hμ⟩

/-- Model `C` is the degenerate-dose (`v_n = 0`, `μN = Measure.dirac n`) specialization of
`expectedInfectionProb`. -/
theorem betweenHostInfectionProb_eq_expectedInfectionProb_dirac
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    expectedInfectionProb μX (Measure.dirac n) = betweenHostInfectionProb μX n := by
  rw [expectedInfectionProb_def, betweenHostInfectionProb_def]
  have hinter : ∀ x : ℝ, ∫ m : ℕ, (1 - x) ^ m ∂Measure.dirac n = (1 - x) ^ n :=
    fun x ↦ integral_dirac (fun m : ℕ ↦ (1 - x) ^ m) n
  simp_rw [hinter]
  have hint_pow : Integrable (fun x : ℝ ↦ (1 - x) ^ n) μX := by
    have hm : Measurable (fun x : ℝ ↦ (1 - x) ^ n) :=
      (measurable_const.sub measurable_id).pow_const n
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) n)]
    exact pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  have hrew : (fun x : ℝ ↦ homogeneousInfectionProb x n) = fun x ↦ (1 : ℝ) - (1 - x) ^ n := by
    ext x
    exact homogeneousInfectionProb_def x n
  rw [hrew, integral_sub (integrable_const 1) hint_pow]
  simp

/-- Monotonicity of `betweenHostInfectionProb` with respect to the discrete dose `n`. -/
theorem betweenHostInfectionProb_mono_dose (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (betweenHostInfectionProb μX) := by
  intro m n hmn
  rw [betweenHostInfectionProb_def, betweenHostInfectionProb_def]
  exact integral_mono_ae (integrable_homogeneousInfectionProb hX m)
    (integrable_homogeneousInfectionProb hX n)
    (hX.mono fun _ hx ↦ homogeneousInfectionProb_mono_dose hx hmn)

/-- Jensen comparison for Model `C`: for any `1 ≤ μ`, between-host heterogeneity in infectivity
does not increase the expected infection probability above Model `A` at the mean infectivity. -/
theorem betweenHostInfectionProbReal_le_homogeneous (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : 1 ≤ μ) :
    betweenHostInfectionProbReal μX μ ≤ homogeneousInfectionProbReal (∫ x, x ∂μX) μ := by
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ
  have hcont : Continuous (fun x : ℝ ↦ (1 - x) ^ μ) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hμ0
  have hint_g : Integrable (fun x : ℝ ↦ (1 - x) ^ μ) μX := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) μ)]
    exact Real.rpow_le_one (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1) hμ0
  have hint_id : Integrable (id : ℝ → ℝ) μX := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ ↦ (1 - x) ^ μ) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linear_combination -hab
    dsimp only
    rw [hlin]
    exact (convexOn_rpow hμ).2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2) ha hb hab
  have hj := hconv.map_integral_le hcont.continuousOn isClosed_Icc hX hint_id hint_g
  have hrew : (fun x : ℝ ↦ homogeneousInfectionProbReal x μ) = fun x ↦ (1 : ℝ) - (1 - x) ^ μ := by
    ext x
    exact homogeneousInfectionProbReal_def x μ
  rw [betweenHostInfectionProbReal_def, hrew, integral_sub (integrable_const 1) hint_g,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    homogeneousInfectionProbReal_def]
  exact sub_le_sub_left hj 1

/-- Discrete-dose Jensen comparison for Model `C`: for every `n : ℕ`,
`betweenHostInfectionProb μX n ≤ homogeneousInfectionProb (∫ x, x ∂μX) n`. -/
theorem betweenHostInfectionProb_le_homogeneous (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    betweenHostInfectionProb μX n ≤ homogeneousInfectionProb (∫ x, x ∂μX) n := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hj := betweenHostInfectionProbReal_le_homogeneous μX hX h1
    rw [← betweenHostInfectionProbReal_natCast, ← homogeneousInfectionProbReal_natCast]
    simpa only [Nat.cast_add, Nat.cast_one] using hj

/-! ### Example `C₁`: Beta-distributed between-host infectivity (`sec:C1`, Eq. `eq:Pinf_C1`) -/

/-- Closed-form Beta Model `C₁` expected infection probability
`P^{(C₁)}(α, β, n) = 1 - Γ(α + β) * Γ(n + β) / (Γ(β) * Γ(n + α + β))`. -/
def betaModelInfectionProb (α β n : ℝ) : ℝ :=
  1 - Real.Gamma (α + β) * Real.Gamma (n + β) / (Real.Gamma β * Real.Gamma (n + α + β))

/-- Unfolding lemma for `betaModelInfectionProb`. -/
theorem betaModelInfectionProb_def (α β n : ℝ) :
    betaModelInfectionProb α β n =
      1 - Real.Gamma (α + β) * Real.Gamma (n + β) / (Real.Gamma β * Real.Gamma (n + α + β)) := by
  rfl

/-- Mean-variance parameterization `P^{(C₁)}(μ_x, v_x, n)` obtained via
`(betaAlphaOfMoments μx vx, betaBetaOfMoments μx vx)`. -/
def betaModelInfectionProbMV (μx vx n : ℝ) : ℝ :=
  betaModelInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) n

/-- Unfolding lemma for `betaModelInfectionProbMV`. -/
theorem betaModelInfectionProbMV_def (μx vx n : ℝ) :
    betaModelInfectionProbMV μx vx n =
      betaModelInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) n := by
  rfl

/-- Real-exponent Model `C` integral over `ProbabilityTheory.betaMeasure α β` evaluates to
`betaModelInfectionProb α β μ` for all `0 < α, 0 < β`, and `0 ≤ μ`. -/
theorem betweenHostInfectionProbReal_betaMeasure {α β μ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 ≤ μ) :
    betweenHostInfectionProbReal (betaMeasure α β) μ = betaModelInfectionProb α β μ := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have heq : (fun x : ℝ ↦ (1 - x) ^ μ) = fun x : ℝ ↦ x ^ (0 : ℝ) * (1 - x) ^ μ := by
    ext x
    rw [Real.rpow_zero, one_mul]
  have hint : Integrable (fun x : ℝ ↦ (1 - x) ^ μ) (betaMeasure α β) := by
    rw [heq]
    exact (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ).mpr
      ⟨by simpa using hα, by linarith⟩
  have hrew : (fun x : ℝ ↦ homogeneousInfectionProbReal x μ) = fun x ↦ (1 : ℝ) - (1 - x) ^ μ := by
    ext x
    exact homogeneousInfectionProbReal_def x μ
  rw [betweenHostInfectionProbReal_def, hrew, integral_sub (integrable_const 1) hint,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hmom : ∫ x : ℝ, (1 - x) ^ μ ∂betaMeasure α β = beta α (β + μ) / beta α β := by
    have hq : 0 < α + (0 : ℝ) := by simpa using hα
    have hs : 0 < β + μ := by linarith
    rw [heq, TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ hq hs]
    simp
  rw [hmom, betaModelInfectionProb_def, beta, beta]
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hGμβ : Real.Gamma (μ + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < μ + β)).ne'
  have hGμαβ : Real.Gamma (μ + α + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < μ + α + β)).ne'
  rw [show β + μ = μ + β by ring, show α + (μ + β) = μ + α + β by ring]
  field_simp [hGα, hGβ, hGαβ, hGμβ, hGμαβ]

/-- Exact Beta-distributed between-host infection probability formula for discrete doses `n : ℕ`. -/
theorem betweenHostInfectionProb_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    betweenHostInfectionProb (betaMeasure α β) n = betaModelInfectionProb α β (n : ℝ) := by
  rw [← betweenHostInfectionProbReal_natCast]
  exact betweenHostInfectionProbReal_betaMeasure hα hβ (Nat.cast_nonneg n)

/-- At zero dose `n = 0`, `betaModelInfectionProb α β 0 = 0` for `0 < β, 0 < α + β`. -/
@[simp, grind =]
theorem betaModelInfectionProb_zero_right {α β : ℝ} (hβ : 0 < β) (hαβ : 0 < α + β) :
    betaModelInfectionProb α β 0 = 0 := by
  rw [betaModelInfectionProb_def, zero_add, zero_add]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos hαβ).ne'
  field_simp [hGβ, hGαβ]
  ring

/-- At unit dose `n = 1`, `betaModelInfectionProb α β 1 = α / (α + β)`. -/
@[simp]
theorem betaModelInfectionProb_one_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaModelInfectionProb α β 1 = α / (α + β) := by
  rw [betaModelInfectionProb_def, show (1 : ℝ) + β = β + 1 by ring,
    show (1 : ℝ) + α + β = (α + β) + 1 by ring,
    Real.Gamma_add_one hβ.ne', Real.Gamma_add_one (add_pos hα hβ).ne']
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  field_simp [hGβ, hGαβ, hαβ]
  ring

private lemma gamma_add_natCast_eq_prod {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.Gamma (y + n) = (∏ i ∈ Finset.range n, (y + i)) * Real.Gamma y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : y + (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hyn, ih, Finset.prod_range_succ]
    ring

/-- Finite-product representation of `betaModelInfectionProb α β n` for natural-number doses `n`. -/
theorem betaModelInfectionProb_natCast_eq_one_sub_prod {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    betaModelInfectionProb α β (n : ℝ) = 1 - ∏ i ∈ Finset.range n, (β + i) / (α + β + i) := by
  rw [betaModelInfectionProb_def, add_comm (n : ℝ) β, add_assoc (n : ℝ) α β,
    add_comm (n : ℝ) (α + β), Finset.prod_div_distrib,
    gamma_add_natCast_eq_prod hβ n, gamma_add_natCast_eq_prod (add_pos hα hβ) n]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hp : (∏ i ∈ Finset.range n, (α + β + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (by positivity)
  field_simp [hGβ, hGαβ, hp]

/-- For `0 < α, 0 < β, 0 < n`, `betaModelInfectionProb α β n ∈ (0, 1)`. -/
theorem betaModelInfectionProb_mem_Ioo {α β n : ℝ} (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) :
    betaModelInfectionProb α β n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaModelInfectionProb_def, Set.mem_Ioo]
  have hrat_pos : 0 < Real.Gamma (α + β) * Real.Gamma (n + β) /
      (Real.Gamma β * Real.Gamma (n + α + β)) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (add_pos hα hβ)) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos hβ) (Real.Gamma_pos_of_pos (by linarith)))
  have hanti := Real.strictAntiOn_shiftedGammaRatio (a := (0 : ℝ)) (b := α) hα
    (show 0 < (0 : ℝ) + β by linarith) (show 0 < (0 : ℝ) + (n + β) by linarith) (by linarith)
  rw [Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def, zero_add, zero_add] at hanti
  have hlt1 : Real.Gamma (n + β) / Real.Gamma (n + α + β) <
      Real.Gamma β / Real.Gamma (α + β) := by
    rw [show n + α + β = α + (n + β) by ring]
    exact hanti
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have hGnαβ : 0 < Real.Gamma (n + α + β) := Real.Gamma_pos_of_pos (by linarith)
  have hrat_lt : Real.Gamma (α + β) * Real.Gamma (n + β) /
      (Real.Gamma β * Real.Gamma (n + α + β)) < 1 := by
    rw [div_lt_one (mul_pos hGβ hGnαβ)]
    have := (div_lt_div_iff₀ hGnαβ hGαβ).mp hlt1
    linarith
  exact ⟨sub_pos.mpr hrat_lt, sub_lt_self 1 hrat_pos⟩

/-- For `0 < α, 0 < β, 0 ≤ n`, `betaModelInfectionProb α β n ∈ [0, 1]`. -/
theorem betaModelInfectionProb_mem_Icc {α β n : ℝ} (hα : 0 < α) (hβ : 0 < β) (hn : 0 ≤ n) :
    betaModelInfectionProb α β n ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp [betaModelInfectionProb_zero_right hβ (add_pos hα hβ)]
  · exact Set.Ioo_subset_Icc_self (betaModelInfectionProb_mem_Ioo hα hβ hpos)

/-- Strict monotonicity of `betaModelInfectionProb` in the first shape parameter `α > 0`. -/
theorem betaModelInfectionProb_strictMonoOn_left {β n : ℝ} (hβ : 0 < β) (hn : 0 < n) :
    StrictMonoOn (fun α ↦ betaModelInfectionProb α β n) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  simp only [betaModelInfectionProb_def]
  refine sub_lt_sub_left ?_ 1
  have hanti := Real.strictAntiOn_shiftedGammaRatio (a := β) (b := n + β) (by linarith)
    (show 0 < β + α₁ by linarith [Set.mem_Ioi.mp hα₁])
    (show 0 < β + α₂ by linarith [Set.mem_Ioi.mp hα₂]) hlt
  rw [Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def] at hanti
  have hGnβ : 0 < Real.Gamma (n + β) / Real.Gamma β :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hβ)
  have hmul := mul_lt_mul_of_pos_left hanti hGnβ
  have heq (α : ℝ) : Real.Gamma (α + β) * Real.Gamma (n + β) /
      (Real.Gamma β * Real.Gamma (n + α + β)) =
      (Real.Gamma (n + β) / Real.Gamma β) * (Real.Gamma (β + α) / Real.Gamma (n + β + α)) := by
    rw [add_comm α β, show n + α + β = n + β + α by ring]
    ring
  rw [heq α₁, heq α₂]
  exact hmul

/-- Strict antitonicity of `betaModelInfectionProb` in the second shape parameter `β > 0`. -/
theorem betaModelInfectionProb_strictAntiOn_right {α n : ℝ} (hα : 0 < α) (hn : 0 < n) :
    StrictAntiOn (fun β ↦ betaModelInfectionProb α β n) (Set.Ioi 0) := by
  let F : ℝ → ℝ := fun x ↦ Real.shiftedGammaRatio n 0 x
  let g : ℝ → ℝ := fun x ↦ Real.log (F x) - Real.log (F (α + x))
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt g
          ((Real.digamma (n + x) - Real.digamma x) -
            (Real.digamma (n + (α + x)) - Real.digamma (α + x))) x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hnx0 : 0 < n + x := by linarith
      have hax0 : 0 < α + x := by linarith
      have hnax0 : 0 < n + (α + x) := by linarith
      have hF1 : HasDerivAt F (F x * (Real.digamma (n + x) - Real.digamma x)) x := by
        simpa [F] using Real.hasDerivAt_shiftedGammaRatio (a := n) (b := 0) (x := x)
          hnx0 (by simpa using hx0)
      have hF2 : HasDerivAt (fun y ↦ F (α + y))
          (F (α + x) * (Real.digamma (n + (α + x)) - Real.digamma (α + x))) x := by
        simpa [F, Function.comp_def, mul_one] using
          (Real.hasDerivAt_shiftedGammaRatio (a := n) (b := 0) (x := α + x)
            hnax0 (by simpa using hax0)).comp x ((hasDerivAt_id x).const_add α)
      have hlog1 : HasDerivAt (fun y ↦ Real.log (F y))
          (Real.digamma (n + x) - Real.digamma x) x := by
        have hFpos : F x ≠ 0 :=
          (Real.shiftedGammaRatio_pos (a := n) (b := 0) (x := x) hnx0 (by simpa using hx0)).ne'
        refine (hF1.log hFpos).congr_deriv ?_
        field_simp [hFpos]
      have hlog2 : HasDerivAt (fun y ↦ Real.log (F (α + y)))
          (Real.digamma (n + (α + x)) - Real.digamma (α + x)) x := by
        have hFpos : F (α + x) ≠ 0 :=
          (Real.shiftedGammaRatio_pos (a := n) (b := 0) (x := α + x)
            hnax0 (by simpa using hax0)).ne'
        refine (hF2.log hFpos).congr_deriv ?_
        field_simp [hFpos]
      exact hlog1.sub hlog2
    have hg_cont : ContinuousOn g (Set.Ioi 0) := fun x hx ↦
      (hg_deriv x hx).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hg_deriv x hx).deriv]
    have hx0 : 0 < x := hx
    have hnax0 : 0 < x + α + n := by linarith
    let t : ℝ := α / (α + n)
    have ht0 : 0 < t := div_pos hα (by linarith)
    have ht1 : 0 < 1 - t := by
      have : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hconc1 := Real.strictConcaveOn_digamma_Ioi.2 (Set.mem_Ioi.mpr hx0)
      (Set.mem_Ioi.mpr hnax0) (by linarith : x ≠ x + α + n) ht0 ht1 (by ring : t + (1 - t) = 1)
    have hconc2 := Real.strictConcaveOn_digamma_Ioi.2 (Set.mem_Ioi.mpr hx0)
      (Set.mem_Ioi.mpr hnax0) (by linarith : x ≠ x + α + n) ht1 ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at hconc1 hconc2
    have hpt1 : t * x + (1 - t) * (x + α + n) = n + x := by
      simp only [t]; field_simp [(by linarith : α + n ≠ 0)]; ring
    have hpt2 : (1 - t) * x + t * (x + α + n) = α + x := by
      simp only [t]; field_simp [(by linarith : α + n ≠ 0)]; ring
    rw [hpt1] at hconc1
    rw [hpt2] at hconc2
    rw [show n + (α + x) = x + α + n by ring]
    linarith
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hexp : Real.exp (g β₁) < Real.exp (g β₂) := Real.exp_lt_exp.mpr (hg_mono hβ₁ hβ₂ hlt)
  have hexp_eq (β : ℝ) (hβ : 0 < β) :
      Real.exp (g β) = Real.Gamma (α + β) * Real.Gamma (n + β) /
        (Real.Gamma β * Real.Gamma (n + α + β)) := by
    have hF1 : 0 < F β :=
      Real.shiftedGammaRatio_pos (a := n) (b := 0) (x := β) (by linarith) (by simpa using hβ)
    have hF2 : 0 < F (α + β) :=
      Real.shiftedGammaRatio_pos (a := n) (b := 0) (x := α + β)
        (by linarith) (by simpa using add_pos hα hβ)
    rw [show g β = Real.log (F β) - Real.log (F (α + β)) by rfl,
      ← Real.log_div hF1.ne' hF2.ne', Real.exp_log (div_pos hF1 hF2)]
    simp only [F, Real.shiftedGammaRatio_def, zero_add]
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    have hGnαβ : Real.Gamma (n + (α + β)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show n + α + β = n + (α + β) by ring]
    field_simp [hGβ, hGαβ, hGnαβ]
  rw [hexp_eq β₁ hβ₁, hexp_eq β₂ hβ₂] at hexp
  simp only [betaModelInfectionProb_def]
  exact sub_lt_sub_left hexp 1

/-- Strict monotonicity of `betaModelInfectionProb α β n` with respect to real dose `n ≥ 0`. -/
theorem betaModelInfectionProb_strictMonoOn_dose {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun n ↦ betaModelInfectionProb α β n) (Set.Ici 0) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  simp only [betaModelInfectionProb_def]
  refine sub_lt_sub_left ?_ 1
  have hanti := Real.strictAntiOn_shiftedGammaRatio (a := β) (b := α + β) (by linarith)
    (show 0 < β + n₁ by linarith [Set.mem_Ici.mp hn₁])
    (show 0 < β + n₂ by linarith [Set.mem_Ici.mp hn₂]) hlt
  rw [Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def] at hanti
  have hrat : 0 < Real.Gamma (α + β) / Real.Gamma β :=
    div_pos (Real.Gamma_pos_of_pos (add_pos hα hβ)) (Real.Gamma_pos_of_pos hβ)
  have hmul := mul_lt_mul_of_pos_left hanti hrat
  have heq (n : ℝ) : Real.Gamma (α + β) * Real.Gamma (n + β) /
      (Real.Gamma β * Real.Gamma (n + α + β)) =
      (Real.Gamma (α + β) / Real.Gamma β) * (Real.Gamma (β + n) / Real.Gamma (α + β + n)) := by
    rw [add_comm β n, add_comm (α + β) n, add_assoc n α β]
    ring
  rw [heq n₁, heq n₂]
  exact hmul

/-! ### Stirling Gamma-ratio asymptotics via `StirlingGamma` -/

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  let h : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)
  have h0 : h 0 = 0 := by simp [h]
  have hd : ∀ s ∈ Set.Icc (-|u|) |u|,
      HasDerivAt h (s ^ 2 / (1 + s)) s ∧ ‖s ^ 2 / (1 + s)‖ ≤ 2 * |u| ^ 2 := by
    intro s hs
    have hs_abs : |s| ≤ |u| := abs_le.mpr hs
    have h1s : (1 / 2 : ℝ) ≤ 1 + s := by linarith [(abs_le.mp (hs_abs.trans hu)).1]
    have h1s_pos : 0 < 1 + s := by linarith
    have hderiv : HasDerivAt h (s ^ 2 / (1 + s)) s := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + s)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).log h1s_pos.ne'
      have h2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - s) s := by
        refine ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv ?_
        ring
      refine (h1.sub h2).congr_deriv ?_
      field_simp [h1s_pos.ne']
      ring
    refine ⟨hderiv, ?_⟩
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg s) h1s_pos.le)]
    calc
      s ^ 2 / (1 + s) ≤ s ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) h1s
      _ = 2 * s ^ 2 := by ring
      _ ≤ 2 * |u| ^ 2 := by
        have hsq : s ^ 2 ≤ |u| ^ 2 := by
          rw [← sq_abs s]
          exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
        linarith
  have hmvt := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hd s hs).1.differentiableAt)
    (fun s hs ↦ by rw [(hd s hs).1.deriv]; exact (hd s hs).2)
    ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
    (Set.mem_Icc.mpr ⟨neg_abs_le u, le_abs_self u⟩)
  rw [h0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmvt
  calc
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 2 * |u| := hmvt
    _ = 2 * |u| ^ 3 := by ring

/-- Quantitative Robbins-Stirling expansion of `log (Γ(t + a) / (Γ(t) * t ^ a))` to `O(1 / t ^ 2)`
via `PaperLib.Analysis.SpecialFunctions.StirlingGamma`. -/
theorem exists_abs_log_Gamma_add_div_Gamma_mul_rpow_sub_le (a : ℝ) :
    ∃ T > 0, ∃ C > 0, ∀ t : ℝ, T ≤ t →
      0 < t + a ∧
      |Real.log (Real.Gamma (t + a) / (Real.Gamma t * t ^ a)) - a * (a - 1) / (2 * t)| ≤
        C / t ^ 2 := by
  let T : ℝ := max 2 (4 * |a| + 2)
  let C : ℝ := |a| ^ 2 * |a - 1 / 2| / 2 + (2 + 4 * |a| + 1) * |a| ^ 3 + (12 * |a| + 1) / 6 + 1
  refine ⟨T, by positivity, C, by positivity, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := by linarith [le_max_left (2 : ℝ) (4 * |a| + 2)]
  have ht2 : 2 ≤ t := by linarith [le_max_left (2 : ℝ) (4 * |a| + 2)]
  have h4 : 4 * |a| ≤ t := by linarith [le_max_right (2 : ℝ) (4 * |a| + 2)]
  have hta_half : t / 2 ≤ t + a := by linarith [neg_abs_le a]
  have hta1 : 1 ≤ t + a := by linarith
  have hta0 : 0 < t + a := by linarith
  have ht0 : 0 < t := by linarith
  refine ⟨hta0, ?_⟩
  let M : ℝ := (t + a - 1 / 2) * Real.log (1 + a / t) - a
  have hlog_eq : Real.log (Real.Gamma (t + a) / (Real.Gamma t * t ^ a)) =
      M + (Real.binetMu (t + a) - Real.binetMu t) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hta0).ne'
        (mul_pos (Real.Gamma_pos_of_pos ht0) (Real.rpow_pos_of_pos ht0 a)).ne',
      Real.log_mul (Real.Gamma_pos_of_pos ht0).ne' (Real.rpow_pos_of_pos ht0 a).ne',
      Real.log_rpow ht0, Real.log_Gamma_eq_binetMu hta0, Real.log_Gamma_eq_binetMu ht0]
    have hlog_add : Real.log (t + a) = Real.log t + Real.log (1 + a / t) := by
      rw [show 1 + a / t = (t + a) / t by field_simp [ht0.ne'], Real.log_div hta0.ne' ht0.ne']
      ring
    rw [hlog_add]
    dsimp only [M]
    ring
  have hu_le : |a / t| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos ht0]
    exact (div_le_iff₀ ht0).mpr (by linarith [abs_nonneg a])
  have hlog_err := abs_log_one_add_sub_le hu_le
  let rem := Real.log (1 + a / t) - (a / t - (a / t) ^ 2 / 2)
  have hM_eq : M - a * (a - 1) / (2 * t) =
      -(a ^ 2 * (a - 1 / 2) / (2 * t ^ 2)) + (t + a - 1 / 2) * rem := by
    simp only [M, rem]
    field_simp [ht0.ne']
    ring
  have hM_bound : |M - a * (a - 1) / (2 * t)| ≤
      (|a| ^ 2 * |a - 1 / 2| / 2 + (2 + 4 * |a| + 1) * |a| ^ 3) / t ^ 2 := by
    rw [hM_eq]
    have h1 : |-(a ^ 2 * (a - 1 / 2) / (2 * t ^ 2))| = |a| ^ 2 * |a - 1 / 2| / 2 / t ^ 2 := by
      rw [abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * t ^ 2)]
      ring
    have hta_abs : |t + a - 1 / 2| ≤ (1 + 2 * |a| + 1 / 2) * t := by
      rw [abs_le]
      have h_a := abs_le.mp (le_rfl : |a| ≤ |a|)
      constructor <;> nlinarith [abs_nonneg a]
    have hrem : |rem| ≤ 2 * |a| ^ 3 / t ^ 3 := by
      calc
        |rem| ≤ 2 * |a / t| ^ 3 := hlog_err
        _ = 2 * |a| ^ 3 / t ^ 3 := by rw [abs_div, abs_of_pos ht0, div_pow]; ring
    have h2 : |(t + a - 1 / 2) * rem| ≤ (2 + 4 * |a| + 1) * |a| ^ 3 / t ^ 2 := by
      rw [abs_mul]
      calc
        |t + a - 1 / 2| * |rem|
          ≤ ((1 + 2 * |a| + 1 / 2) * t) * (2 * |a| ^ 3 / t ^ 3) :=
            mul_le_mul hta_abs hrem (abs_nonneg _) (by positivity)
        _ = (2 + 4 * |a| + 1) * |a| ^ 3 / t ^ 2 := by
            field_simp [ht0.ne']
            ring
    calc
      |-(a ^ 2 * (a - 1 / 2) / (2 * t ^ 2)) + (t + a - 1 / 2) * rem|
        ≤ |-(a ^ 2 * (a - 1 / 2) / (2 * t ^ 2))| + |(t + a - 1 / 2) * rem| := abs_add_le _ _
      _ ≤ |a| ^ 2 * |a - 1 / 2| / 2 / t ^ 2 + (2 + 4 * |a| + 1) * |a| ^ 3 / t ^ 2 :=
        add_le_add h1.le h2
      _ = (|a| ^ 2 * |a - 1 / 2| / 2 + (2 + 4 * |a| + 1) * |a| ^ 3) / t ^ 2 := by ring
  have hmu_bound : |Real.binetMu (t + a) - Real.binetMu t| ≤ (12 * |a| + 1) / 6 / t ^ 2 := by
    have hb_low1 : 1 / (12 * (t + a) + 1) < Real.binetMu (t + a) :=
      Real.one_div_twelve_mul_add_one_lt_binetMu hta1
    have hb_upp1 : Real.binetMu (t + a) < 1 / (12 * (t + a)) :=
      Real.binetMu_lt_inv_twelve_mul hta0
    have hb_low2 : 1 / (12 * t + 1) < Real.binetMu t :=
      Real.one_div_twelve_mul_add_one_lt_binetMu ht1
    have hb_upp2 : Real.binetMu t < 1 / (12 * t) :=
      Real.binetMu_lt_inv_twelve_mul ht0
    have htail1 : |1 / (12 * (t + a) + 1) - 1 / (12 * t)| ≤ (12 * |a| + 1) / 6 / t ^ 2 := by
      have hden1 : 0 < 12 * (t + a) + 1 := by linarith
      have hden2 : 0 < 12 * t := by linarith
      rw [show 1 / (12 * (t + a) + 1) - 1 / (12 * t) =
          (-12 * a - 1) / ((12 * (t + a) + 1) * (12 * t)) by
            field_simp [hden1.ne', hden2.ne']; ring,
        abs_div, abs_of_pos (mul_pos hden1 hden2)]
      have hnum : |-12 * a - 1| ≤ 12 * |a| + 1 := by
        rw [show -12 * a - 1 = (-12 * a) + (-1) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, show |(12 : ℝ)| = 12 by norm_num, abs_neg, abs_one]
      have hden_lb : 6 * t ^ 2 ≤ (12 * (t + a) + 1) * (12 * t) := by
        calc
          6 * t ^ 2 = (6 * t) * t := by ring
          _ ≤ (12 * (t + a) + 1) * (12 * t) :=
            mul_le_mul (by linarith) (by linarith) ht0.le (by linarith)
      calc
        |-12 * a - 1| / ((12 * (t + a) + 1) * (12 * t))
          ≤ (12 * |a| + 1) / (6 * t ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_lb
        _ = (12 * |a| + 1) / 6 / t ^ 2 := by ring
    have htail2 : |1 / (12 * (t + a)) - 1 / (12 * t + 1)| ≤ (12 * |a| + 1) / 6 / t ^ 2 := by
      have hden1 : 0 < 12 * (t + a) := by linarith
      have hden2 : 0 < 12 * t + 1 := by linarith
      rw [show 1 / (12 * (t + a)) - 1 / (12 * t + 1) =
          (1 - 12 * a) / (12 * (t + a) * (12 * t + 1)) by
            field_simp [hden1.ne', hden2.ne']; ring,
        abs_div, abs_of_pos (mul_pos hden1 hden2)]
      have hnum : |1 - 12 * a| ≤ 12 * |a| + 1 := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_neg, abs_mul, show |(12 : ℝ)| = 12 by norm_num]
        linarith
      have hden_lb : 6 * t ^ 2 ≤ 12 * (t + a) * (12 * t + 1) := by
        calc
          6 * t ^ 2 = (6 * t) * t := by ring
          _ ≤ (12 * (t + a)) * (12 * t + 1) :=
            mul_le_mul (by linarith) (by linarith) ht0.le (by linarith)
      calc
        |1 - 12 * a| / (12 * (t + a) * (12 * t + 1))
          ≤ (12 * |a| + 1) / (6 * t ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_lb
        _ = (12 * |a| + 1) / 6 / t ^ 2 := by ring
    rw [abs_le]
    have ht1_le := abs_le.mp htail1
    have ht2_le := abs_le.mp htail2
    constructor <;> linarith
  have hC_ge : (|a| ^ 2 * |a - 1 / 2| / 2 + (2 + 4 * |a| + 1) * |a| ^ 3) / t ^ 2 +
      (12 * |a| + 1) / 6 / t ^ 2 ≤ C / t ^ 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    dsimp only [C]
    linarith
  rw [hlog_eq, show M + (Real.binetMu (t + a) - Real.binetMu t) - a * (a - 1) / (2 * t) =
      (M - a * (a - 1) / (2 * t)) + (Real.binetMu (t + a) - Real.binetMu t) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hM_bound hmu_bound)).trans hC_ge

/-- Quantitative `O(1 / t)` bound for `|Γ(t + a) / (Γ(t) * t ^ a) - 1|` via `StirlingGamma`. -/
theorem exists_abs_Gamma_add_div_Gamma_mul_rpow_sub_one_le (a : ℝ) :
    ∃ T > 0, ∃ C > 0, ∀ t : ℝ, T ≤ t →
      0 < t + a ∧
      |Real.Gamma (t + a) / (Real.Gamma t * t ^ a) - 1| ≤ C / t := by
  obtain ⟨T₀, _, C₀, hC₀, hbound⟩ := exists_abs_log_Gamma_add_div_Gamma_mul_rpow_sub_le a
  let C₁ : ℝ := |a * (a - 1) / 2| + C₀
  let T : ℝ := max T₀ (max 1 (2 * C₁ + 1))
  refine ⟨T, by positivity, 2 * C₁ + 1, by positivity, fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htC₁ : 2 * C₁ ≤ t := by
    linarith [le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht]
  have ht0 : 0 < t := by linarith
  obtain ⟨hta0, hlog⟩ := hbound t htT₀
  refine ⟨hta0, ?_⟩
  set q := Real.Gamma (t + a) / (Real.Gamma t * t ^ a)
  have hlog_le : |Real.log q| ≤ C₁ / t := by
    have h1 : |a * (a - 1) / (2 * t)| = |a * (a - 1) / 2| / t := by
      rw [show a * (a - 1) / (2 * t) = (a * (a - 1) / 2) / t by ring, abs_div, abs_of_pos ht0]
    have h2 : C₀ / t ^ 2 ≤ C₀ / t :=
      div_le_div_of_nonneg_left hC₀.le ht0 (by nlinarith)
    calc
      |Real.log q|
        = |(Real.log q - a * (a - 1) / (2 * t)) + a * (a - 1) / (2 * t)| := by ring_nf
      _ ≤ |Real.log q - a * (a - 1) / (2 * t)| + |a * (a - 1) / (2 * t)| := abs_add_le _ _
      _ ≤ C₀ / t ^ 2 + |a * (a - 1) / 2| / t := by linarith [hlog, h1]
      _ ≤ C₀ / t + |a * (a - 1) / 2| / t := by linarith
      _ = C₁ / t := by simp only [C₁]; ring
  have hlog_half : |Real.log q| ≤ 1 / 2 :=
    hlog_le.trans ((div_le_iff₀ ht0).mpr (by linarith))
  have hq_pos : 0 < q :=
    div_pos (Real.Gamma_pos_of_pos hta0)
      (mul_pos (Real.Gamma_pos_of_pos ht0) (Real.rpow_pos_of_pos ht0 a))
  have hexp : |Real.exp (Real.log q) - 1| ≤ 2 * |Real.log q| := by
    have hb := Real.exp_bound (hlog_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (by norm_num : 0 < 1)
    rw [mul_comm 2 |Real.log q|]
    simpa [Finset.sum_range_one] using hb
  rw [Real.exp_log hq_pos] at hexp
  calc
    |q - 1| ≤ 2 * |Real.log q| := hexp
    _ ≤ 2 * (C₁ / t) := by linarith
    _ ≤ (2 * C₁ + 1) / t := by
      have : 0 ≤ 1 / t := div_nonneg zero_le_one ht0.le
      linarith [show (2 * C₁ + 1) / t = 2 * (C₁ / t) + 1 / t by ring]

/-- Stirling asymptotic limit `Γ(t + a) / (Γ(t) * t ^ a) → 1` as `t → +∞` for every `a : ℝ`. -/
theorem tendsto_Gamma_add_div_Gamma_mul_rpow (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (t + a) / (Real.Gamma t * t ^ a)) atTop (𝓝 1) := by
  obtain ⟨T, hT, C, _, hbound⟩ := exists_abs_Gamma_add_div_Gamma_mul_rpow_sub_one_le a
  have hzero : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨max T N, fun t ht ↦ ?_⟩
  have h1 := (hbound t (le_trans (le_max_left _ _) ht)).2
  have h2 := hN t (le_trans (le_max_right _ _) ht)
  have hC0 : 0 ≤ C / t := (abs_nonneg _).trans h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hC0] at h2
  rw [Real.dist_eq]
  exact h1.trans_lt h2

/-! ### Shared boundary-parameter convergence helpers -/

/-- Convergence of moment-inverted shape parameters `(α, β)` and ratios along an endpoint filter
approaching `μ₀ ∈ (0, 1)` where `betaMaxVar μ₀ = vx`. -/
theorem tendsto_betaMoments_at_endpoint {vx μ₀ : ℝ} {l : Filter ℝ}
    (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4)
    (hm_mem : μ₀ ∈ Set.Ioo (0 : ℝ) 1) (hmax : betaMaxVar μ₀ = vx)
    (hl : Tendsto id l (𝓝 μ₀))
    (hμ_mem : ∀ᶠ μx in l, μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx)) :
    Tendsto (fun μx ↦ betaAlphaOfMoments μx vx) l (𝓝[>] 0) ∧
    Tendsto (fun μx ↦ betaBetaOfMoments μx vx) l (𝓝[>] 0) ∧
    (∀ᶠ μx in l, betaBetaOfMoments μx vx /
      (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 - μx) ∧
    (∀ᶠ μx in l, betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx = μx / (1 - μx)) := by
  have hvx_lt : ∀ᶠ μx in l, vx < betaMaxVar μx :=
    hμ_mem.mono fun _ h ↦ (vx_lt_betaMaxVar_iff_mem_Ioo hvx1.le).mpr h
  have hμ_Ioo : ∀ᶠ μx in l, μx ∈ Set.Ioo (0 : ℝ) 1 :=
    (hl.eventually (Ioi_mem_nhds hm_mem.1)).and (hl.eventually (Iio_mem_nhds hm_mem.2))
  have ha_tend : Tendsto (fun μx ↦ betaAlphaOfMoments μx vx) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun μx ↦ betaAlphaOfMoments μx vx) μ₀ := by
        simp_rw [funext (fun μx ↦ betaAlphaOfMoments_def μx vx)]
        fun_prop
      have h0 : betaAlphaOfMoments μ₀ vx = 0 := by
        rw [betaAlphaOfMoments_def, ← betaMaxVar_def, hmax, div_self hvx0.ne', sub_self, mul_zero]
      simpa [h0] using hcont.tendsto.comp hl
    · filter_upwards [hμ_Ioo, hvx_lt] with μx hμ hv
      exact betaAlphaOfMoments_pos hμ.1 hvx0 hv
  have hb_tend : Tendsto (fun μx ↦ betaBetaOfMoments μx vx) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun μx ↦ betaBetaOfMoments μx vx) μ₀ := by
        simp_rw [funext (fun μx ↦ betaBetaOfMoments_def μx vx)]
        fun_prop
      have h0 : betaBetaOfMoments μ₀ vx = 0 := by
        rw [betaBetaOfMoments_def, ← betaMaxVar_def, hmax, div_self hvx0.ne', sub_self, mul_zero]
      simpa [h0] using hcont.tendsto.comp hl
    · filter_upwards [hμ_Ioo, hvx_lt] with μx hμ hv
      exact betaBetaOfMoments_pos hμ.2 hvx0 hv
  have hratio1 : ∀ᶠ μx in l,
      betaBetaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 - μx := by
    filter_upwards [hvx_lt] with μx hv
    have hadd := betaAlphaOfMoments_div_add hvx0 hv
    have hsum_pos : 0 < betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx := by
      rw [betaAlphaOfMoments_add_betaBetaOfMoments, ← betaMaxVar_def]
      exact sub_pos.mpr ((one_lt_div hvx0).mpr hv)
    have h1 : betaAlphaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) +
        betaBetaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 := by
      field_simp [hsum_pos.ne']
    linarith
  have hratio2 : ∀ᶠ μx in l,
      betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx = μx / (1 - μx) :=
    hvx_lt.mono fun _ hv ↦ betaAlphaOfMoments_div_betaBetaOfMoments hvx0 hv
  exact ⟨ha_tend, hb_tend, hratio1, hratio2⟩

/-- Eventual admissibility on `𝓝[>] (betaMeanLower vx)`. -/
theorem meanLower_mem_Ioo_eventually {vx : ℝ} (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) :
    ∀ᶠ μx in 𝓝[>] (betaMeanLower vx), μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx) := by
  have hup : betaMeanLower vx < betaMeanUpper vx := by
    linarith [(betaMeanLower_mem_Ioo_half hvx0 hvx1).2, (betaMeanUpper_mem_Ioo_half hvx0 hvx1).1]
  exact Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hup))

/-- Eventual admissibility on `𝓝[<] (betaMeanUpper vx)`. -/
theorem meanUpper_mem_Ioo_eventually {vx : ℝ} (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) :
    ∀ᶠ μx in 𝓝[<] (betaMeanUpper vx), μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx) := by
  have hlo : betaMeanLower vx < betaMeanUpper vx := by
    linarith [(betaMeanLower_mem_Ioo_half hvx0 hvx1).2, (betaMeanUpper_mem_Ioo_half hvx0 hvx1).1]
  exact Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hlo)) self_mem_nhdsWithin

/-- Convergence of `(α, β)` and ratios along `v_x ↗ v_max(μ_x)`. -/
theorem tendsto_betaMoments_at_vmax {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    let l := 𝓝[<] (betaMaxVar μx)
    Tendsto (fun vx ↦ betaAlphaOfMoments μx vx) l (𝓝[>] 0) ∧
    Tendsto (fun vx ↦ betaBetaOfMoments μx vx) l (𝓝[>] 0) ∧
    (∀ᶠ vx in l, betaBetaOfMoments μx vx /
      (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 - μx) ∧
    (∀ᶠ vx in l, betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx = μx / (1 - μx)) := by
  let l := 𝓝[<] (betaMaxVar μx)
  have hmax_pos : 0 < betaMaxVar μx := betaMaxVar_pos_iff.mpr ⟨hμ0, hμ1⟩
  have hvx_mem : ∀ᶠ vx in l, vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hmax_pos)) self_mem_nhdsWithin
  have ha_tend : Tendsto (fun vx ↦ betaAlphaOfMoments μx vx) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun vx ↦ betaAlphaOfMoments μx vx) (betaMaxVar μx) := by
        simp_rw [funext (fun vx ↦ betaAlphaOfMoments_def μx vx)]
        exact continuousAt_const.mul ((continuousAt_const.div continuousAt_id hmax_pos.ne').sub
          continuousAt_const)
      have h0 : betaAlphaOfMoments μx (betaMaxVar μx) = 0 := by
        rw [betaAlphaOfMoments_def, ← betaMaxVar_def, div_self hmax_pos.ne', sub_self, mul_zero]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · exact hvx_mem.mono fun _ hv ↦ betaAlphaOfMoments_pos hμ0 hv.1 hv.2
  have hb_tend : Tendsto (fun vx ↦ betaBetaOfMoments μx vx) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun vx ↦ betaBetaOfMoments μx vx) (betaMaxVar μx) := by
        simp_rw [funext (fun vx ↦ betaBetaOfMoments_def μx vx)]
        exact continuousAt_const.mul ((continuousAt_const.div continuousAt_id hmax_pos.ne').sub
          continuousAt_const)
      have h0 : betaBetaOfMoments μx (betaMaxVar μx) = 0 := by
        rw [betaBetaOfMoments_def, ← betaMaxVar_def, div_self hmax_pos.ne', sub_self, mul_zero]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · exact hvx_mem.mono fun _ hv ↦ betaBetaOfMoments_pos hμ1 hv.1 hv.2
  have hratio1 : ∀ᶠ vx in l,
      betaBetaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 - μx := by
    filter_upwards [hvx_mem] with vx hv
    have hadd := betaAlphaOfMoments_div_add hv.1 hv.2
    have hsum_pos : 0 < betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx := by
      rw [betaAlphaOfMoments_add_betaBetaOfMoments, ← betaMaxVar_def]
      exact sub_pos.mpr ((one_lt_div hv.1).mpr hv.2)
    have h1 : betaAlphaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) +
        betaBetaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 := by
      field_simp [hsum_pos.ne']
    linarith
  have hratio2 : ∀ᶠ vx in l,
      betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx = μx / (1 - μx) :=
    hvx_mem.mono fun _ hv ↦ betaAlphaOfMoments_div_betaBetaOfMoments hv.1 hv.2
  exact ⟨ha_tend, hb_tend, hratio1, hratio2⟩

/-- Divergence of `β` and `α + β` to `+∞` as `v_x ↘ 0` for `μ_x ∈ (0, 1)`. -/
theorem tendsto_betaBetaOfMoments_nhdsGT_zero {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    Tendsto (fun vx ↦ betaBetaOfMoments μx vx) (𝓝[>] 0) atTop ∧
    Tendsto (fun vx ↦ betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) (𝓝[>] 0) atTop := by
  have hmax_pos : 0 < μx * (1 - μx) := mul_pos hμ0 (sub_pos.mpr hμ1)
  have hc_atTop : Tendsto (fun vx : ℝ ↦ μx * (1 - μx) / vx - 1) (𝓝[>] 0) atTop :=
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop hmax_pos).congr'
      (Eventually.of_forall fun vx ↦ by ring)).atTop_add tendsto_const_nhds
  have hb_atTop : Tendsto (fun vx ↦ betaBetaOfMoments μx vx) (𝓝[>] 0) atTop :=
    (hc_atTop.const_mul_atTop (sub_pos.mpr hμ1)).congr fun vx ↦ (betaBetaOfMoments_def μx vx).symm
  have hab_atTop :
      Tendsto (fun vx ↦ betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) (𝓝[>] 0) atTop :=
    hc_atTop.congr fun vx ↦ (betaAlphaOfMoments_add_betaBetaOfMoments μx vx).symm
  exact ⟨hb_atTop, hab_atTop⟩

/-! ### Boundary limits of `P^{(C₁)}` (`eq:lim_PC1_mu+-`, `eq:limPC1_vx0`, `eq:limPC1_vxvmax`) -/

private lemma betaModel_complement_eq_of_pos {α β n : ℝ} (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) :
    Real.Gamma (α + β) * Real.Gamma (n + β) / (Real.Gamma β * Real.Gamma (n + α + β)) =
      (β / (α + β)) *
        (Real.Gamma (α + β + 1) * Real.Gamma (n + β) /
          (Real.Gamma (β + 1) * Real.Gamma (n + α + β))) := by
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  rw [Real.Gamma_add_one hβ.ne', Real.Gamma_add_one hαβ]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hGnαβ : Real.Gamma (n + α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hβ.ne', hαβ, hGβ, hGαβ, hGnαβ]

private lemma tendsto_betaModel_complement_at_zero_params {ι : Type*} {l : Filter ι}
    {μ a b : ι → ℝ} {μ₀ n : ℝ} (hn : 0 < n)
    (hμ : Tendsto μ l (𝓝 μ₀))
    (ha : Tendsto a l (𝓝[>] 0))
    (hb : Tendsto b l (𝓝[>] 0))
    (h_ratio : ∀ᶠ i in l, b i / (a i + b i) = 1 - μ i) :
    Tendsto (fun i ↦ betaModelInfectionProb (a i) (b i) n) l (𝓝 μ₀) := by
  have h1 : Tendsto (fun i ↦ 1 - μ i) l (𝓝 (1 - μ₀)) := tendsto_const_nhds.sub hμ
  have hG1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma
      fun m ↦ by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  have hGn : ContinuousAt Real.Gamma n :=
    (Real.differentiableAt_Gamma
      fun m ↦ by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  have ha0 : Tendsto a l (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have hb0 : Tendsto b l (𝓝 0) := hb.mono_right nhdsWithin_le_nhds
  have hab0 : Tendsto (fun i ↦ a i + b i) l (𝓝 0) := by simpa using ha0.add hb0
  have hG_ab1 : Tendsto (fun i ↦ Real.Gamma (a i + b i + 1)) l (𝓝 (Real.Gamma 1)) :=
    hG1.tendsto.comp (by simpa using hab0.add_const 1)
  have hG_b1 : Tendsto (fun i ↦ Real.Gamma (b i + 1)) l (𝓝 (Real.Gamma 1)) :=
    hG1.tendsto.comp (by simpa using hb0.add_const 1)
  have hG_nb : Tendsto (fun i ↦ Real.Gamma (n + b i)) l (𝓝 (Real.Gamma n)) :=
    hGn.tendsto.comp (by simpa using tendsto_const_nhds.add hb0)
  have hG_nab : Tendsto (fun i ↦ Real.Gamma (n + a i + b i)) l (𝓝 (Real.Gamma n)) :=
    hGn.tendsto.comp (by simpa [add_assoc] using (tendsto_const_nhds (x := n)).add hab0)
  have hden_ne : Real.Gamma 1 * Real.Gamma n ≠ 0 := by
    simp [Real.Gamma_one, (Real.Gamma_pos_of_pos hn).ne']
  have hraw : Tendsto (fun i ↦ Real.Gamma (a i + b i + 1) * Real.Gamma (n + b i) /
      (Real.Gamma (b i + 1) * Real.Gamma (n + a i + b i))) l
      (𝓝 (Real.Gamma 1 * Real.Gamma n / (Real.Gamma 1 * Real.Gamma n))) :=
    (hG_ab1.mul hG_nb).div (hG_b1.mul hG_nab) hden_ne
  have hq : Tendsto (fun i ↦ Real.Gamma (a i + b i + 1) * Real.Gamma (n + b i) /
      (Real.Gamma (b i + 1) * Real.Gamma (n + a i + b i))) l (𝓝 1) := by
    simpa [Real.Gamma_one, div_self (Real.Gamma_pos_of_pos hn).ne'] using hraw
  have hlim_ratio := h1.mul hq
  have hfinal : Tendsto (fun i ↦ 1 - (1 - μ i) *
      (Real.Gamma (a i + b i + 1) * Real.Gamma (n + b i) /
        (Real.Gamma (b i + 1) * Real.Gamma (n + a i + b i)))) l (𝓝 μ₀) := by
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_ratio
  refine hfinal.congr' ?_
  filter_upwards [ha (self_mem_nhdsWithin), hb (self_mem_nhdsWithin), h_ratio] with i hai hbi hr
  rw [betaModelInfectionProb_def, betaModel_complement_eq_of_pos hai hbi hn, hr]

/-- Boundary limit at the lower mean endpoint: for `0 < v_x < 1 / 4` and `0 < n`,
`betaModelInfectionProbMV μx vx n → betaMeanLower vx` as `μ_x ↘ μ_x^-(v_x)`. -/
theorem tendsto_betaModelInfectionProbMV_meanLower {vx n : ℝ}
    (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) (hn : 0 < n) :
    Tendsto (fun μx ↦ betaModelInfectionProbMV μx vx n)
      (𝓝[>] (betaMeanLower vx)) (𝓝 (betaMeanLower vx)) := by
  have hl : Tendsto id (𝓝[>] (betaMeanLower vx)) (𝓝 (betaMeanLower vx)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨ha, hb, hr, _⟩ := tendsto_betaMoments_at_endpoint hvx0 hvx1
    (betaMeanLower_mem_Ioo hvx0 hvx1) (betaMaxVar_betaMeanLower hvx1.le) hl
    (meanLower_mem_Ioo_eventually hvx0 hvx1)
  exact (tendsto_betaModel_complement_at_zero_params hn hl ha hb hr).congr
    fun _ ↦ (betaModelInfectionProbMV_def _ _ _).symm

/-- Boundary limit at the upper mean endpoint: for `0 < v_x < 1 / 4` and `0 < n`,
`betaModelInfectionProbMV μx vx n → betaMeanUpper vx` as `μ_x ↗ μ_x^+(v_x)`. -/
theorem tendsto_betaModelInfectionProbMV_meanUpper {vx n : ℝ}
    (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) (hn : 0 < n) :
    Tendsto (fun μx ↦ betaModelInfectionProbMV μx vx n)
      (𝓝[<] (betaMeanUpper vx)) (𝓝 (betaMeanUpper vx)) := by
  have hl : Tendsto id (𝓝[<] (betaMeanUpper vx)) (𝓝 (betaMeanUpper vx)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨ha, hb, hr, _⟩ := tendsto_betaMoments_at_endpoint hvx0 hvx1
    (betaMeanUpper_mem_Ioo hvx0 hvx1) (betaMaxVar_betaMeanUpper hvx1.le) hl
    (meanUpper_mem_Ioo_eventually hvx0 hvx1)
  exact (tendsto_betaModel_complement_at_zero_params hn hl ha hb hr).congr
    fun _ ↦ (betaModelInfectionProbMV_def _ _ _).symm

/-- High-variance boundary limit: for `μ_x ∈ (0, 1)` and `0 < n`,
`betaModelInfectionProbMV μx vx n → μx` as `v_x ↗ v_max(μ_x)`. -/
theorem tendsto_betaModelInfectionProbMV_vmax {μx n : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (hn : 0 < n) :
    Tendsto (fun vx ↦ betaModelInfectionProbMV μx vx n)
      (𝓝[<] (betaMaxVar μx)) (𝓝 μx) := by
  obtain ⟨ha, hb, hr, _⟩ := tendsto_betaMoments_at_vmax hμ0 hμ1
  exact (tendsto_betaModel_complement_at_zero_params hn tendsto_const_nhds ha hb hr).congr
    fun _ ↦ (betaModelInfectionProbMV_def _ _ _).symm

/-- Small-variance limit recovering the homogeneous infection formula: for `μ_x ∈ (0, 1)` and
`n : ℝ`, `betaModelInfectionProbMV μx vx n → 1 - (1 - μx) ^ n` as `v_x ↘ 0`. -/
theorem tendsto_betaModelInfectionProbMV_zero {μx : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (n : ℝ) :
    Tendsto (fun vx ↦ betaModelInfectionProbMV μx vx n)
      (𝓝[>] 0) (𝓝 (1 - (1 - μx) ^ n)) := by
  let l := 𝓝[>] (0 : ℝ)
  have hmax_pos : 0 < betaMaxVar μx := betaMaxVar_pos_iff.mpr ⟨hμ0, hμ1⟩
  have hvx_mem : ∀ᶠ vx in l, vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hmax_pos))
  obtain ⟨hb_atTop, hab_atTop⟩ := tendsto_betaBetaOfMoments_nhdsGT_zero hμ0 hμ1
  have hr1 := (tendsto_Gamma_add_div_Gamma_mul_rpow n).comp hb_atTop
  have hr2 := (tendsto_Gamma_add_div_Gamma_mul_rpow n).comp hab_atTop
  have hlim_sub : Tendsto (fun vx ↦
      1 - (1 - μx) ^ n *
        ((Real.Gamma (betaBetaOfMoments μx vx + n) /
          (Real.Gamma (betaBetaOfMoments μx vx) * (betaBetaOfMoments μx vx) ^ n)) /
         (Real.Gamma (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx + n) /
          (Real.Gamma (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) *
            (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) ^ n))))
      l (𝓝 (1 - (1 - μx) ^ n)) := by
    have hq := hr1.div hr2 one_ne_zero
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hq)
  refine hlim_sub.congr' ?_
  filter_upwards [hvx_mem, hb_atTop.eventually_gt_atTop (max 0 (-n)),
      hab_atTop.eventually_gt_atTop (max 0 (-n))] with vx hv hβn hαβn
  have hα := betaAlphaOfMoments_pos hμ0 hv.1 hv.2
  have hβ := betaBetaOfMoments_pos hμ1 hv.1 hv.2
  have hαβ : 0 < betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx := add_pos hα hβ
  have hpow : (1 - μx) ^ n =
      (betaBetaOfMoments μx vx) ^ n / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) ^ n := by
    rw [← Real.div_rpow hβ.le hαβ.le]
    congr 1
    have hadd := betaAlphaOfMoments_div_add hv.1 hv.2
    have hsum1 : betaAlphaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) +
        betaBetaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = 1 := by
      field_simp [hαβ.ne']
    linarith
  rw [betaModelInfectionProbMV_def, betaModelInfectionProb_def, hpow]
  have hGβ : Real.Gamma (betaBetaOfMoments μx vx) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) ≠ 0 :=
    (Real.Gamma_pos_of_pos hαβ).ne'
  have hbn_pos : 0 < betaBetaOfMoments μx vx + n := by
    linarith [lt_of_le_of_lt (le_max_right 0 (-n)) hβn]
  have habn_pos : 0 < betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx + n := by
    linarith [lt_of_le_of_lt (le_max_right 0 (-n)) hαβn]
  have hGnβ : Real.Gamma (betaBetaOfMoments μx vx + n) ≠ 0 := (Real.Gamma_pos_of_pos hbn_pos).ne'
  have hGnαβ : Real.Gamma (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx + n) ≠ 0 :=
    (Real.Gamma_pos_of_pos habn_pos).ne'
  have hp1 : (betaBetaOfMoments μx vx) ^ n ≠ 0 := (Real.rpow_pos_of_pos hβ n).ne'
  have hp2 : (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) ^ n ≠ 0 :=
    (Real.rpow_pos_of_pos hαβ n).ne'
  rw [show n + betaBetaOfMoments μx vx = betaBetaOfMoments μx vx + n by ring,
    show n + betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx =
      betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx + n by ring]
  field_simp [hGβ, hGαβ, hGnβ, hGnαβ, hp1, hp2]

/-- Discrete-dose `v_x ↘ 0` limit recovering `homogeneousInfectionProb`. -/
theorem tendsto_betaModelInfectionProbMV_zero_natCast {μx : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (n : ℕ) :
    Tendsto (fun vx ↦ betaModelInfectionProbMV μx vx (n : ℝ))
      (𝓝[>] 0) (𝓝 (homogeneousInfectionProb μx n)) := by
  simpa [homogeneousInfectionProb_def, Real.rpow_natCast] using
    tendsto_betaModelInfectionProbMV_zero hμ0 hμ1 (n : ℝ)

end Papers.arxiv_2404_00822
