module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Kleer, Johan S. H. van Leeuwaarden,
   Bas Verseveldt, "Distribution-free expectation operators for robust pricing and stocking with
   heavy-tailed demand", arXiv:2409.17962, https://arxiv.org/abs/2409.17962. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Ambiguity Sets, Two-Point Laws, and Framework Conditions

This module defines the shared mathematical objects and assumptions for the two-point reduction
framework of Kleer, van Leeuwaarden, and Verseveldt (`arXiv:2409.17962`, Section 2):

- Mean-dispersion ambiguity sets `meanDispersionAmbiguity`, `powerAmbiguity`,
  `varianceAmbiguity`, and `madAmbiguity` on `Measure ℝ` with integrable identity and dispersion.
- Two-point probability laws `twoPointLaw` built on `ProbabilityTheory.bernoulliMeasure`, along
  with weight, dispersion, and fractional-ratio functions `twoPointWeight₁`, `twoPointWeight₂`,
  `twoPointDispersion`, `twoPointRatio`, and `fractionalObjective`.
- Paper assumptions `IsAssPsi`, `IsAssPhi`, `IsNormalizedPhi`, `IsCondObjective`, and
  `IsCondMadObjective`, as well as closed-form MAD two-point parameters `madTwoPointWeight₁`,
  `madTwoPointWeight₂`, and `madTwoPointRight`.

## Main declarations

- `Papers.arxiv_2409_17962.meanDispersionAmbiguity`,
  `Papers.arxiv_2409_17962.powerAmbiguity`,
  `Papers.arxiv_2409_17962.varianceAmbiguity`,
  `Papers.arxiv_2409_17962.madAmbiguity`
- `Papers.arxiv_2409_17962.twoPointWeight₁`,
  `Papers.arxiv_2409_17962.twoPointWeight₁_def`,
  `Papers.arxiv_2409_17962.twoPointWeight₂`,
  `Papers.arxiv_2409_17962.twoPointWeight₂_def`,
  `Papers.arxiv_2409_17962.one_sub_twoPointWeight₁`,
  `Papers.arxiv_2409_17962.twoPointLaw`,
  `Papers.arxiv_2409_17962.twoPointDispersion`,
  `Papers.arxiv_2409_17962.twoPointRatio`,
  `Papers.arxiv_2409_17962.fractionalObjective`
- `Papers.arxiv_2409_17962.IsAssPsi`,
  `Papers.arxiv_2409_17962.IsAssPhi`,
  `Papers.arxiv_2409_17962.IsNormalizedPhi`,
  `Papers.arxiv_2409_17962.IsCondObjective`,
  `Papers.arxiv_2409_17962.IsCondMadObjective`
- `Papers.arxiv_2409_17962.madTwoPointWeight₁`,
  `Papers.arxiv_2409_17962.madTwoPointWeight₁_def`,
  `Papers.arxiv_2409_17962.madTwoPointWeight₂`,
  `Papers.arxiv_2409_17962.madTwoPointWeight₂_def`,
  `Papers.arxiv_2409_17962.madTwoPointRight`

## Source correspondence

- `TwoPointReduction.tex`:
  - Eq. `(2.1)` (`eq:feasible`): `meanDispersionAmbiguity`
  - Eq. `(2.2)` (`eq:feasible_p_power`): `powerAmbiguity`
  - Eqs. `(2.3)`–`(2.4)` (`eq:feasible_sigma`): `varianceAmbiguity`, `madAmbiguity`
  - Eq. `(2.5)` (`eq:problem`): `fractionalObjective`
  - Assumption 2.1 (`ass:psi`, `TwoPointReduction.tex:30`): `IsAssPsi`
  - Assumption 2.2 (`ass:phi`, `TwoPointReduction.tex:41`): `IsAssPhi`
  - Normalized dispersion condition (`TwoPointReduction.tex:51`): `IsNormalizedPhi`
  - Eq. `f(v₁, v₂)` (`eq:f`, `TwoPointReduction.tex:90`): `twoPointDispersion`
  - Condition 2.1 (`cond:objective`, `TwoPointReduction.tex:175`): `twoPointRatio`,
    `IsCondObjective`
  - MAD two-point parameters (`eq:madsolution`, `TwoPointReduction.tex:212`): `madTwoPointWeight₁`,
    `madTwoPointWeight₂`, `madTwoPointRight`
  - Condition 2.2 (`cond:mad_condition`, `TwoPointReduction.tex:220`): `IsCondMadObjective`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2409_17962

/-! ### Ambiguity sets -/

/-- Mean-dispersion ambiguity set `P(μ, s, φ)` consisting of Borel probability measures on `ℝ`
whose identity function is integrable with expectation `μ` and whose dispersion function `φ` is
integrable with expectation `s`. -/
def meanDispersionAmbiguity (μ s : ℝ) (φ : ℝ → ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
    Integrable φ P ∧ (∫ x, φ x ∂P) = s}

theorem meanDispersionAmbiguity_def (μ s : ℝ) (φ : ℝ → ℝ) :
    meanDispersionAmbiguity μ s φ =
      {P | IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
        Integrable φ P ∧ (∫ x, φ x ∂P) = s} := by rfl

@[simp]
theorem mem_meanDispersionAmbiguity_iff {μ s : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ} :
    P ∈ meanDispersionAmbiguity μ s φ ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
        Integrable φ P ∧ (∫ x, φ x ∂P) = s := by exact Iff.rfl

/-- `p`-th power deviation ambiguity set `P(μ, s^p)` with `φ(x) = |x - μ| ^ p` and target `s ^ p`.
-/
def powerAmbiguity (μ s p : ℝ) : Set (Measure ℝ) :=
  meanDispersionAmbiguity μ (s ^ p) (fun x ↦ |x - μ| ^ p)

theorem powerAmbiguity_def (μ s p : ℝ) :
    powerAmbiguity μ s p = meanDispersionAmbiguity μ (s ^ p) (fun x ↦ |x - μ| ^ p) := by rfl

@[simp]
theorem mem_powerAmbiguity_iff {μ s p : ℝ} {P : Measure ℝ} :
    P ∈ powerAmbiguity μ s p ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
        Integrable (fun x : ℝ ↦ |x - μ| ^ p) P ∧ (∫ x, |x - μ| ^ p ∂P) = s ^ p := by
  exact Iff.rfl

/-- Mean-variance ambiguity set `P(μ, σ^2)`. -/
def varianceAmbiguity (μ σ : ℝ) : Set (Measure ℝ) :=
  meanDispersionAmbiguity μ (σ ^ 2) (fun x ↦ (x - μ) ^ 2)

theorem varianceAmbiguity_def (μ σ : ℝ) :
    varianceAmbiguity μ σ = meanDispersionAmbiguity μ (σ ^ 2) (fun x ↦ (x - μ) ^ 2) := by rfl

@[simp]
theorem mem_varianceAmbiguity_iff {μ σ : ℝ} {P : Measure ℝ} :
    P ∈ varianceAmbiguity μ σ ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
        Integrable (fun x : ℝ ↦ (x - μ) ^ 2) P ∧ (∫ x, (x - μ) ^ 2 ∂P) = σ ^ 2 := by
  exact Iff.rfl

/-- Mean-MAD ambiguity set `P(μ, d)`. -/
def madAmbiguity (μ d : ℝ) : Set (Measure ℝ) :=
  meanDispersionAmbiguity μ d (fun x ↦ |x - μ|)

theorem madAmbiguity_def (μ d : ℝ) :
    madAmbiguity μ d = meanDispersionAmbiguity μ d (fun x ↦ |x - μ|) := by rfl

@[simp]
theorem mem_madAmbiguity_iff {μ d : ℝ} {P : Measure ℝ} :
    P ∈ madAmbiguity μ d ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
        Integrable (fun x : ℝ ↦ |x - μ|) P ∧ (∫ x, |x - μ| ∂P) = d := by exact Iff.rfl

/-- Variance ambiguity equals `2`-nd power ambiguity. -/
theorem varianceAmbiguity_eq_powerAmbiguity (μ σ : ℝ) :
    varianceAmbiguity μ σ = powerAmbiguity μ σ 2 := by
  ext P
  simp [sq_abs]

/-- MAD ambiguity equals `1`-st power ambiguity. -/
theorem madAmbiguity_eq_powerAmbiguity (μ d : ℝ) :
    madAmbiguity μ d = powerAmbiguity μ d 1 := by
  ext P
  simp [Real.rpow_one]

/-! ### Fractional objective and two-point probability laws -/

/-- Fractional expectation objective `E_P(ψ_u(X)) / E_P(ψ_l(X))`. -/
def fractionalObjective (ψ_u ψ_l : ℝ → ℝ) (P : Measure ℝ) : ℝ :=
  (∫ x, ψ_u x ∂P) / (∫ x, ψ_l x ∂P)

theorem fractionalObjective_def (ψ_u ψ_l : ℝ → ℝ) (P : Measure ℝ) :
    fractionalObjective ψ_u ψ_l P = (∫ x, ψ_u x ∂P) / (∫ x, ψ_l x ∂P) := by rfl

@[simp]
theorem fractionalObjective_apply (ψ_u ψ_l : ℝ → ℝ) (P : Measure ℝ) :
    fractionalObjective ψ_u ψ_l P = (∫ x, ψ_u x ∂P) / (∫ x, ψ_l x ∂P) := by rfl

/-- Left two-point probability weight `(v₂ - μ) / (v₂ - v₁)`. -/
def twoPointWeight₁ (μ v₁ v₂ : ℝ) : ℝ :=
  (v₂ - μ) / (v₂ - v₁)

theorem twoPointWeight₁_def (μ v₁ v₂ : ℝ) :
    twoPointWeight₁ μ v₁ v₂ = (v₂ - μ) / (v₂ - v₁) := by rfl

@[simp]
theorem twoPointWeight₁_apply (μ v₁ v₂ : ℝ) :
    twoPointWeight₁ μ v₁ v₂ = (v₂ - μ) / (v₂ - v₁) := by rfl

/-- Right two-point probability weight `(μ - v₁) / (v₂ - v₁)`. -/
def twoPointWeight₂ (μ v₁ v₂ : ℝ) : ℝ :=
  (μ - v₁) / (v₂ - v₁)

theorem twoPointWeight₂_def (μ v₁ v₂ : ℝ) :
    twoPointWeight₂ μ v₁ v₂ = (μ - v₁) / (v₂ - v₁) := by rfl

@[simp]
theorem twoPointWeight₂_apply (μ v₁ v₂ : ℝ) :
    twoPointWeight₂ μ v₁ v₂ = (μ - v₁) / (v₂ - v₁) := by rfl

/-- Nonnegativity of the left two-point weight when `μ ≤ v₂` and `v₁ < v₂`. -/
theorem twoPointWeight₁_nonneg {μ v₁ v₂ : ℝ} (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂) :
    0 ≤ twoPointWeight₁ μ v₁ v₂ :=
  div_nonneg (sub_nonneg.mpr hv₂) (sub_pos.mpr h₁₂).le

/-- Nonnegativity of the right two-point weight when `v₁ ≤ μ` and `v₁ < v₂`. -/
theorem twoPointWeight₂_nonneg {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (h₁₂ : v₁ < v₂) :
    0 ≤ twoPointWeight₂ μ v₁ v₂ :=
  div_nonneg (sub_nonneg.mpr hv₁) (sub_pos.mpr h₁₂).le

/-- Strict positivity of the left two-point weight when `μ < v₂` and `v₁ < v₂`. -/
theorem twoPointWeight₁_pos {μ v₁ v₂ : ℝ} (hv₂ : μ < v₂) (h₁₂ : v₁ < v₂) :
    0 < twoPointWeight₁ μ v₁ v₂ :=
  div_pos (sub_pos.mpr hv₂) (sub_pos.mpr h₁₂)

/-- Strict positivity of the right two-point weight when `v₁ < μ` and `v₁ < v₂`. -/
theorem twoPointWeight₂_pos {μ v₁ v₂ : ℝ} (hv₁ : v₁ < μ) (h₁₂ : v₁ < v₂) :
    0 < twoPointWeight₂ μ v₁ v₂ :=
  div_pos (sub_pos.mpr hv₁) (sub_pos.mpr h₁₂)

/-- Sum of the two-point probability weights equals `1` when `v₁ ≠ v₂`. -/
theorem twoPointWeight₁_add_twoPointWeight₂ {μ v₁ v₂ : ℝ} (h₁₂ : v₁ ≠ v₂) :
    twoPointWeight₁ μ v₁ v₂ + twoPointWeight₂ μ v₁ v₂ = 1 := by
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  rw [twoPointWeight₁_apply, twoPointWeight₂_apply, ← add_div, div_eq_one_iff_eq hne]
  ring

/-- Complement identity `1 - w₁ = w₂` for the two-point probability weights when `v₁ ≠ v₂`. -/
theorem one_sub_twoPointWeight₁ {μ v₁ v₂ : ℝ} (h₁₂ : v₁ ≠ v₂) :
    1 - twoPointWeight₁ μ v₁ v₂ = twoPointWeight₂ μ v₁ v₂ := by
  linarith [twoPointWeight₁_add_twoPointWeight₂ (μ := μ) h₁₂]

/-- Upper bound `w₁ ≤ 1` for the left two-point weight when `v₁ ≤ μ` and `v₁ < v₂`. -/
theorem twoPointWeight₁_le_one {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (h₁₂ : v₁ < v₂) :
    twoPointWeight₁ μ v₁ v₂ ≤ 1 := by
  rw [← twoPointWeight₁_add_twoPointWeight₂ (μ := μ) h₁₂.ne]
  exact le_add_of_nonneg_right (twoPointWeight₂_nonneg hv₁ h₁₂)

/-- Clamped `unitInterval` weight for the two-point Bernoulli distribution. -/
def twoPointUnitWeight (μ v₁ v₂ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (twoPointWeight₁ μ v₁ v₂)),
    le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

@[simp]
theorem coe_twoPointUnitWeight_of_mem {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂)
    (h₁₂ : v₁ < v₂) :
    (twoPointUnitWeight μ v₁ v₂ : ℝ) = twoPointWeight₁ μ v₁ v₂ := by
  have h0 : 0 ≤ twoPointWeight₁ μ v₁ v₂ := twoPointWeight₁_nonneg hv₂ h₁₂
  have h1 : twoPointWeight₁ μ v₁ v₂ ≤ 1 := twoPointWeight₁_le_one hv₁ h₁₂
  dsimp [twoPointUnitWeight]
  rw [min_eq_right h1, max_eq_right h0]

/-- Canonical two-point probability distribution supported on `{v₁, v₂}` with mean `μ`
(when `v₁ ≤ μ ≤ v₂` and `v₁ < v₂`), constructed via `ProbabilityTheory.bernoulliMeasure`. -/
def twoPointLaw (μ v₁ v₂ : ℝ) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure v₁ v₂ (twoPointUnitWeight μ v₁ v₂)

theorem twoPointLaw_def (μ v₁ v₂ : ℝ) :
    twoPointLaw μ v₁ v₂ =
      ProbabilityTheory.bernoulliMeasure v₁ v₂ (twoPointUnitWeight μ v₁ v₂) := by rfl

instance instIsProbabilityMeasureTwoPointLaw (μ v₁ v₂ : ℝ) :
    IsProbabilityMeasure (twoPointLaw μ v₁ v₂) := by
  rw [twoPointLaw_def]
  infer_instance

/-- Every function on `ℝ` is integrable under `twoPointLaw μ v₁ v₂`. -/
theorem integrable_twoPointLaw {E : Type*} [NormedAddCommGroup E]
    (μ v₁ v₂ : ℝ) (f : ℝ → E) :
    Integrable f (twoPointLaw μ v₁ v₂) := by
  rw [twoPointLaw_def]
  exact integrable_bernoulliMeasure v₁ v₂ _ f

/-- Expectation formula for `twoPointLaw μ v₁ v₂` when `v₁ ≤ μ ≤ v₂` and `v₁ < v₂`. -/
theorem integral_twoPointLaw {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂twoPointLaw μ v₁ v₂ =
      twoPointWeight₁ μ v₁ v₂ • f v₁ + twoPointWeight₂ μ v₁ v₂ • f v₂ := by
  rw [twoPointLaw_def, integral_bernoulliMeasure, coe_twoPointUnitWeight_of_mem hv₁ hv₂ h₁₂,
    one_sub_twoPointWeight₁ (ne_of_lt h₁₂)]

/-- Real-valued expectation formula for `twoPointLaw μ v₁ v₂`. -/
theorem integral_twoPointLaw_real {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPointLaw μ v₁ v₂ =
      twoPointWeight₁ μ v₁ v₂ * f v₁ + twoPointWeight₂ μ v₁ v₂ * f v₂ :=
  integral_twoPointLaw hv₁ hv₂ h₁₂ f

@[simp]
theorem integral_id_twoPointLaw {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂) :
    ∫ x, x ∂twoPointLaw μ v₁ v₂ = μ := by
  rw [integral_twoPointLaw_real hv₁ hv₂ h₁₂ (fun x ↦ x)]
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h₁₂)
  simp only [twoPointWeight₁_apply, twoPointWeight₂_apply]
  field_simp [hne]
  ring

/-- Upper tail probability `(twoPointLaw μ v₁ v₂).real (Set.Ici t)` when `v₁ < t ≤ v₂`. -/
theorem twoPointLaw_real_Ici {μ v₁ v₂ t : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂)
    (hvt₁ : v₁ < t) (hvt₂ : t ≤ v₂) :
    (twoPointLaw μ v₁ v₂).real (Set.Ici t) = twoPointWeight₂ μ v₁ v₂ := by
  rw [twoPointLaw_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ measurableSet_Ici (not_le.mpr hvt₁) hvt₂,
    coe_twoPointUnitWeight_of_mem hv₁ hv₂ h₁₂, one_sub_twoPointWeight₁ (ne_of_lt h₁₂)]

/-- Two-point dispersion functional `f(v₁, v₂) = w₁ * φ(v₁) + w₂ * φ(v₂)`. -/
def twoPointDispersion (μ : ℝ) (φ : ℝ → ℝ) (v₁ v₂ : ℝ) : ℝ :=
  twoPointWeight₁ μ v₁ v₂ * φ v₁ + twoPointWeight₂ μ v₁ v₂ * φ v₂

theorem twoPointDispersion_def (μ : ℝ) (φ : ℝ → ℝ) (v₁ v₂ : ℝ) :
    twoPointDispersion μ φ v₁ v₂ =
      twoPointWeight₁ μ v₁ v₂ * φ v₁ + twoPointWeight₂ μ v₁ v₂ * φ v₂ := by rfl

@[simp]
theorem twoPointDispersion_apply (μ : ℝ) (φ : ℝ → ℝ) (v₁ v₂ : ℝ) :
    twoPointDispersion μ φ v₁ v₂ =
      twoPointWeight₁ μ v₁ v₂ * φ v₁ + twoPointWeight₂ μ v₁ v₂ * φ v₂ := by rfl

/-- Expectation of `φ` under `twoPointLaw μ v₁ v₂` equals `twoPointDispersion μ φ v₁ v₂`. -/
theorem integral_dispersion_twoPointLaw {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂)
    (h₁₂ : v₁ < v₂) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂twoPointLaw μ v₁ v₂ = twoPointDispersion μ φ v₁ v₂ :=
  integral_twoPointLaw_real hv₁ hv₂ h₁₂ φ

/-- Feasibility of `twoPointLaw μ v₁ v₂` in `meanDispersionAmbiguity μ s φ`. -/
theorem twoPointLaw_mem_meanDispersionAmbiguity_iff {μ s : ℝ} {φ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂) :
    twoPointLaw μ v₁ v₂ ∈ meanDispersionAmbiguity μ s φ ↔
      twoPointDispersion μ φ v₁ v₂ = s := by
  rw [mem_meanDispersionAmbiguity_iff]
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · rw [← integral_dispersion_twoPointLaw hv₁ hv₂ h₁₂ φ]
    exact h.2.2.2.2
  · exact ⟨instIsProbabilityMeasureTwoPointLaw μ v₁ v₂,
      integrable_twoPointLaw μ v₁ v₂ id, integral_id_twoPointLaw hv₁ hv₂ h₁₂,
      integrable_twoPointLaw μ v₁ v₂ φ, (integral_dispersion_twoPointLaw hv₁ hv₂ h₁₂ φ).trans hs⟩

/-- Two-point objective ratio `g(v₁, v₂) = (w₁ ψ_u(v₁) + w₂ ψ_u(v₂)) / (w₁ ψ_l(v₁) + w₂ ψ_l(v₂))`.
-/
def twoPointRatio (μ : ℝ) (ψ_u ψ_l : ℝ → ℝ) (v₁ v₂ : ℝ) : ℝ :=
  (twoPointWeight₁ μ v₁ v₂ * ψ_u v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_u v₂) /
    (twoPointWeight₁ μ v₁ v₂ * ψ_l v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_l v₂)

theorem twoPointRatio_def (μ : ℝ) (ψ_u ψ_l : ℝ → ℝ) (v₁ v₂ : ℝ) :
    twoPointRatio μ ψ_u ψ_l v₁ v₂ =
      (twoPointWeight₁ μ v₁ v₂ * ψ_u v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_u v₂) /
        (twoPointWeight₁ μ v₁ v₂ * ψ_l v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_l v₂) := by rfl

@[simp]
theorem twoPointRatio_apply (μ : ℝ) (ψ_u ψ_l : ℝ → ℝ) (v₁ v₂ : ℝ) :
    twoPointRatio μ ψ_u ψ_l v₁ v₂ =
      (twoPointWeight₁ μ v₁ v₂ * ψ_u v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_u v₂) /
        (twoPointWeight₁ μ v₁ v₂ * ψ_l v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_l v₂) := by rfl

/-- Evaluation of `fractionalObjective` on `twoPointLaw μ v₁ v₂`. -/
theorem fractionalObjective_twoPointLaw {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂)
    (h₁₂ : v₁ < v₂) (ψ_u ψ_l : ℝ → ℝ) :
    fractionalObjective ψ_u ψ_l (twoPointLaw μ v₁ v₂) = twoPointRatio μ ψ_u ψ_l v₁ v₂ := by
  rw [fractionalObjective_apply, twoPointRatio_apply,
    integral_twoPointLaw_real hv₁ hv₂ h₁₂ ψ_u, integral_twoPointLaw_real hv₁ hv₂ h₁₂ ψ_l]

/-! ### Section 2 assumptions and MAD explicit two-point parameters -/

/-- Assumption 2.1 (`ass:psi`): at threshold `t`, `ψ_u` is concave and non-decreasing on each of
`(-∞, t)` and `[t, ∞)`, while `ψ_l` is convex and non-increasing on each of `(-∞, t)` and `[t, ∞)`.
-/
def IsAssPsi (t : ℝ) (ψ_u ψ_l : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Iio t) ψ_u ∧ MonotoneOn ψ_u (Set.Iio t) ∧
    ConcaveOn ℝ (Set.Ici t) ψ_u ∧ MonotoneOn ψ_u (Set.Ici t) ∧
    ConvexOn ℝ (Set.Iio t) ψ_l ∧ AntitoneOn ψ_l (Set.Iio t) ∧
    ConvexOn ℝ (Set.Ici t) ψ_l ∧ AntitoneOn ψ_l (Set.Ici t)

theorem IsAssPsi_def (t : ℝ) (ψ_u ψ_l : ℝ → ℝ) :
    IsAssPsi t ψ_u ψ_l =
      (ConcaveOn ℝ (Set.Iio t) ψ_u ∧ MonotoneOn ψ_u (Set.Iio t) ∧
        ConcaveOn ℝ (Set.Ici t) ψ_u ∧ MonotoneOn ψ_u (Set.Ici t) ∧
        ConvexOn ℝ (Set.Iio t) ψ_l ∧ AntitoneOn ψ_l (Set.Iio t) ∧
        ConvexOn ℝ (Set.Ici t) ψ_l ∧ AntitoneOn ψ_l (Set.Ici t)) := by rfl

/-- Assumption 2.2 (`ass:phi`): `φ` is strictly convex on `ℝ`, differentiable on `ℝ \ {μ}`, and
superlinear as `|x| → ∞`. -/
def IsAssPhi (μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  StrictConvexOn ℝ Set.univ φ ∧
    (∀ x, x ≠ μ → DifferentiableAt ℝ φ x) ∧
    Filter.Tendsto (fun x : ℝ ↦ |φ x / x|) (Filter.cocompact ℝ) Filter.atTop

theorem IsAssPhi_def (μ : ℝ) (φ : ℝ → ℝ) :
    IsAssPhi μ φ =
      (StrictConvexOn ℝ Set.univ φ ∧
        (∀ x, x ≠ μ → DifferentiableAt ℝ φ x) ∧
        Filter.Tendsto (fun x : ℝ ↦ |φ x / x|) (Filter.cocompact ℝ) Filter.atTop) := by rfl

/-- Normalized dispersion condition (`prop:zero`): `φ` satisfies Assumption 2.2 together with
`φ μ = 0` and global minimum `0 ≤ φ x` at `μ`. -/
def IsNormalizedPhi (μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsAssPhi μ φ ∧ φ μ = 0 ∧ ∀ x, 0 ≤ φ x

theorem IsNormalizedPhi_def (μ : ℝ) (φ : ℝ → ℝ) :
    IsNormalizedPhi μ φ = (IsAssPhi μ φ ∧ φ μ = 0 ∧ ∀ x, 0 ≤ φ x) := by rfl

/-- Condition 2.1 (`cond:objective`): for every fixed `v₁ < μ`, `v₂ ↦ twoPointRatio μ ψ_u ψ_l v₁ v₂`
is non-decreasing on `(μ, ∞)`. -/
def IsCondObjective (μ : ℝ) (ψ_u ψ_l : ℝ → ℝ) : Prop :=
  ∀ v₁ < μ, MonotoneOn (twoPointRatio μ ψ_u ψ_l v₁) (Set.Ioi μ)

theorem IsCondObjective_def (μ : ℝ) (ψ_u ψ_l : ℝ → ℝ) :
    IsCondObjective μ ψ_u ψ_l =
      ∀ v₁ < μ, MonotoneOn (twoPointRatio μ ψ_u ψ_l v₁) (Set.Ioi μ) := by rfl

/-- Condition 2.2 (`cond:mad_condition`): monotonicity in `v₂` for `v₁ < μ - d / 2` and
antitonicity in `v₁` for `v₂ > μ + d / 2`. -/
def IsCondMadObjective (μ d : ℝ) (ψ_u ψ_l : ℝ → ℝ) : Prop :=
  (∀ v₁ < μ - d / 2, MonotoneOn (twoPointRatio μ ψ_u ψ_l v₁) (Set.Ioi μ)) ∧
    (∀ v₂ > μ + d / 2, AntitoneOn (fun v₁ ↦ twoPointRatio μ ψ_u ψ_l v₁ v₂) (Set.Iio μ))

theorem IsCondMadObjective_def (μ d : ℝ) (ψ_u ψ_l : ℝ → ℝ) :
    IsCondMadObjective μ d ψ_u ψ_l =
      ((∀ v₁ < μ - d / 2, MonotoneOn (twoPointRatio μ ψ_u ψ_l v₁) (Set.Ioi μ)) ∧
        (∀ v₂ > μ + d / 2, AntitoneOn (fun v₁ ↦ twoPointRatio μ ψ_u ψ_l v₁ v₂) (Set.Iio μ))) := by
  rfl

/-- Explicit left weight `d / (2 * (μ - v₁))` for a two-point distribution in `madAmbiguity μ d`.
-/
def madTwoPointWeight₁ (μ d v₁ : ℝ) : ℝ :=
  d / (2 * (μ - v₁))

theorem madTwoPointWeight₁_def (μ d v₁ : ℝ) :
    madTwoPointWeight₁ μ d v₁ = d / (2 * (μ - v₁)) := by rfl

@[simp]
theorem madTwoPointWeight₁_apply (μ d v₁ : ℝ) :
    madTwoPointWeight₁ μ d v₁ = d / (2 * (μ - v₁)) := by rfl

/-- Explicit right weight `1 - d / (2 * (μ - v₁))` for a two-point distribution in
`madAmbiguity μ d`. -/
def madTwoPointWeight₂ (μ d v₁ : ℝ) : ℝ :=
  1 - d / (2 * (μ - v₁))

theorem madTwoPointWeight₂_def (μ d v₁ : ℝ) :
    madTwoPointWeight₂ μ d v₁ = 1 - d / (2 * (μ - v₁)) := by rfl

@[simp]
theorem madTwoPointWeight₂_apply (μ d v₁ : ℝ) :
    madTwoPointWeight₂ μ d v₁ = 1 - d / (2 * (μ - v₁)) := by rfl

/-- Explicit upper support point `v₂(v₁)` for a two-point distribution in `madAmbiguity μ d`. -/
def madTwoPointRight (μ d v₁ : ℝ) : ℝ :=
  μ + d / 2 + d ^ 2 / (4 * μ - 4 * v₁ - 2 * d)

theorem madTwoPointRight_def (μ d v₁ : ℝ) :
    madTwoPointRight μ d v₁ = μ + d / 2 + d ^ 2 / (4 * μ - 4 * v₁ - 2 * d) := by rfl

@[simp]
theorem madTwoPointRight_apply (μ d v₁ : ℝ) :
    madTwoPointRight μ d v₁ = μ + d / 2 + d ^ 2 / (4 * μ - 4 * v₁ - 2 * d) := by rfl

end Papers.arxiv_2409_17962
