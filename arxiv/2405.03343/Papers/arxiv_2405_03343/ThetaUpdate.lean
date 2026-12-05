module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Pragliola, Daniela Calvetti, and Erkki
   Somersalo, "An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023",
   arXiv:2405.03343 (v1), https://arxiv.org/abs/2405.03343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Variance Update and Hybrid Hyperprior Parameter Consistency

This module formalizes the one-dimensional prior-variance (`θ_j`) update step and the two-phase
hyperprior parameter-consistency equations of the sparsity-promoting hybrid Iterative Alternating
Sequential (IAS) method for Electrical Impedance Tomography in Pragliola, Calvetti, and Somersalo
(`arXiv:2405.03343v1`, Sections 4–5).

Given a generalized gamma hyperprior with power parameter `r ≠ 0`, shape `β > 0`, and positive
componentwise scale `ϑ > 0`, fixing the increment `z = ζ_j` decouples the coordinatewise variance
minimization of the Gibbs energy into independent one-dimensional problems on `(0, ∞)` governed by
the objective
`thetaSubObj r β ϑ z θ = (1 / 2) * (z ^ 2 / θ) + (θ / ϑ) ^ r - (r * β - 3 / 2) * log (θ / ϑ)`,
where `η = r * β - 3 / 2` is the focality parameter.

## Main declarations

* `Papers.«arxiv-2405.03343».focalityParam`: focality parameter `η = r * β - 3 / 2`.
* `Papers.«arxiv-2405.03343».thetaSubObj`: decoupled one-dimensional `θ`-update objective
  functional.
* `Papers.«arxiv-2405.03343».thetaFirstOrderRes`: first-order optimality residual for the
  `θ`-update.
* `Papers.«arxiv-2405.03343».thetaScoreFn`: normalized score function
  `x ↦ r * x ^ r - η - z ^ 2 / (2 * ϑ * x)`, strictly increasing on `(0, ∞)` for every `r ≠ 0`
  (both `r > 0` and `r < 0`).
* `Papers.«arxiv-2405.03343».thetaBaseline`: baseline variance `ϑ * (η / r) ^ (1 / r)` at zero
  increment.
* `Papers.«arxiv-2405.03343».existsUnique_thetaSubObj_minimizer` and
  `Papers.«arxiv-2405.03343».thetaUpdateSol`: universal existence, uniqueness, first-order
  characterization, and monotonicity in `|z|` of the global minimizer on `(0, ∞)` across the entire
  admissible generalized-gamma regime `(0 < r ∧ 0 < η) ∨ (r < 0 ∧ 0 < β)`.
* `Papers.«arxiv-2405.03343».thetaUpdateGamma`, `Papers.«arxiv-2405.03343».thetaUpdateInvGamma`, and
  `Papers.«arxiv-2405.03343».sqrt_thetaUpdateSol_half_cubic`: closed-form minimizers for the gamma
  (`r = 1`) and inverse-gamma (`r = -1`) hyperpriors and exact cubic characterization
  `u ^ 3 - 2 * η * u ^ 2 - z ^ 2 / ϑ = 0` (together with its depressed shift) for `r = 1 / 2`.
* `Papers.«arxiv-2405.03343».SatisfiesHybridConsistency`,
  `Papers.«arxiv-2405.03343».ratioBaselineToMean`,
  `Papers.«arxiv-2405.03343».existsUnique_hybridConsistency_half`, and
  `Papers.«arxiv-2405.03343».existsUnique_hybridConsistency_invGamma`: baseline and marginal-mean
  consistency between Phase I (`r₁ = 1`) and Phase II (`r₂ = 1 / 2` or `r₂ = -1`) hyperpriors,
  proved equivalent to equality of generalized-gamma expectations via
  `TauCeti.Probability.generalizedGammaMeasure`, together with unique closed-form Phase II
  parameters and Section 5 numerical verification at `η₁ = 3 × 10⁻⁴`, `ϑ₁ = 0.03`.

## Source correspondence

* Section 4, Subsection 2a (`\label{sec:ias}`, lines 445–459): `focalityParam`, `thetaBaseline`,
  `integral_id_generalizedGammaMeasure_eq`, `SatisfiesHybridConsistency` (`\label{eq:conpar1}`,
  `\label{eq:conpar2}`), `ratioBaselineToMean`, `satisfiesHybridConsistency_iff_ratio`,
  `hybridPhase2BetaHalf`, `hybridPhase2ScaleHalf`, `existsUnique_hybridConsistency_half`,
  `hybridPhase2BetaInvGamma`, `hybridPhase2ScaleInvGamma`, and
  `existsUnique_hybridConsistency_invGamma`.
* Section 4, Subsection 3b (lines 535–547): `thetaSubObj` (`\label{update_theta}`),
  `thetaFirstOrderRes`, `hasDerivAt_thetaSubObj`, `thetaFirstOrderRes_eq_mul_deriv`,
  `deriv_thetaSubObj_eq_zero_iff`, `strictMonoOn_thetaScoreFn`,
  `existsUnique_thetaSubObj_minimizer`, `thetaUpdateSol`, `thetaUpdateGamma`, and
  `thetaUpdateSol_one_eq_thetaUpdateGamma`.
* Section 4, Stage 4 (line 551) and Section 5 (`\label{sec:test}`, line 589):
  `thetaUpdateInvGamma`, `thetaUpdateSol_neg_one_eq_thetaUpdateInvGamma`,
  `sqrt_thetaUpdateSol_half_cubic`, `satisfiesHybridConsistency_ktc23_half`, and
  `satisfiesHybridConsistency_ktc23_invGamma`.
-/

public section

noncomputable section

open MeasureTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2405_03343

/-! ### Focality parameter, baseline variance, and 1D `θ`-update objective -/

/-- The focality parameter `η = r * β - 3 / 2` associated with generalized-gamma power parameter
`r` and shape parameter `β`. -/
def focalityParam (r β : ℝ) : ℝ :=
  r * β - 3 / 2

theorem focalityParam_def (r β : ℝ) : focalityParam r β = r * β - 3 / 2 := by
  rfl

@[simp, grind =]
theorem focalityParam_one (β : ℝ) : focalityParam 1 β = β - 3 / 2 := by
  simp [focalityParam]

@[simp, grind =]
theorem focalityParam_neg_one (β : ℝ) : focalityParam (-1) β = -β - 3 / 2 := by
  simp [focalityParam]

theorem focalityParam_half (β : ℝ) : focalityParam (1 / 2) β = β / 2 - 3 / 2 := by
  rw [focalityParam_def]
  ring

/-- For positive power parameter `r`, the focality parameter is positive if and only if
`3 / (2 * r) < β`. -/
theorem focalityParam_pos_iff {r β : ℝ} (hr : 0 < r) :
    0 < focalityParam r β ↔ 3 / (2 * r) < β := by
  rw [focalityParam_def, sub_pos, div_lt_iff₀ (by positivity : (0 : ℝ) < 2),
    div_lt_iff₀ (by positivity : 0 < 2 * r)]
  constructor <;> intro h <;> nlinarith

/-- When `r < 0` and `0 < β`, the focality parameter `η = r * β - 3 / 2` is strictly negative. -/
theorem focalityParam_neg_of_neg_of_pos {r β : ℝ} (hr : r < 0) (hβ : 0 < β) :
    focalityParam r β < 0 := by
  rw [focalityParam_def]
  have hmul : r * β < 0 := mul_neg_of_neg_of_pos hr hβ
  linarith

private lemma admissible_ne_zero {r β : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) : r ≠ 0 := by
  rcases hrβ with ⟨hr, _⟩ | ⟨hr, _⟩
  · exact hr.ne'
  · exact hr.ne

private lemma admissible_div_pos {r β : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) :
    0 < focalityParam r β / r := by
  rcases hrβ with ⟨hr, hη⟩ | ⟨hr, hβ⟩
  · exact div_pos hη hr
  · exact div_pos_of_neg_of_neg (focalityParam_neg_of_neg_of_pos hr hβ) hr

/-- The baseline variance value `ϑ * (η / r) ^ (1 / r)` attained when the increment vanishes. -/
def thetaBaseline (r β ϑ : ℝ) : ℝ :=
  ϑ * (focalityParam r β / r) ^ (1 / r)

theorem thetaBaseline_def (r β ϑ : ℝ) :
    thetaBaseline r β ϑ = ϑ * (focalityParam r β / r) ^ (1 / r) := by
  rfl

@[simp, grind =]
theorem thetaBaseline_one (β ϑ : ℝ) : thetaBaseline 1 β ϑ = ϑ * (β - 3 / 2) := by
  simp [thetaBaseline]

@[simp, grind =]
theorem thetaBaseline_neg_one (β ϑ : ℝ) : thetaBaseline (-1) β ϑ = ϑ / (β + 3 / 2) := by
  rw [thetaBaseline_def, focalityParam_neg_one]
  have hdiv : (-β - 3 / 2) / (-1 : ℝ) = β + 3 / 2 := by ring
  have hexp : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
  rw [hdiv, hexp, rpow_neg_one, ← div_eq_mul_inv]

theorem thetaBaseline_half (β ϑ : ℝ) : thetaBaseline (1 / 2) β ϑ = ϑ * (β - 3) ^ 2 := by
  rw [thetaBaseline_def, focalityParam_half]
  have hdiv : (β / 2 - 3 / 2) / (1 / 2 : ℝ) = β - 3 := by ring
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) := by norm_num
  rw [hdiv, hexp, rpow_natCast]

/-- In the admissible generalized-gamma regime with positive scale `ϑ`, the baseline variance is
strictly positive. -/
theorem thetaBaseline_pos {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) :
    0 < thetaBaseline r β ϑ :=
  mul_pos hϑ (rpow_pos_of_pos (admissible_div_pos hrβ) (1 / r))

/-- The coordinatewise one-dimensional `θ`-update objective functional
`(1 / 2) * (z ^ 2 / θ) + (θ / ϑ) ^ r - η * log (θ / ϑ)` with `η = focalityParam r β`. -/
def thetaSubObj (r β ϑ z θ : ℝ) : ℝ :=
  (1 / 2) * (z ^ 2 / θ) + (θ / ϑ) ^ r - focalityParam r β * Real.log (θ / ϑ)

theorem thetaSubObj_def (r β ϑ z θ : ℝ) :
    thetaSubObj r β ϑ z θ =
      (1 / 2) * (z ^ 2 / θ) + (θ / ϑ) ^ r - focalityParam r β * Real.log (θ / ϑ) := by
  rfl

@[simp, grind =]
theorem thetaSubObj_neg_z (r β ϑ z θ : ℝ) :
    thetaSubObj r β ϑ (-z) θ = thetaSubObj r β ϑ z θ := by
  simp [thetaSubObj]

@[simp, grind =]
theorem thetaSubObj_abs_z (r β ϑ z θ : ℝ) :
    thetaSubObj r β ϑ |z| θ = thetaSubObj r β ϑ z θ := by
  simp [thetaSubObj]

@[simp, grind =]
theorem thetaSubObj_self_scale {r β ϑ : ℝ} (hϑ : 0 < ϑ) (z : ℝ) :
    thetaSubObj r β ϑ z ϑ = (1 / 2) * (z ^ 2 / ϑ) + 1 := by
  simp [thetaSubObj, div_self hϑ.ne']

/-- The first-order optimality residual
`-(1 / 2) * (z / θ) ^ 2 * ϑ + r * (θ / ϑ) ^ (r - 1) - η * (ϑ / θ)` for the `θ`-update equation. -/
def thetaFirstOrderRes (r η ϑ z θ : ℝ) : ℝ :=
  -(1 / 2) * (z / θ) ^ 2 * ϑ + r * (θ / ϑ) ^ (r - 1) - η * (ϑ / θ)

theorem thetaFirstOrderRes_def (r η ϑ z θ : ℝ) :
    thetaFirstOrderRes r η ϑ z θ =
      -(1 / 2) * (z / θ) ^ 2 * ϑ + r * (θ / ϑ) ^ (r - 1) - η * (ϑ / θ) := by
  rfl

@[simp, grind =]
theorem thetaFirstOrderRes_neg_z (r η ϑ z θ : ℝ) :
    thetaFirstOrderRes r η ϑ (-z) θ = thetaFirstOrderRes r η ϑ z θ := by
  simp [thetaFirstOrderRes, neg_div]

/-- Exact derivative of the one-dimensional `θ`-update objective on `(0, ∞)`. -/
theorem hasDerivAt_thetaSubObj {r β ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    HasDerivAt (thetaSubObj r β ϑ z)
      (-(1 / 2) * (z ^ 2 / θ ^ 2) + (r / ϑ) * (θ / ϑ) ^ (r - 1) - focalityParam r β / θ) θ := by
  have hdiv_pos : 0 < θ / ϑ := div_pos hθ hϑ
  have hlin : HasDerivAt (fun t : ℝ ↦ t / ϑ) (1 / ϑ) θ :=
    (hasDerivAt_id θ).div_const ϑ
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (z ^ 2 / t)) (-(1 / 2) * (z ^ 2 / θ ^ 2)) θ := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (1 / 2 * z ^ 2) * t⁻¹)
        ((1 / 2 * z ^ 2) * -(θ ^ 2)⁻¹) θ :=
      (hasDerivAt_inv hθ.ne').const_mul (1 / 2 * z ^ 2)
    convert hinv using 1
    · ext t
      ring
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (t / ϑ) ^ r) ((r / ϑ) * (θ / ϑ) ^ (r - 1)) θ := by
    have hrpow := hlin.rpow_const (p := r) (Or.inl hdiv_pos.ne')
    convert hrpow using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ focalityParam r β * Real.log (t / ϑ))
      (focalityParam r β / θ) θ := by
    have hlog := (hlin.log hdiv_pos.ne').const_mul (focalityParam r β)
    convert hlog using 1
    field_simp [hϑ.ne', hθ.ne']
  exact (h1.add h2).sub h3

/-- Closed-form `deriv` of `thetaSubObj` at any `θ > 0` when `ϑ > 0`. -/
theorem deriv_thetaSubObj {r β ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    deriv (thetaSubObj r β ϑ z) θ =
      -(1 / 2) * (z ^ 2 / θ ^ 2) + (r / ϑ) * (θ / ϑ) ^ (r - 1) - focalityParam r β / θ :=
  (hasDerivAt_thetaSubObj hϑ hθ).deriv

/-- The paper's first-order residual equals `ϑ` times the derivative of `thetaSubObj`. -/
theorem thetaFirstOrderRes_eq_mul_deriv {r β ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    thetaFirstOrderRes r (focalityParam r β) ϑ z θ = ϑ * deriv (thetaSubObj r β ϑ z) θ := by
  rw [deriv_thetaSubObj hϑ hθ, thetaFirstOrderRes_def]
  have hϑ_ne : ϑ ≠ 0 := hϑ.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  field_simp [hϑ_ne, hθ_ne]

/-- On `(0, ∞)`, vanishing of the derivative of `thetaSubObj` is equivalent to the first-order
residual equation `thetaFirstOrderRes = 0`. -/
theorem deriv_thetaSubObj_eq_zero_iff {r β ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    deriv (thetaSubObj r β ϑ z) θ = 0 ↔
      thetaFirstOrderRes r (focalityParam r β) ϑ z θ = 0 := by
  rw [thetaFirstOrderRes_eq_mul_deriv hϑ hθ, mul_eq_zero, or_iff_right hϑ.ne']

/-- Normalized monotone score function `r * x ^ r - η - z ^ 2 / (2 * ϑ * x)` in the dimensionless
ratio `x = θ / ϑ`. -/
def thetaScoreFn (r η ϑ z x : ℝ) : ℝ :=
  r * x ^ r - η - z ^ 2 / (2 * ϑ * x)

theorem thetaScoreFn_def (r η ϑ z x : ℝ) :
    thetaScoreFn r η ϑ z x = r * x ^ r - η - z ^ 2 / (2 * ϑ * x) := by
  rfl

/-- Multiplying the derivative of `thetaSubObj` by `θ > 0` yields `thetaScoreFn` evaluated at the
dimensionless ratio `θ / ϑ`. -/
theorem theta_mul_deriv_thetaSubObj_eq_thetaScoreFn {r β ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    θ * deriv (thetaSubObj r β ϑ z) θ =
      thetaScoreFn r (focalityParam r β) ϑ z (θ / ϑ) := by
  rw [deriv_thetaSubObj hϑ hθ, thetaScoreFn_def]
  have hdiv : 0 < θ / ϑ := div_pos hθ hϑ
  have hrpow : (θ / ϑ) * (θ / ϑ) ^ (r - 1) = (θ / ϑ) ^ r := by
    calc
      (θ / ϑ) * (θ / ϑ) ^ (r - 1) = (θ / ϑ) ^ (1 : ℝ) * (θ / ϑ) ^ (r - 1) := by rw [rpow_one]
      _ = (θ / ϑ) ^ (1 + (r - 1)) := (rpow_add hdiv 1 (r - 1)).symm
      _ = (θ / ϑ) ^ r := by ring_nf
  have hϑ_ne : ϑ ≠ 0 := hϑ.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  calc
    θ * (-(1 / 2) * (z ^ 2 / θ ^ 2) + (r / ϑ) * (θ / ϑ) ^ (r - 1) - focalityParam r β / θ)
      = r * ((θ / ϑ) * (θ / ϑ) ^ (r - 1)) - focalityParam r β -
          z ^ 2 / (2 * ϑ * (θ / ϑ)) := by
        field_simp [hϑ_ne, hθ_ne]
        ring
    _ = r * (θ / ϑ) ^ r - focalityParam r β - z ^ 2 / (2 * ϑ * (θ / ϑ)) := by
        rw [hrpow]

/-- Exact proportionality between `thetaFirstOrderRes` and `thetaScoreFn` on `(0, ∞)`. -/
theorem thetaFirstOrderRes_eq_div_mul_thetaScoreFn {r η ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    thetaFirstOrderRes r η ϑ z θ = (ϑ / θ) * thetaScoreFn r η ϑ z (θ / ϑ) := by
  rw [thetaFirstOrderRes_def, thetaScoreFn_def]
  have hdiv : 0 < θ / ϑ := div_pos hθ hϑ
  have hrpow : (θ / ϑ) ^ (r - 1) = (θ / ϑ) ^ r / (θ / ϑ) := by
    rw [rpow_sub hdiv, rpow_one]
  rw [hrpow]
  have hϑ_ne : ϑ ≠ 0 := hϑ.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  field_simp [hϑ_ne, hθ_ne]
  ring

theorem thetaFirstOrderRes_eq_zero_iff_thetaScoreFn {r η ϑ z θ : ℝ} (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    thetaFirstOrderRes r η ϑ z θ = 0 ↔ thetaScoreFn r η ϑ z (θ / ϑ) = 0 := by
  rw [thetaFirstOrderRes_eq_div_mul_thetaScoreFn hϑ hθ, mul_eq_zero,
    or_iff_right (div_pos hϑ hθ).ne']

/-! ### Universal strict monotonicity, existence, and uniqueness of the 1D `θ`-minimizer -/

/-- For every nonzero power parameter `r ≠ 0` (both `r > 0` and `r < 0`) and `ϑ > 0`, the score
function `thetaScoreFn r η ϑ z` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_thetaScoreFn {r : ℝ} (hr : r ≠ 0) {ϑ : ℝ} (hϑ : 0 < ϑ) (η z : ℝ) :
    StrictMonoOn (thetaScoreFn r η ϑ z) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx
  rw [mem_Ioi] at hx₁ hx₂
  rw [thetaScoreFn_def, thetaScoreFn_def]
  have hpow : r * x₁ ^ r < r * x₂ ^ r := by
    rcases hr.lt_or_gt with hr_neg | hr_pos
    · have hdec : x₂ ^ r < x₁ ^ r := rpow_lt_rpow_of_neg hx₁ hx hr_neg
      exact mul_lt_mul_of_neg_left hdec hr_neg
    · exact mul_lt_mul_of_pos_left (rpow_lt_rpow hx₁.le hx hr_pos) hr_pos
  have hpen : z ^ 2 / (2 * ϑ * x₂) ≤ z ^ 2 / (2 * ϑ * x₁) := by
    apply div_le_div_of_nonneg_left (sq_nonneg z) (by positivity)
    exact mul_le_mul_of_nonneg_left hx.le (by positivity)
  linarith

private lemma exists_deriv_slope_thetaSubObj {r β ϑ z a b : ℝ}
    (hϑ : 0 < ϑ) (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, deriv (thetaSubObj r β ϑ z) c * (b - a) =
      thetaSubObj r β ϑ z b - thetaSubObj r β ϑ z a := by
  have hcont : ContinuousOn (thetaSubObj r β ϑ z) (Icc a b) := fun u hu ↦
    (hasDerivAt_thetaSubObj hϑ (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ u ∈ Ioo a b,
      HasDerivAt (thetaSubObj r β ϑ z) (deriv (thetaSubObj r β ϑ z) u) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans ha hu.1
    rw [deriv_thetaSubObj hϑ hu_pos]
    exact hasDerivAt_thetaSubObj hϑ hu_pos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (thetaSubObj r β ϑ z)
    (deriv (thetaSubObj r β ϑ z)) hab hcont hdiff
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
  exact ⟨c, hc, hslope⟩

private lemma strict_min_of_thetaFirstOrderRes_eq_zero {r β ϑ z θ₀ θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hθ₀ : 0 < θ₀)
    (hres : thetaFirstOrderRes r (focalityParam r β) ϑ z θ₀ = 0)
    (hθ : 0 < θ) (hne : θ ≠ θ₀) :
    thetaSubObj r β ϑ z θ₀ < thetaSubObj r β ϑ z θ := by
  have hscore₀ : thetaScoreFn r (focalityParam r β) ϑ z (θ₀ / ϑ) = 0 :=
    (thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ hθ₀).mp hres
  have hmono := strictMonoOn_thetaScoreFn hr hϑ (focalityParam r β) z
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_slope_thetaSubObj hϑ hθ hlt
    have hc_pos : 0 < c := lt_trans hθ hc.1
    have hc_score : thetaScoreFn r (focalityParam r β) ϑ z (c / ϑ) < 0 := by
      rw [← hscore₀]
      exact hmono (div_pos hc_pos hϑ) (div_pos hθ₀ hϑ) (div_lt_div_of_pos_right hc.2 hϑ)
    have hmul : c * deriv (thetaSubObj r β ϑ z) c < 0 := by
      rwa [theta_mul_deriv_thetaSubObj_eq_thetaScoreFn hϑ hc_pos]
    have hc_deriv : deriv (thetaSubObj r β ϑ z) c < 0 := by nlinarith
    have hneg : thetaSubObj r β ϑ z θ₀ - thetaSubObj r β ϑ z θ < 0 := by
      rw [← hslope]
      exact mul_neg_of_neg_of_pos hc_deriv (sub_pos.mpr hlt)
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_slope_thetaSubObj hϑ hθ₀ hgt
    have hc_pos : 0 < c := lt_trans hθ₀ hc.1
    have hc_score : 0 < thetaScoreFn r (focalityParam r β) ϑ z (c / ϑ) := by
      rw [← hscore₀]
      exact hmono (div_pos hθ₀ hϑ) (div_pos hc_pos hϑ) (div_lt_div_of_pos_right hc.1 hϑ)
    have hmul : 0 < c * deriv (thetaSubObj r β ϑ z) c := by
      rwa [theta_mul_deriv_thetaSubObj_eq_thetaScoreFn hϑ hc_pos]
    have hc_deriv : 0 < deriv (thetaSubObj r β ϑ z) c := by nlinarith
    have hpos : 0 < thetaSubObj r β ϑ z θ - thetaSubObj r β ϑ z θ₀ := by
      rw [← hslope]
      exact mul_pos hc_deriv (sub_pos.mpr hgt)
    linarith

/-- For any `r ≠ 0`, `ϑ > 0`, and `θ > 0`, global minimization of `thetaSubObj` on `(0, ∞)` is
equivalent to the first-order equation `thetaFirstOrderRes = 0`. -/
theorem isMinOn_thetaSubObj_iff_thetaFirstOrderRes_eq_zero {r β ϑ z θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) θ ↔
      thetaFirstOrderRes r (focalityParam r β) ϑ z θ = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (thetaSubObj r β ϑ z) θ := hmin.isLocalMin (isOpen_Ioi.mem_nhds hθ)
    have hd : deriv (thetaSubObj r β ϑ z) θ = 0 := by
      rw [deriv_thetaSubObj hϑ hθ]
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_thetaSubObj hϑ hθ)
    exact (deriv_thetaSubObj_eq_zero_iff hϑ hθ).mp hd
  · intro hres u hu
    by_cases hne : u = θ
    · subst hne
      exact le_rfl
    · exact (strict_min_of_thetaFirstOrderRes_eq_zero hr hϑ hθ hres hu hne).le

/-- Any positive root of `thetaFirstOrderRes = 0` for `r ≠ 0` and `ϑ > 0` is the unique global
minimizer of `thetaSubObj` on `(0, ∞)`. -/
theorem isUniqueMin_of_thetaFirstOrderRes_eq_zero {r β ϑ z θ₀ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hθ₀ : 0 < θ₀)
    (hres : thetaFirstOrderRes r (focalityParam r β) ϑ z θ₀ = 0) :
    IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) θ₀ ∧
      ∀ θ > 0, IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) θ ↔ θ = θ₀ := by
  have hmin₀ : IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) θ₀ :=
    (isMinOn_thetaSubObj_iff_thetaFirstOrderRes_eq_zero hr hϑ hθ₀).mpr hres
  refine ⟨hmin₀, fun θ hθ ↦ ⟨fun hmin ↦ ?_, fun h ↦ h ▸ hmin₀⟩⟩
  by_contra hne
  have hlt := strict_min_of_thetaFirstOrderRes_eq_zero hr hϑ hθ₀ hres hθ hne
  exact not_lt_of_ge (hmin hθ₀) hlt

private lemma exists_pos_thetaScoreFn_eq_zero {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    ∃ x > 0, thetaScoreFn r (focalityParam r β) ϑ z x = 0 := by
  let η := focalityParam r β
  have hr : r ≠ 0 := admissible_ne_zero hrβ
  have hdiv : 0 < η / r := admissible_div_pos hrβ
  let x₀ : ℝ := (η / r) ^ (1 / r)
  have hx₀_pos : 0 < x₀ := rpow_pos_of_pos hdiv (1 / r)
  have hx₀_rpow : r * x₀ ^ r = η := by
    dsimp [x₀]
    rw [← rpow_mul hdiv.le, one_div_mul_cancel hr, rpow_one, mul_div_cancel₀ η hr]
  have hscore_low : thetaScoreFn r η ϑ z x₀ ≤ 0 := by
    rw [thetaScoreFn_def, hx₀_rpow, sub_self, zero_sub]
    have hnonneg : 0 ≤ z ^ 2 / (2 * ϑ * x₀) := by positivity
    linarith
  let c : ℝ := z ^ 2 / (2 * ϑ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hex_high : ∃ x₁, x₀ ≤ x₁ ∧ 0 ≤ thetaScoreFn r η ϑ z x₁ := by
    rcases hrβ with ⟨hr_pos, hη_pos⟩ | ⟨hr_neg, hβ_pos⟩
    · let x₁ : ℝ := max x₀ (((η + c / x₀) / r) ^ (1 / r))
      refine ⟨x₁, le_max_left _ _, ?_⟩
      have hx₀_le : x₀ ≤ x₁ := le_max_left _ _
      have hnum_pos : 0 < (η + c / x₀) / r := by positivity
      have hrhs_le : ((η + c / x₀) / r) ^ (1 / r) ≤ x₁ := le_max_right _ _
      have hrpow_ge : η + c / x₀ ≤ r * x₁ ^ r := by
        have h1 : (((η + c / x₀) / r) ^ (1 / r)) ^ r ≤ x₁ ^ r :=
          rpow_le_rpow (rpow_pos_of_pos hnum_pos _).le hrhs_le hr_pos.le
        rw [← rpow_mul hnum_pos.le, one_div_mul_cancel hr_pos.ne', rpow_one] at h1
        have h2 := (div_le_iff₀ hr_pos).mp h1
        linarith
      have hpen_le : z ^ 2 / (2 * ϑ * x₁) ≤ c / x₀ := by
        have heq : z ^ 2 / (2 * ϑ * x₁) = c / x₁ := by
          dsimp [c]
          rw [div_div]
        rw [heq]
        exact div_le_div_of_nonneg_left hc_nonneg hx₀_pos hx₀_le
      rw [thetaScoreFn_def]
      linarith
    · have hη_neg : η < 0 := focalityParam_neg_of_neg_of_pos hr_neg hβ_pos
      have hneg_η_pos : 0 < -η := neg_pos.mpr hη_neg
      have hdiv2_pos : 0 < η / (2 * r) :=
        div_pos_of_neg_of_neg hη_neg (mul_neg_of_pos_of_neg two_pos hr_neg)
      let a₁ : ℝ := (η / (2 * r)) ^ (1 / r)
      let a₂ : ℝ := (2 * c + 1) / (-η)
      let x₁ : ℝ := max x₀ (max a₁ a₂)
      refine ⟨x₁, le_max_left _ _, ?_⟩
      have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hx₀_pos (le_max_left _ _)
      have ha₁_pos : 0 < a₁ := rpow_pos_of_pos hdiv2_pos (1 / r)
      have ha₁_le : a₁ ≤ x₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      have ha₂_le : a₂ ≤ x₁ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hrpow_ge : η / 2 ≤ r * x₁ ^ r := by
        have hdec : x₁ ^ r ≤ a₁ ^ r := by
          rcases ha₁_le.eq_or_lt with heq | hlt
          · rw [heq]
          · exact (rpow_lt_rpow_of_neg ha₁_pos hlt hr_neg).le
        have ha₁_rpow : a₁ ^ r = η / (2 * r) := by
          dsimp [a₁]
          rw [← rpow_mul hdiv2_pos.le, one_div_mul_cancel hr_neg.ne, rpow_one]
        rw [ha₁_rpow] at hdec
        have hmul := mul_le_mul_of_nonpos_left hdec hr_neg.le
        have hsimp : r * (η / (2 * r)) = η / 2 := by
          field_simp [hr_neg.ne]
        linarith
      have hpen_le : z ^ 2 / (2 * ϑ * x₁) ≤ -η / 2 := by
        have heq : z ^ 2 / (2 * ϑ * x₁) = c / x₁ := by
          dsimp [c]
          rw [div_div]
        rw [heq, div_le_iff₀ hx₁_pos]
        have hmul : a₂ * (-η / 2) ≤ x₁ * (-η / 2) :=
          mul_le_mul_of_nonneg_right ha₂_le (by positivity)
        have ha₂_eq : a₂ * (-η / 2) = c + 1 / 2 := by
          dsimp [a₂]
          field_simp [hη_neg.ne]
        linarith
      rw [thetaScoreFn_def]
      linarith
  obtain ⟨x₁, hx₀_le, hscore_high⟩ := hex_high
  have hcont : ContinuousOn (thetaScoreFn r η ϑ z) (Icc x₀ x₁) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx.1
    have hc1 : ContinuousAt (fun t : ℝ ↦ r * t ^ r - η) x :=
      ((continuousAt_id.rpow_const (Or.inl hx_pos.ne')).const_mul r).sub continuousAt_const
    have hc2 : ContinuousAt (fun t : ℝ ↦ z ^ 2 / (2 * ϑ * t)) x :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
    exact (hc1.sub hc2).continuousWithinAt
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hx₀_le hcont ⟨hscore_low, hscore_high⟩
  exact ⟨x, lt_of_lt_of_le hx₀_pos hx_mem.1, hx_eq⟩

/-- In the admissible generalized-gamma regime `(0 < r ∧ 0 < η) ∨ (r < 0 ∧ 0 < β)` with `ϑ > 0`,
there exists a unique `θ > 0` solving the first-order optimality equation `thetaFirstOrderRes = 0`.
-/
theorem existsUnique_thetaFirstOrderRes_eq_zero {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    ∃! θ, 0 < θ ∧ thetaFirstOrderRes r (focalityParam r β) ϑ z θ = 0 := by
  have hr : r ≠ 0 := admissible_ne_zero hrβ
  obtain ⟨x, hx_pos, hx_zero⟩ := exists_pos_thetaScoreFn_eq_zero hrβ hϑ z
  refine ⟨ϑ * x, ⟨mul_pos hϑ hx_pos, ?_⟩, ?_⟩
  · rw [thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ (mul_pos hϑ hx_pos),
      mul_div_cancel_left₀ x hϑ.ne']
    exact hx_zero
  · rintro θ ⟨hθ_pos, hθ_zero⟩
    have hscore : thetaScoreFn r (focalityParam r β) ϑ z (θ / ϑ) = 0 :=
      (thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ hθ_pos).mp hθ_zero
    have hinj := (strictMonoOn_thetaScoreFn hr hϑ (focalityParam r β) z).injOn
    have heq : θ / ϑ = x := hinj (div_pos hθ_pos hϑ) hx_pos (hscore.trans hx_zero.symm)
    rw [← heq, mul_div_cancel₀ θ hϑ.ne']

/-- Universal existence and uniqueness of the positive global minimizer of `thetaSubObj` on
`(0, ∞)` across both `r > 0` with `η > 0` and `r < 0` with `β > 0`. -/
theorem existsUnique_thetaSubObj_minimizer {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    ∃! θ, 0 < θ ∧ IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) θ := by
  have hr : r ≠ 0 := admissible_ne_zero hrβ
  obtain ⟨θ₀, ⟨hθ₀_pos, hθ₀_res⟩, huniq⟩ := existsUnique_thetaFirstOrderRes_eq_zero hrβ hϑ z
  refine ⟨θ₀, ⟨hθ₀_pos,
    (isMinOn_thetaSubObj_iff_thetaFirstOrderRes_eq_zero hr hϑ hθ₀_pos).mpr hθ₀_res⟩, ?_⟩
  rintro θ ⟨hθ_pos, hθ_min⟩
  exact huniq θ ⟨hθ_pos,
    (isMinOn_thetaSubObj_iff_thetaFirstOrderRes_eq_zero hr hϑ hθ_pos).mp hθ_min⟩

/-- The unique positive minimizer of `thetaSubObj r β ϑ z` on `(0, ∞)` in the admissible
generalized-gamma regime, totalized to `0` outside that parameter range. -/
def thetaUpdateSol (r β ϑ z : ℝ) : ℝ := by
  classical
  exact if h : ((0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) ∧ 0 < ϑ then
    (existsUnique_thetaSubObj_minimizer h.1 h.2 z).choose
  else 0

/-- Joint specification of `thetaUpdateSol`: positivity, global minimization on `(0, ∞)`, and
satisfaction of the first-order residual equation. -/
theorem thetaUpdateSol_spec {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    0 < thetaUpdateSol r β ϑ z ∧
      IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) (thetaUpdateSol r β ϑ z) ∧
      thetaFirstOrderRes r (focalityParam r β) ϑ z (thetaUpdateSol r β ϑ z) = 0 := by
  have hcond : ((0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) ∧ 0 < ϑ := ⟨hrβ, hϑ⟩
  have hspec : 0 < thetaUpdateSol r β ϑ z ∧
      IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) (thetaUpdateSol r β ϑ z) := by
    classical
    simpa only [thetaUpdateSol, hcond, and_self, ↓reduceDIte] using
      (existsUnique_thetaSubObj_minimizer hrβ hϑ z).choose_spec.1
  exact ⟨hspec.1, hspec.2,
    (isMinOn_thetaSubObj_iff_thetaFirstOrderRes_eq_zero
      (admissible_ne_zero hrβ) hϑ hspec.1).mp hspec.2⟩

/-- `thetaUpdateSol` is strictly positive in the admissible regime. -/
theorem thetaUpdateSol_pos {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    0 < thetaUpdateSol r β ϑ z :=
  (thetaUpdateSol_spec hrβ hϑ z).1

/-- `thetaUpdateSol` globally minimizes `thetaSubObj` over `(0, ∞)`. -/
theorem thetaUpdateSol_isMin {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    IsMinOn (thetaSubObj r β ϑ z) (Ioi 0) (thetaUpdateSol r β ϑ z) :=
  (thetaUpdateSol_spec hrβ hϑ z).2.1

/-- `thetaUpdateSol` solves the first-order residual equation `thetaFirstOrderRes = 0`. -/
theorem thetaFirstOrderRes_thetaUpdateSol {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaFirstOrderRes r (focalityParam r β) ϑ z (thetaUpdateSol r β ϑ z) = 0 :=
  (thetaUpdateSol_spec hrβ hϑ z).2.2

/-- `thetaUpdateSol / ϑ` is the unique positive zero of `thetaScoreFn`. -/
theorem thetaScoreFn_thetaUpdateSol {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaScoreFn r (focalityParam r β) ϑ z (thetaUpdateSol r β ϑ z / ϑ) = 0 :=
  (thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ (thetaUpdateSol_pos hrβ hϑ z)).mp
    (thetaFirstOrderRes_thetaUpdateSol hrβ hϑ z)

/-- Uniqueness characterization of `thetaUpdateSol` via the first-order optimality equation. -/
theorem thetaUpdateSol_eq_of_firstOrder {r β ϑ z θ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ)
    (hθ : 0 < θ) (hres : thetaFirstOrderRes r (focalityParam r β) ϑ z θ = 0) :
    thetaUpdateSol r β ϑ z = θ := by
  have huniq := (isUniqueMin_of_thetaFirstOrderRes_eq_zero (admissible_ne_zero hrβ) hϑ hθ hres).2
  exact (huniq (thetaUpdateSol r β ϑ z) (thetaUpdateSol_pos hrβ hϑ z)).mp
    (thetaUpdateSol_isMin hrβ hϑ z)

/-- For `θ > 0`, `θ = thetaUpdateSol r β ϑ z` if and only if `thetaFirstOrderRes = 0`. -/
theorem eq_thetaUpdateSol_iff_firstOrder {r β ϑ z θ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    θ = thetaUpdateSol r β ϑ z ↔ thetaFirstOrderRes r (focalityParam r β) ϑ z θ = 0 :=
  ⟨fun h ↦ h ▸ thetaFirstOrderRes_thetaUpdateSol hrβ hϑ z,
    fun h ↦ (thetaUpdateSol_eq_of_firstOrder hrβ hϑ hθ h).symm⟩

@[simp, grind =]
theorem thetaUpdateSol_neg (r β ϑ z : ℝ) :
    thetaUpdateSol r β ϑ (-z) = thetaUpdateSol r β ϑ z := by
  classical
  by_cases h : ((0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) ∧ 0 < ϑ
  · apply thetaUpdateSol_eq_of_firstOrder h.1 h.2 (thetaUpdateSol_pos h.1 h.2 z)
    rw [thetaFirstOrderRes_neg_z]
    exact thetaFirstOrderRes_thetaUpdateSol h.1 h.2 z
  · simp only [thetaUpdateSol, h, ↓reduceDIte]

@[simp, grind =]
theorem thetaUpdateSol_abs (r β ϑ z : ℝ) :
    thetaUpdateSol r β ϑ |z| = thetaUpdateSol r β ϑ z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg hz, thetaUpdateSol_neg]

/-- Monotonicity of the variance update with respect to the increment magnitude `|z|`. -/
theorem thetaUpdateSol_mono_abs {r β ϑ z₁ z₂ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ)
    (hz : |z₁| ≤ |z₂|) :
    thetaUpdateSol r β ϑ z₁ ≤ thetaUpdateSol r β ϑ z₂ := by
  let θ₁ := thetaUpdateSol r β ϑ z₁
  let θ₂ := thetaUpdateSol r β ϑ z₂
  have hθ₁ : 0 < θ₁ := thetaUpdateSol_pos hrβ hϑ z₁
  have hθ₂ : 0 < θ₂ := thetaUpdateSol_pos hrβ hϑ z₂
  have hx₁ : 0 < θ₁ / ϑ := div_pos hθ₁ hϑ
  have hx₂ : 0 < θ₂ / ϑ := div_pos hθ₂ hϑ
  have hs₁ : thetaScoreFn r (focalityParam r β) ϑ z₁ (θ₁ / ϑ) = 0 :=
    thetaScoreFn_thetaUpdateSol hrβ hϑ z₁
  have hs₂ : thetaScoreFn r (focalityParam r β) ϑ z₂ (θ₂ / ϑ) = 0 :=
    thetaScoreFn_thetaUpdateSol hrβ hϑ z₂
  have hsq : z₁ ^ 2 ≤ z₂ ^ 2 := sq_le_sq.mpr hz
  have hpen : z₁ ^ 2 / (2 * ϑ * (θ₁ / ϑ)) ≤ z₂ ^ 2 / (2 * ϑ * (θ₁ / ϑ)) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have hle_score : thetaScoreFn r (focalityParam r β) ϑ z₂ (θ₁ / ϑ) ≤
      thetaScoreFn r (focalityParam r β) ϑ z₂ (θ₂ / ϑ) := by
    rw [hs₂, ← hs₁, thetaScoreFn_def, thetaScoreFn_def]
    linarith
  have hx_le : θ₁ / ϑ ≤ θ₂ / ϑ :=
    ((strictMonoOn_thetaScoreFn (admissible_ne_zero hrβ) hϑ
      (focalityParam r β) z₂).le_iff_le hx₁ hx₂).mp hle_score
  exact (div_le_div_iff_of_pos_right hϑ).mp hx_le

/-- At zero increment `z = 0`, `thetaBaseline` solves the first-order optimality equation. -/
theorem thetaFirstOrderRes_zero_thetaBaseline {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) :
    thetaFirstOrderRes r (focalityParam r β) ϑ 0 (thetaBaseline r β ϑ) = 0 := by
  have hr : r ≠ 0 := admissible_ne_zero hrβ
  have hdiv : 0 < focalityParam r β / r := admissible_div_pos hrβ
  rw [thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ (thetaBaseline_pos hrβ hϑ),
    thetaBaseline_def, mul_div_cancel_left₀ _ hϑ.ne', thetaScoreFn_def,
    ← rpow_mul hdiv.le, one_div_mul_cancel hr, rpow_one, mul_div_cancel₀ _ hr]
  simp

/-- At zero increment `z = 0`, `thetaBaseline` is the unique positive global minimizer of
`thetaSubObj` on `(0, ∞)`. -/
theorem isUniqueMin_thetaSubObj_zero_thetaBaseline {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) :
    IsMinOn (thetaSubObj r β ϑ 0) (Ioi 0) (thetaBaseline r β ϑ) ∧
      ∀ θ > 0, IsMinOn (thetaSubObj r β ϑ 0) (Ioi 0) θ ↔ θ = thetaBaseline r β ϑ :=
  isUniqueMin_of_thetaFirstOrderRes_eq_zero (admissible_ne_zero hrβ) hϑ
    (thetaBaseline_pos hrβ hϑ) (thetaFirstOrderRes_zero_thetaBaseline hrβ hϑ)

/-- At `z = 0`, the variance update coincides with the baseline variance `thetaBaseline`. -/
theorem thetaUpdateSol_zero_eq_baseline {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) :
    thetaUpdateSol r β ϑ 0 = thetaBaseline r β ϑ :=
  thetaUpdateSol_eq_of_firstOrder hrβ hϑ (thetaBaseline_pos hrβ hϑ)
    (thetaFirstOrderRes_zero_thetaBaseline hrβ hϑ)

/-- For every increment `z`, the updated variance is bounded below by `thetaBaseline`. -/
theorem thetaBaseline_le_thetaUpdateSol {r β ϑ : ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β)) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaBaseline r β ϑ ≤ thetaUpdateSol r β ϑ z := by
  rw [← thetaUpdateSol_zero_eq_baseline hrβ hϑ]
  exact thetaUpdateSol_mono_abs hrβ hϑ (by simp)

/-! ### Closed-form solutions for `r = 1`, `r = -1`, and cubic equation for `r = 1 / 2` -/

/-- Closed-form one-dimensional `θ`-update for the gamma hyperprior (`r = 1`). -/
def thetaUpdateGamma (β ϑ z : ℝ) : ℝ :=
  (ϑ / 2) * (focalityParam 1 β + Real.sqrt (focalityParam 1 β ^ 2 + 2 * z ^ 2 / ϑ))

theorem thetaUpdateGamma_def (β ϑ z : ℝ) :
    thetaUpdateGamma β ϑ z =
      (ϑ / 2) * (focalityParam 1 β + Real.sqrt (focalityParam 1 β ^ 2 + 2 * z ^ 2 / ϑ)) := by
  rfl

/-- Positivity of the closed-form gamma variance update when `3 / 2 < β` and `0 < ϑ`. -/
theorem thetaUpdateGamma_pos {β ϑ : ℝ} (hβ : 3 / 2 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    0 < thetaUpdateGamma β ϑ z := by
  rw [thetaUpdateGamma_def]
  have hη : 0 < focalityParam 1 β := by
    rw [focalityParam_one]
    linarith
  have hsqrt : 0 ≤ Real.sqrt (focalityParam 1 β ^ 2 + 2 * z ^ 2 / ϑ) := Real.sqrt_nonneg _
  exact mul_pos (by positivity) (by linarith)

/-- `thetaUpdateGamma` satisfies the first-order residual equation for `r = 1`. -/
theorem thetaFirstOrderRes_thetaUpdateGamma {β ϑ : ℝ} (hβ : 3 / 2 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaFirstOrderRes 1 (focalityParam 1 β) ϑ z (thetaUpdateGamma β ϑ z) = 0 := by
  have hpos : 0 < thetaUpdateGamma β ϑ z := thetaUpdateGamma_pos hβ hϑ z
  rw [thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ hpos, thetaScoreFn_def, rpow_one, one_mul]
  let η := focalityParam 1 β
  let s := Real.sqrt (η ^ 2 + 2 * z ^ 2 / ϑ)
  let x := thetaUpdateGamma β ϑ z / ϑ
  have hx_pos : 0 < x := div_pos hpos hϑ
  have hx_eq : 2 * x = η + s := by
    dsimp [x, η, s]
    rw [thetaUpdateGamma_def]
    field_simp [hϑ.ne']
  have hs_sq : s ^ 2 = η ^ 2 + 2 * z ^ 2 / ϑ :=
    Real.sq_sqrt (by positivity)
  have hquad : 2 * ϑ * x * (x - η) = z ^ 2 := by
    have h1 : (2 * x - η) ^ 2 = η ^ 2 + 2 * z ^ 2 / ϑ := by
      have hsub : 2 * x - η = s := by linarith
      rw [hsub, hs_sq]
    have h2 : 2 * x * (x - η) = z ^ 2 / ϑ := by
      calc
        2 * x * (x - η) = ((2 * x - η) ^ 2 - η ^ 2) / 2 := by ring
        _ = (η ^ 2 + 2 * z ^ 2 / ϑ - η ^ 2) / 2 := by rw [h1]
        _ = z ^ 2 / ϑ := by ring
    calc
      2 * ϑ * x * (x - η) = ϑ * (2 * x * (x - η)) := by ring
      _ = ϑ * (z ^ 2 / ϑ) := by rw [h2]
      _ = z ^ 2 := mul_div_cancel₀ _ hϑ.ne'
  have hdenom : 2 * ϑ * x ≠ 0 := by positivity
  rw [sub_eq_zero, eq_div_iff hdenom]
  linarith

/-- `thetaUpdateGamma` is the unique positive global minimizer of `thetaSubObj 1 β ϑ z` on
`(0, ∞)` when `3 / 2 < β` and `0 < ϑ`. -/
theorem isUniqueMin_thetaUpdateGamma {β ϑ : ℝ} (hβ : 3 / 2 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    IsMinOn (thetaSubObj 1 β ϑ z) (Ioi 0) (thetaUpdateGamma β ϑ z) ∧
      ∀ θ > 0, IsMinOn (thetaSubObj 1 β ϑ z) (Ioi 0) θ ↔ θ = thetaUpdateGamma β ϑ z :=
  isUniqueMin_of_thetaFirstOrderRes_eq_zero one_ne_zero hϑ
    (thetaUpdateGamma_pos hβ hϑ z) (thetaFirstOrderRes_thetaUpdateGamma hβ hϑ z)

/-- For `r = 1`, `3 / 2 < β`, and `0 < ϑ`, `thetaUpdateSol` equals the closed-form quadratic
formula `thetaUpdateGamma`. -/
theorem thetaUpdateSol_one_eq_thetaUpdateGamma {β ϑ : ℝ} (hβ : 3 / 2 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaUpdateSol 1 β ϑ z = thetaUpdateGamma β ϑ z := by
  have hrβ : (0 < (1 : ℝ) ∧ 0 < focalityParam 1 β) ∨ ((1 : ℝ) < 0 ∧ 0 < β) :=
    Or.inl ⟨zero_lt_one, by rw [focalityParam_one]; linarith⟩
  exact thetaUpdateSol_eq_of_firstOrder hrβ hϑ (thetaUpdateGamma_pos hβ hϑ z)
    (thetaFirstOrderRes_thetaUpdateGamma hβ hϑ z)

/-- Closed-form one-dimensional `θ`-update for the inverse-gamma hyperprior (`r = -1`). -/
def thetaUpdateInvGamma (β ϑ z : ℝ) : ℝ :=
  (ϑ + z ^ 2 / 2) / (β + 3 / 2)

theorem thetaUpdateInvGamma_def (β ϑ z : ℝ) :
    thetaUpdateInvGamma β ϑ z = (ϑ + z ^ 2 / 2) / (β + 3 / 2) := by
  rfl

@[simp, grind =]
theorem thetaUpdateGamma_neg (β ϑ z : ℝ) :
    thetaUpdateGamma β ϑ (-z) = thetaUpdateGamma β ϑ z := by
  simp [thetaUpdateGamma]

@[simp, grind =]
theorem thetaUpdateInvGamma_neg (β ϑ z : ℝ) :
    thetaUpdateInvGamma β ϑ (-z) = thetaUpdateInvGamma β ϑ z := by
  simp [thetaUpdateInvGamma]

@[simp, grind =]
theorem thetaUpdateInvGamma_zero (β ϑ : ℝ) :
    thetaUpdateInvGamma β ϑ 0 = ϑ / (β + 3 / 2) := by
  simp [thetaUpdateInvGamma]

/-- Positivity of the closed-form inverse-gamma variance update when `0 < β` and `0 < ϑ`. -/
theorem thetaUpdateInvGamma_pos {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    0 < thetaUpdateInvGamma β ϑ z := by
  rw [thetaUpdateInvGamma_def]
  positivity

/-- `thetaUpdateInvGamma` satisfies the first-order residual equation for `r = -1`. -/
theorem thetaFirstOrderRes_thetaUpdateInvGamma {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaFirstOrderRes (-1) (focalityParam (-1) β) ϑ z (thetaUpdateInvGamma β ϑ z) = 0 := by
  have hpos : 0 < thetaUpdateInvGamma β ϑ z := thetaUpdateInvGamma_pos hβ hϑ z
  rw [thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ hpos, thetaScoreFn_def,
    rpow_neg_one, focalityParam_neg_one, thetaUpdateInvGamma_def]
  have hβ_ne : β + 3 / 2 ≠ 0 := by positivity
  have hnum_ne : ϑ + z ^ 2 / 2 ≠ 0 := by positivity
  have hϑ_ne : ϑ ≠ 0 := hϑ.ne'
  field_simp [hβ_ne, hnum_ne, hϑ_ne]
  ring

/-- `thetaUpdateInvGamma` is the unique positive global minimizer of `thetaSubObj (-1) β ϑ z` on
`(0, ∞)` when `0 < β` and `0 < ϑ`. -/
theorem isUniqueMin_thetaUpdateInvGamma {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    IsMinOn (thetaSubObj (-1) β ϑ z) (Ioi 0) (thetaUpdateInvGamma β ϑ z) ∧
      ∀ θ > 0, IsMinOn (thetaSubObj (-1) β ϑ z) (Ioi 0) θ ↔ θ = thetaUpdateInvGamma β ϑ z :=
  isUniqueMin_of_thetaFirstOrderRes_eq_zero (by norm_num) hϑ
    (thetaUpdateInvGamma_pos hβ hϑ z) (thetaFirstOrderRes_thetaUpdateInvGamma hβ hϑ z)

/-- For `r = -1`, `0 < β`, and `0 < ϑ`, `thetaUpdateSol` equals the closed-form inverse-gamma
formula `thetaUpdateInvGamma`. -/
theorem thetaUpdateSol_neg_one_eq_thetaUpdateInvGamma {β ϑ : ℝ}
    (hβ : 0 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    thetaUpdateSol (-1) β ϑ z = thetaUpdateInvGamma β ϑ z := by
  have hrβ : (0 < (-1 : ℝ) ∧ 0 < focalityParam (-1) β) ∨ ((-1 : ℝ) < 0 ∧ 0 < β) :=
    Or.inr ⟨by norm_num, hβ⟩
  exact thetaUpdateSol_eq_of_firstOrder hrβ hϑ (thetaUpdateInvGamma_pos hβ hϑ z)
    (thetaFirstOrderRes_thetaUpdateInvGamma hβ hϑ z)

private lemma half_cubic_eq_mul_thetaScoreFn {β ϑ u : ℝ} (hu : 0 < u) (z : ℝ) :
    u ^ 3 - 2 * focalityParam (1 / 2) β * u ^ 2 - z ^ 2 / ϑ =
      2 * u ^ 2 * thetaScoreFn (1 / 2) (focalityParam (1 / 2) β) ϑ z (u ^ 2) := by
  rw [thetaScoreFn_def]
  have hrpow : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
    have hnat : (u ^ 2 : ℝ) = u ^ (2 : ℝ) := (rpow_natCast u 2).symm
    rw [hnat, ← rpow_mul hu.le]
    norm_num
  rw [hrpow]
  have hu_ne : u ≠ 0 := hu.ne'
  by_cases hϑ : ϑ = 0
  · subst hϑ
    simp only [div_zero, sub_zero]
    ring
  · field_simp [hu_ne, hϑ]

/-- For the generalized-gamma hyperprior with `r = 1 / 2`, `3 < β`, and `0 < ϑ`, setting
`u = Real.sqrt (thetaUpdateSol (1 / 2) β ϑ z / ϑ)` gives the unique positive root of the cubic
`u ^ 3 - 2 * focalityParam (1 / 2) β * u ^ 2 - z ^ 2 / ϑ = 0` (whose shifted variable
`w = u - (2 / 3) * focalityParam (1 / 2) β` satisfies the depressed cubic
`w ^ 3 - (4 / 3) * η ^ 2 * w - ((16 / 27) * η ^ 3 + z ^ 2 / ϑ) = 0`). -/
theorem sqrt_thetaUpdateSol_half_cubic {β ϑ : ℝ} (hβ : 3 < β) (hϑ : 0 < ϑ) (z : ℝ) :
    let η := focalityParam (1 / 2) β
    let u := Real.sqrt (thetaUpdateSol (1 / 2) β ϑ z / ϑ)
    let w := u - (2 / 3) * η
    0 < u ∧ u ^ 3 - 2 * η * u ^ 2 - z ^ 2 / ϑ = 0 ∧
      w ^ 3 - (4 / 3) * η ^ 2 * w - ((16 / 27) * η ^ 3 + z ^ 2 / ϑ) = 0 ∧
      ∀ v > 0, v ^ 3 - 2 * η * v ^ 2 - z ^ 2 / ϑ = 0 ↔ v = u := by
  have hrβ : (0 < (1 / 2 : ℝ) ∧ 0 < focalityParam (1 / 2) β) ∨ ((1 / 2 : ℝ) < 0 ∧ 0 < β) :=
    Or.inl ⟨by norm_num, by rw [focalityParam_half]; linarith⟩
  have hsol_pos : 0 < thetaUpdateSol (1 / 2) β ϑ z := thetaUpdateSol_pos hrβ hϑ z
  have hdiv_pos : 0 < thetaUpdateSol (1 / 2) β ϑ z / ϑ := div_pos hsol_pos hϑ
  intro η u w
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hdiv_pos
  have hu_sq : u ^ 2 = thetaUpdateSol (1 / 2) β ϑ z / ϑ := Real.sq_sqrt hdiv_pos.le
  have hu_cubic : u ^ 3 - 2 * η * u ^ 2 - z ^ 2 / ϑ = 0 := by
    dsimp [η]
    rw [half_cubic_eq_mul_thetaScoreFn hu_pos z, hu_sq, thetaScoreFn_thetaUpdateSol hrβ hϑ z,
      mul_zero]
  have hw_dep : w ^ 3 - (4 / 3) * η ^ 2 * w - ((16 / 27) * η ^ 3 + z ^ 2 / ϑ) = 0 := by
    calc
      w ^ 3 - (4 / 3) * η ^ 2 * w - ((16 / 27) * η ^ 3 + z ^ 2 / ϑ)
        = u ^ 3 - 2 * η * u ^ 2 - z ^ 2 / ϑ := by
          dsimp [w]
          ring
      _ = 0 := hu_cubic
  refine ⟨hu_pos, hu_cubic, hw_dep, fun v hv ↦ ⟨fun hv_zero ↦ ?_, fun hv_eq ↦ hv_eq ▸ hu_cubic⟩⟩
  dsimp [η] at hv_zero
  rw [half_cubic_eq_mul_thetaScoreFn hv z, mul_eq_zero] at hv_zero
  have hv_score : thetaScoreFn (1 / 2) (focalityParam (1 / 2) β) ϑ z (v ^ 2) = 0 :=
    hv_zero.resolve_left (by positivity)
  have hv_res : thetaFirstOrderRes (1 / 2) (focalityParam (1 / 2) β) ϑ z (ϑ * v ^ 2) = 0 := by
    rw [thetaFirstOrderRes_eq_zero_iff_thetaScoreFn hϑ (by positivity),
      mul_div_cancel_left₀ _ hϑ.ne']
    exact hv_score
  have hv_sol : ϑ * v ^ 2 = thetaUpdateSol (1 / 2) β ϑ z :=
    (thetaUpdateSol_eq_of_firstOrder hrβ hϑ (by positivity) hv_res).symm
  have hv_sq : v ^ 2 = thetaUpdateSol (1 / 2) β ϑ z / ϑ := by
    rw [← hv_sol, mul_div_cancel_left₀ _ hϑ.ne']
  calc
    v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv.le).symm
    _ = u := by rw [hv_sq]

/-! ### Marginal mean, hybrid consistency, and closed-form Phase II parameters -/

/-- Exact marginal expected value of a generalized-gamma random variable with shape `β > 0`,
nonzero power parameter `r ≠ 0`, and scale `ϑ > 0` whenever `0 < β + 1 / r`. -/
theorem integral_id_generalizedGammaMeasure_eq {β r ϑ : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : 0 < ϑ) (hm : 0 < β + 1 / r) :
    ∫ x, x ∂generalizedGammaMeasure β r ϑ = ϑ * (Real.Gamma (β + 1 / r) / Real.Gamma β) := by
  have hm' : 0 < β + r⁻¹ := by simpa only [one_div] using hm
  rw [integral_id_generalizedGammaMeasure hβ hr hϑ hm', one_div, mul_div_assoc]

/-- The two-equation hybrid-IAS hyperprior consistency relation matching both the zero-increment
baseline variance and the marginal expected value of `θ_j` across `(r₁, β₁, ϑ₁)` and
`(r₂, β₂, ϑ₂)`. -/
def SatisfiesHybridConsistency (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) : Prop :=
  thetaBaseline r₁ β₁ ϑ₁ = thetaBaseline r₂ β₂ ϑ₂ ∧
    ϑ₁ * (Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁) =
      ϑ₂ * (Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂)

theorem satisfiesHybridConsistency_def (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) :
    SatisfiesHybridConsistency r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔
      thetaBaseline r₁ β₁ ϑ₁ = thetaBaseline r₂ β₂ ϑ₂ ∧
        ϑ₁ * (Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁) =
          ϑ₂ * (Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂) := by
  rfl

/-- Measure-theoretic interpretation of `SatisfiesHybridConsistency`: on the integrable-mean
domain, the second condition is exactly equality of the `generalizedGammaMeasure` expectations. -/
theorem satisfiesHybridConsistency_iff_baseline_and_mean {r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ}
    (hβ₁ : 0 < β₁) (hr₁ : r₁ ≠ 0) (hϑ₁ : 0 < ϑ₁) (hm₁ : 0 < β₁ + 1 / r₁)
    (hβ₂ : 0 < β₂) (hr₂ : r₂ ≠ 0) (hϑ₂ : 0 < ϑ₂) (hm₂ : 0 < β₂ + 1 / r₂) :
    SatisfiesHybridConsistency r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔
      thetaBaseline r₁ β₁ ϑ₁ = thetaBaseline r₂ β₂ ϑ₂ ∧
        ∫ x, x ∂generalizedGammaMeasure β₁ r₁ ϑ₁ = ∫ x, x ∂generalizedGammaMeasure β₂ r₂ ϑ₂ := by
  rw [satisfiesHybridConsistency_def, integral_id_generalizedGammaMeasure_eq hβ₁ hr₁ hϑ₁ hm₁,
    integral_id_generalizedGammaMeasure_eq hβ₂ hr₂ hϑ₂ hm₂]

/-- Scale-invariant ratio `(η / r) ^ (1 / r) * Γ(β) / Γ(β + 1 / r)` of the baseline variance to
the marginal expected value of a generalized-gamma hyperprior. -/
def ratioBaselineToMean (r β : ℝ) : ℝ :=
  (focalityParam r β / r) ^ (1 / r) * Real.Gamma β / Real.Gamma (β + 1 / r)

theorem ratioBaselineToMean_def (r β : ℝ) :
    ratioBaselineToMean r β =
      (focalityParam r β / r) ^ (1 / r) * Real.Gamma β / Real.Gamma (β + 1 / r) := by
  rfl

/-- Decoupling of `SatisfiesHybridConsistency` into a scale-free equation
`ratioBaselineToMean r₁ β₁ = ratioBaselineToMean r₂ β₂` for `β₂` and an explicit formula for
`ϑ₂`. -/
theorem satisfiesHybridConsistency_iff_ratio {r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ}
    (hβ₁ : 0 < β₁) (hm₁ : 0 < β₁ + 1 / r₁) (hϑ₁ : 0 < ϑ₁)
    (hβ₂ : 0 < β₂) (hm₂ : 0 < β₂ + 1 / r₂) :
    SatisfiesHybridConsistency r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔
      ratioBaselineToMean r₁ β₁ = ratioBaselineToMean r₂ β₂ ∧
        ϑ₂ = ϑ₁ * (Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁) /
          (Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂) := by
  rw [satisfiesHybridConsistency_def, thetaBaseline_def, thetaBaseline_def,
    ratioBaselineToMean_def, ratioBaselineToMean_def]
  have hΓ₁ : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁).ne'
  have hΓm₁ : Real.Gamma (β₁ + 1 / r₁) ≠ 0 := (Real.Gamma_pos_of_pos hm₁).ne'
  have hΓ₂ : Real.Gamma β₂ ≠ 0 := (Real.Gamma_pos_of_pos hβ₂).ne'
  have hΓm₂ : Real.Gamma (β₂ + 1 / r₂) ≠ 0 := (Real.Gamma_pos_of_pos hm₂).ne'
  have hϑ₁_ne : ϑ₁ ≠ 0 := hϑ₁.ne'
  let M₁ := Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁
  let M₂ := Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂
  have hM₁_ne : M₁ ≠ 0 := div_ne_zero hΓm₁ hΓ₁
  have hM₂_ne : M₂ ≠ 0 := div_ne_zero hΓm₂ hΓ₂
  change (ϑ₁ * (focalityParam r₁ β₁ / r₁) ^ (1 / r₁) =
      ϑ₂ * (focalityParam r₂ β₂ / r₂) ^ (1 / r₂) ∧ ϑ₁ * M₁ = ϑ₂ * M₂) ↔
    ((focalityParam r₁ β₁ / r₁) ^ (1 / r₁) * Real.Gamma β₁ / Real.Gamma (β₁ + 1 / r₁) =
        (focalityParam r₂ β₂ / r₂) ^ (1 / r₂) * Real.Gamma β₂ / Real.Gamma (β₂ + 1 / r₂) ∧
      ϑ₂ = ϑ₁ * M₁ / M₂)
  have hB₁ : (focalityParam r₁ β₁ / r₁) ^ (1 / r₁) * Real.Gamma β₁ / Real.Gamma (β₁ + 1 / r₁) =
      (focalityParam r₁ β₁ / r₁) ^ (1 / r₁) / M₁ := by
    dsimp [M₁]
    field_simp [hΓ₁, hΓm₁]
  have hB₂ : (focalityParam r₂ β₂ / r₂) ^ (1 / r₂) * Real.Gamma β₂ / Real.Gamma (β₂ + 1 / r₂) =
      (focalityParam r₂ β₂ / r₂) ^ (1 / r₂) / M₂ := by
    dsimp [M₂]
    field_simp [hΓ₂, hΓm₂]
  rw [hB₁, hB₂]
  constructor
  · rintro ⟨hbase, hmean⟩
    have hϑ₂ : ϑ₂ = ϑ₁ * M₁ / M₂ := by
      rw [hmean, mul_div_cancel_right₀ _ hM₂_ne]
    refine ⟨?_, hϑ₂⟩
    rw [hϑ₂] at hbase
    field_simp [hϑ₁_ne, hM₁_ne, hM₂_ne] at hbase ⊢
    linarith
  · rintro ⟨hratio, hϑ₂⟩
    rw [hϑ₂]
    refine ⟨?_, (div_mul_cancel₀ _ hM₂_ne).symm⟩
    field_simp [hϑ₁_ne, hM₁_ne, hM₂_ne] at hratio ⊢
    linarith

/-- Closed-form baseline-to-mean ratio for the gamma hyperprior (`r = 1`). -/
theorem ratioBaselineToMean_one {β : ℝ} (hβ : 0 < β) :
    ratioBaselineToMean 1 β = (β - 3 / 2) / β := by
  rw [ratioBaselineToMean_def, focalityParam_one, div_one, one_div_one, rpow_one,
    Real.Gamma_add_one hβ.ne']
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp [hβ.ne', hΓ]

/-- Closed-form baseline-to-mean ratio for the generalized-gamma hyperprior with `r = 1 / 2`. -/
theorem ratioBaselineToMean_half {β : ℝ} (hβ : 0 < β) :
    ratioBaselineToMean (1 / 2) β = (β - 3) ^ 2 / (β * (β + 1)) := by
  rw [ratioBaselineToMean_def, focalityParam_half]
  have hdiv : (β / 2 - 3 / 2) / (1 / 2 : ℝ) = β - 3 := by ring
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have hshift : β + 2 = (β + 1) + 1 := by ring
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [hdiv, hexp, rpow_two, hshift, Real.Gamma_add_one hβ1, Real.Gamma_add_one hβ.ne']
  field_simp [hβ.ne', hβ1, hΓ]

/-- Closed-form baseline-to-mean ratio for the inverse-gamma hyperprior (`r = -1`) when `1 < β`. -/
theorem ratioBaselineToMean_neg_one {β : ℝ} (hβ : 1 < β) :
    ratioBaselineToMean (-1) β = (β - 1) / (β + 3 / 2) := by
  rw [ratioBaselineToMean_def, focalityParam_neg_one]
  have hdiv : (-β - 3 / 2) / (-1 : ℝ) = β + 3 / 2 := by ring
  have hexp : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
  have hshift : β + -1 = β - 1 := by ring
  have hβm1_pos : 0 < β - 1 := sub_pos.mpr hβ
  have hΓm1 : Real.Gamma (β - 1) ≠ 0 := (Real.Gamma_pos_of_pos hβm1_pos).ne'
  have hΓβ : Real.Gamma β = (β - 1) * Real.Gamma (β - 1) := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    exact Real.Gamma_add_one hβm1_pos.ne'
  rw [hdiv, hexp, rpow_neg_one, hshift, hΓβ]
  have hden : β + 3 / 2 ≠ 0 := by linarith
  field_simp [hden, hΓm1]

/-- Closed-form Phase II shape parameter `β₂` for the `(r₁ = 1, r₂ = 1 / 2)` hybrid IAS switch. -/
def hybridPhase2BetaHalf (β₁ : ℝ) : ℝ :=
  let ρ := (β₁ - 3 / 2) / β₁
  ((6 + ρ) + Real.sqrt (ρ ^ 2 + 48 * ρ)) / (2 * (1 - ρ))

theorem hybridPhase2BetaHalf_def (β₁ : ℝ) :
    hybridPhase2BetaHalf β₁ =
      let ρ := (β₁ - 3 / 2) / β₁
      ((6 + ρ) + Real.sqrt (ρ ^ 2 + 48 * ρ)) / (2 * (1 - ρ)) := by
  rfl

/-- Closed-form Phase II scale parameter `ϑ₂` for the `(r₁ = 1, r₂ = 1 / 2)` hybrid IAS switch. -/
def hybridPhase2ScaleHalf (β₁ ϑ₁ : ℝ) : ℝ :=
  let β₂ := hybridPhase2BetaHalf β₁
  ϑ₁ * β₁ / (β₂ * (β₂ + 1))

theorem hybridPhase2ScaleHalf_def (β₁ ϑ₁ : ℝ) :
    hybridPhase2ScaleHalf β₁ ϑ₁ =
      let β₂ := hybridPhase2BetaHalf β₁
      ϑ₁ * β₁ / (β₂ * (β₂ + 1)) := by
  rfl

/-- Whenever `3 / 2 < β₁`, the Phase II shape parameter `hybridPhase2BetaHalf β₁` satisfies
`3 < hybridPhase2BetaHalf β₁` (equivalently `0 < focalityParam (1 / 2) (hybridPhase2BetaHalf β₁)`).
-/
theorem hybridPhase2BetaHalf_gt_three {β₁ : ℝ} (hβ₁ : 3 / 2 < β₁) :
    3 < hybridPhase2BetaHalf β₁ := by
  rw [hybridPhase2BetaHalf_def]
  dsimp only
  let ρ := (β₁ - 3 / 2) / β₁
  have hβ₁_pos : 0 < β₁ := by linarith
  have hρ_pos : 0 < ρ := div_pos (by linarith) hβ₁_pos
  have h1mρ : 0 < 1 - ρ := by
    dsimp [ρ]
    rw [sub_pos, div_lt_one hβ₁_pos]
    linarith
  have hs_pos : 0 < Real.sqrt (ρ ^ 2 + 48 * ρ) := Real.sqrt_pos.mpr (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Whenever `3 / 2 < β₁` and `0 < ϑ₁`, `hybridPhase2ScaleHalf β₁ ϑ₁` is strictly positive. -/
theorem hybridPhase2ScaleHalf_pos {β₁ ϑ₁ : ℝ} (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    0 < hybridPhase2ScaleHalf β₁ ϑ₁ := by
  rw [hybridPhase2ScaleHalf_def]
  dsimp only
  have hβ₂ : 3 < hybridPhase2BetaHalf β₁ := hybridPhase2BetaHalf_gt_three hβ₁
  have hβ₁_pos : 0 < β₁ := by linarith
  positivity

private lemma gamma_div_one {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 1 / (1 : ℝ)) / Real.Gamma β = β := by
  rw [one_div_one, Real.Gamma_add_one hβ.ne']
  exact mul_div_cancel_right₀ β (Real.Gamma_pos_of_pos hβ).ne'

private lemma gamma_div_half {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 1 / (1 / 2 : ℝ)) / Real.Gamma β = β * (β + 1) := by
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have hshift : β + 2 = (β + 1) + 1 := by ring
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [hexp, hshift, Real.Gamma_add_one hβ1, Real.Gamma_add_one hβ.ne']
  field_simp [hΓ]

private lemma gamma_div_neg_one {β : ℝ} (hβ : 1 < β) :
    Real.Gamma (β + 1 / (-1 : ℝ)) / Real.Gamma β = 1 / (β - 1) := by
  have hexp : β + 1 / (-1 : ℝ) = β - 1 := by ring
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ
  have hΓm1 : Real.Gamma (β - 1) ≠ 0 := (Real.Gamma_pos_of_pos hβm1).ne'
  have hΓβ : Real.Gamma β = (β - 1) * Real.Gamma (β - 1) := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    exact Real.Gamma_add_one hβm1.ne'
  rw [hexp, hΓβ]
  field_simp [hβm1.ne', hΓm1]

/-- Exact characterization of all Phase II parameter pairs `(β₂, ϑ₂)` with `3 < β₂` and `0 < ϑ₂`
satisfying `SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂`. -/
theorem satisfiesHybridConsistency_half_iff {β₁ ϑ₁ β₂ ϑ₂ : ℝ}
    (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    (3 < β₂ ∧ 0 < ϑ₂ ∧ SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂) ↔
      β₂ = hybridPhase2BetaHalf β₁ ∧ ϑ₂ = hybridPhase2ScaleHalf β₁ ϑ₁ := by
  have hβ₁_pos : 0 < β₁ := by linarith
  have hm₁ : 0 < β₁ + 1 / (1 : ℝ) := by linarith
  let ρ := (β₁ - 3 / 2) / β₁
  have hρ_pos : 0 < ρ := div_pos (by linarith) hβ₁_pos
  have h1mρ : 0 < 1 - ρ := by
    dsimp [ρ]
    rw [sub_pos, div_lt_one hβ₁_pos]
    linarith
  let s := Real.sqrt (ρ ^ 2 + 48 * ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ρ ^ 2 + 48 * ρ := Real.sq_sqrt (by positivity)
  let x_plus := ((6 + ρ) + s) / (2 * (1 - ρ))
  let x_minus := ((6 + ρ) - s) / (2 * (1 - ρ))
  have hx_plus_eq : x_plus = hybridPhase2BetaHalf β₁ := by
    rw [hybridPhase2BetaHalf_def]
  have hs_gt : 7 * ρ < s := by
    have hdiff : (s - 7 * ρ) * (s + 7 * ρ) = 48 * ρ * (1 - ρ) := by
      calc
        (s - 7 * ρ) * (s + 7 * ρ) = s ^ 2 - 49 * ρ ^ 2 := by ring
        _ = 48 * ρ * (1 - ρ) := by
          rw [hs_sq]
          ring
    have hprod_pos : 0 < (s - 7 * ρ) * (s + 7 * ρ) := by
      rw [hdiff]
      positivity
    have hsum_pos : 0 < s + 7 * ρ := by positivity
    nlinarith
  have hx_minus_lt : x_minus < 3 := by
    dsimp [x_minus]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hfactor : ∀ x : ℝ, (1 - ρ) * x ^ 2 - (6 + ρ) * x + 9 =
      (1 - ρ) * (x - x_plus) * (x - x_minus) := fun x ↦ by
    dsimp [x_plus, x_minus]
    have hden : 1 - ρ ≠ 0 := h1mρ.ne'
    have hmul : ((1 - ρ) * (x - (6 + ρ + s) / (2 * (1 - ρ))) *
        (x - (6 + ρ - s) / (2 * (1 - ρ)))) * (4 * (1 - ρ)) =
        ((1 - ρ) * x ^ 2 - (6 + ρ) * x + 9) * (4 * (1 - ρ)) := by
      calc
        ((1 - ρ) * (x - (6 + ρ + s) / (2 * (1 - ρ))) *
            (x - (6 + ρ - s) / (2 * (1 - ρ)))) * (4 * (1 - ρ))
          = (2 * (1 - ρ) * x - (6 + ρ + s)) * (2 * (1 - ρ) * x - (6 + ρ - s)) := by
            field_simp [hden]
            ring
        _ = (2 * (1 - ρ) * x - (6 + ρ)) ^ 2 - s ^ 2 := by ring
        _ = (2 * (1 - ρ) * x - (6 + ρ)) ^ 2 - (ρ ^ 2 + 48 * ρ) := by rw [hs_sq]
        _ = ((1 - ρ) * x ^ 2 - (6 + ρ) * x + 9) * (4 * (1 - ρ)) := by ring
    exact mul_right_cancel₀ (by positivity : 4 * (1 - ρ) ≠ 0) hmul.symm
  constructor
  · rintro ⟨hβ₂, _, hcons⟩
    have hβ₂_pos : 0 < β₂ := by linarith
    have hm₂ : 0 < β₂ + 1 / (1 / 2 : ℝ) := by
      have : (0 : ℝ) < 1 / (1 / 2 : ℝ) := by norm_num
      linarith
    rw [satisfiesHybridConsistency_iff_ratio hβ₁_pos hm₁ hϑ₁ hβ₂_pos hm₂,
      ratioBaselineToMean_one hβ₁_pos, ratioBaselineToMean_half hβ₂_pos,
      gamma_div_one hβ₁_pos, gamma_div_half hβ₂_pos] at hcons
    rcases hcons with ⟨hratio, hϑ₂_eq⟩
    have hquad : (1 - ρ) * β₂ ^ 2 - (6 + ρ) * β₂ + 9 = 0 := by
      have hden : β₂ * (β₂ + 1) ≠ 0 := by positivity
      have h1 : ρ * (β₂ * (β₂ + 1)) = (β₂ - 3) ^ 2 := by
        dsimp [ρ]
        rwa [eq_div_iff hden] at hratio
      linarith
    rw [hfactor β₂, mul_eq_zero, mul_eq_zero] at hquad
    have hβ₂_minus_ne : β₂ - x_minus ≠ 0 := sub_ne_zero.mpr (lt_trans hx_minus_lt hβ₂).ne'
    have hβ₂_eq : β₂ = hybridPhase2BetaHalf β₁ := by
      rcases hquad with (h1 | h2) | h3
      · exact (h1mρ.ne' h1).elim
      · rw [← hx_plus_eq]
        exact sub_eq_zero.mp h2
      · exact (hβ₂_minus_ne h3).elim
    refine ⟨hβ₂_eq, ?_⟩
    rw [hϑ₂_eq, hβ₂_eq, hybridPhase2ScaleHalf_def]
  · rintro ⟨rfl, rfl⟩
    have hβ₂ : 3 < hybridPhase2BetaHalf β₁ := hybridPhase2BetaHalf_gt_three hβ₁
    have hϑ₂ : 0 < hybridPhase2ScaleHalf β₁ ϑ₁ := hybridPhase2ScaleHalf_pos hβ₁ hϑ₁
    have hβ₂_pos : 0 < hybridPhase2BetaHalf β₁ := by linarith
    have hm₂ : 0 < hybridPhase2BetaHalf β₁ + 1 / (1 / 2 : ℝ) := by
      have : (0 : ℝ) < 1 / (1 / 2 : ℝ) := by norm_num
      linarith
    refine ⟨hβ₂, hϑ₂, ?_⟩
    rw [satisfiesHybridConsistency_iff_ratio hβ₁_pos hm₁ hϑ₁ hβ₂_pos hm₂,
      ratioBaselineToMean_one hβ₁_pos, ratioBaselineToMean_half hβ₂_pos,
      gamma_div_one hβ₁_pos, gamma_div_half hβ₂_pos]
    refine ⟨?_, by rw [hybridPhase2ScaleHalf_def]⟩
    have hquad : (1 - ρ) * hybridPhase2BetaHalf β₁ ^ 2 -
        (6 + ρ) * hybridPhase2BetaHalf β₁ + 9 = 0 := by
      rw [hfactor (hybridPhase2BetaHalf β₁), ← hx_plus_eq, sub_self, mul_zero, zero_mul]
    have hden : hybridPhase2BetaHalf β₁ * (hybridPhase2BetaHalf β₁ + 1) ≠ 0 := by positivity
    dsimp [ρ] at hquad ⊢
    rw [eq_div_iff hden]
    linarith

/-- Closed-form Phase II parameters `(hybridPhase2BetaHalf β₁, hybridPhase2ScaleHalf β₁ ϑ₁)`
satisfy `SatisfiesHybridConsistency` for `(r₁ = 1, r₂ = 1 / 2)`. -/
theorem satisfiesHybridConsistency_hybridPhase2Half {β₁ ϑ₁ : ℝ}
    (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2)
      (hybridPhase2BetaHalf β₁) (hybridPhase2ScaleHalf β₁ ϑ₁) :=
  ((satisfiesHybridConsistency_half_iff hβ₁ hϑ₁).mpr ⟨rfl, rfl⟩).2.2

/-- Existence and uniqueness of the Phase II parameter pair `(β₂, ϑ₂)` with `3 < β₂` and `0 < ϑ₂`
satisfying `SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂`. -/
theorem existsUnique_hybridConsistency_half {β₁ ϑ₁ : ℝ} (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    ∃! p : ℝ × ℝ, 3 < p.1 ∧ 0 < p.2 ∧ SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2) p.1 p.2 := by
  refine ⟨(hybridPhase2BetaHalf β₁, hybridPhase2ScaleHalf β₁ ϑ₁),
    (satisfiesHybridConsistency_half_iff hβ₁ hϑ₁).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨β₂, ϑ₂⟩ hp
  obtain ⟨rfl, rfl⟩ := (satisfiesHybridConsistency_half_iff hβ₁ hϑ₁).mp hp
  rfl

/-- Closed-form Phase II shape parameter `β₂ = 1 + (5 / 3) * (β₁ - 3 / 2)` for the
`(r₁ = 1, r₂ = -1)` gamma-to-inverse-gamma hybrid IAS switch. -/
def hybridPhase2BetaInvGamma (β₁ : ℝ) : ℝ :=
  1 + (5 / 3) * (β₁ - 3 / 2)

theorem hybridPhase2BetaInvGamma_def (β₁ : ℝ) :
    hybridPhase2BetaInvGamma β₁ = 1 + (5 / 3) * (β₁ - 3 / 2) := by
  rfl

/-- Closed-form Phase II scale parameter `ϑ₂ = ϑ₁ * β₁ * (β₂ - 1)` for the `(r₁ = 1, r₂ = -1)`
gamma-to-inverse-gamma hybrid IAS switch. -/
def hybridPhase2ScaleInvGamma (β₁ ϑ₁ : ℝ) : ℝ :=
  ϑ₁ * β₁ * (hybridPhase2BetaInvGamma β₁ - 1)

theorem hybridPhase2ScaleInvGamma_def (β₁ ϑ₁ : ℝ) :
    hybridPhase2ScaleInvGamma β₁ ϑ₁ = ϑ₁ * β₁ * (hybridPhase2BetaInvGamma β₁ - 1) := by
  rfl

/-- Whenever `3 / 2 < β₁`, the inverse-gamma Phase II shape satisfies
`1 < hybridPhase2BetaInvGamma β₁` (so the marginal mean is finite). -/
theorem hybridPhase2BetaInvGamma_gt_one {β₁ : ℝ} (hβ₁ : 3 / 2 < β₁) :
    1 < hybridPhase2BetaInvGamma β₁ := by
  rw [hybridPhase2BetaInvGamma_def]
  linarith

/-- Whenever `3 / 2 < β₁` and `0 < ϑ₁`, `hybridPhase2ScaleInvGamma β₁ ϑ₁` is strictly positive. -/
theorem hybridPhase2ScaleInvGamma_pos {β₁ ϑ₁ : ℝ} (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    0 < hybridPhase2ScaleInvGamma β₁ ϑ₁ := by
  rw [hybridPhase2ScaleInvGamma_def]
  have hβ₁_pos : 0 < β₁ := by linarith
  have hsub : 0 < hybridPhase2BetaInvGamma β₁ - 1 :=
    sub_pos.mpr (hybridPhase2BetaInvGamma_gt_one hβ₁)
  positivity

/-- Exact characterization of all Phase II parameter pairs `(β₂, ϑ₂)` with `1 < β₂` and `0 < ϑ₂`
satisfying `SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1) β₂ ϑ₂`. -/
theorem satisfiesHybridConsistency_invGamma_iff {β₁ ϑ₁ β₂ ϑ₂ : ℝ}
    (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    (1 < β₂ ∧ 0 < ϑ₂ ∧ SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1) β₂ ϑ₂) ↔
      β₂ = hybridPhase2BetaInvGamma β₁ ∧ ϑ₂ = hybridPhase2ScaleInvGamma β₁ ϑ₁ := by
  have hβ₁_pos : 0 < β₁ := by linarith
  have hm₁ : 0 < β₁ + 1 / (1 : ℝ) := by linarith
  constructor
  · rintro ⟨hβ₂, _, hcons⟩
    have hβ₂_pos : 0 < β₂ := by linarith
    have hm₂ : 0 < β₂ + 1 / (-1 : ℝ) := by linarith
    rw [satisfiesHybridConsistency_iff_ratio hβ₁_pos hm₁ hϑ₁ hβ₂_pos hm₂,
      ratioBaselineToMean_one hβ₁_pos, ratioBaselineToMean_neg_one hβ₂,
      gamma_div_one hβ₁_pos, gamma_div_neg_one hβ₂] at hcons
    rcases hcons with ⟨hratio, hϑ₂_eq⟩
    have hden₂ : β₂ + 3 / 2 ≠ 0 := by linarith
    rw [div_eq_div_iff hβ₁_pos.ne' hden₂] at hratio
    have hβ₂_eq : β₂ = hybridPhase2BetaInvGamma β₁ := by
      rw [hybridPhase2BetaInvGamma_def]
      linarith
    refine ⟨hβ₂_eq, ?_⟩
    rw [hϑ₂_eq, hβ₂_eq, hybridPhase2ScaleInvGamma_def]
    have hsub_ne : hybridPhase2BetaInvGamma β₁ - 1 ≠ 0 :=
      (sub_pos.mpr (hybridPhase2BetaInvGamma_gt_one hβ₁)).ne'
    field_simp [hsub_ne]
  · rintro ⟨rfl, rfl⟩
    have hβ₂ : 1 < hybridPhase2BetaInvGamma β₁ := hybridPhase2BetaInvGamma_gt_one hβ₁
    have hϑ₂ : 0 < hybridPhase2ScaleInvGamma β₁ ϑ₁ := hybridPhase2ScaleInvGamma_pos hβ₁ hϑ₁
    have hβ₂_pos : 0 < hybridPhase2BetaInvGamma β₁ := by linarith
    have hm₂ : 0 < hybridPhase2BetaInvGamma β₁ + 1 / (-1 : ℝ) := by linarith
    refine ⟨hβ₂, hϑ₂, ?_⟩
    rw [satisfiesHybridConsistency_iff_ratio hβ₁_pos hm₁ hϑ₁ hβ₂_pos hm₂,
      ratioBaselineToMean_one hβ₁_pos, ratioBaselineToMean_neg_one hβ₂,
      gamma_div_one hβ₁_pos, gamma_div_neg_one hβ₂]
    refine ⟨?_, ?_⟩
    · have hden₂ : hybridPhase2BetaInvGamma β₁ + 3 / 2 ≠ 0 := by linarith
      rw [div_eq_div_iff hβ₁_pos.ne' hden₂, hybridPhase2BetaInvGamma_def]
      ring
    · rw [hybridPhase2ScaleInvGamma_def]
      have hsub_ne : hybridPhase2BetaInvGamma β₁ - 1 ≠ 0 := (sub_pos.mpr hβ₂).ne'
      field_simp [hsub_ne]

/-- Closed-form Phase II parameters
`(hybridPhase2BetaInvGamma β₁, hybridPhase2ScaleInvGamma β₁ ϑ₁)` satisfy
`SatisfiesHybridConsistency` for `(r₁ = 1, r₂ = -1)`. -/
theorem satisfiesHybridConsistency_hybridPhase2InvGamma {β₁ ϑ₁ : ℝ}
    (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1)
      (hybridPhase2BetaInvGamma β₁) (hybridPhase2ScaleInvGamma β₁ ϑ₁) :=
  ((satisfiesHybridConsistency_invGamma_iff hβ₁ hϑ₁).mpr ⟨rfl, rfl⟩).2.2

/-- Existence and uniqueness of the Phase II parameter pair `(β₂, ϑ₂)` with `1 < β₂` and `0 < ϑ₂`
satisfying `SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1) β₂ ϑ₂`. -/
theorem existsUnique_hybridConsistency_invGamma {β₁ ϑ₁ : ℝ} (hβ₁ : 3 / 2 < β₁) (hϑ₁ : 0 < ϑ₁) :
    ∃! p : ℝ × ℝ, 1 < p.1 ∧ 0 < p.2 ∧ SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1) p.1 p.2 := by
  refine ⟨(hybridPhase2BetaInvGamma β₁, hybridPhase2ScaleInvGamma β₁ ϑ₁),
    (satisfiesHybridConsistency_invGamma_iff hβ₁ hϑ₁).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨β₂, ϑ₂⟩ hp
  obtain ⟨rfl, rfl⟩ := (satisfiesHybridConsistency_invGamma_iff hβ₁ hϑ₁).mp hp
  rfl

/-! ### Concrete numerical benchmark verification (`η₁ = 3 × 10⁻⁴`, `ϑ₁ = 0.03`) -/

/-- Concrete verification of the KTC2023 benchmark parameter choice `η₁ = 3 / 10000`
(`β₁ = 3 / 2 + 3 / 10000`) and `ϑ₁ = 3 / 100` for the `(r₁ = 1, r₂ = 1 / 2)` hybrid IAS switch:
the determined Phase II parameters satisfy `3 < β₂`, `0 < ϑ₂`, `SatisfiesHybridConsistency`,
exact zero-increment `θ`-update agreement, and equal `generalizedGammaMeasure` means. -/
theorem satisfiesHybridConsistency_ktc23_half :
    let β₁ : ℝ := 3 / 2 + 3 / 10000
    let ϑ₁ : ℝ := 3 / 100
    let β₂ : ℝ := hybridPhase2BetaHalf β₁
    let ϑ₂ : ℝ := hybridPhase2ScaleHalf β₁ ϑ₁
    focalityParam 1 β₁ = 3 / 10000 ∧
      3 < β₂ ∧ 0 < ϑ₂ ∧
      SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂ ∧
      thetaUpdateSol 1 β₁ ϑ₁ 0 = thetaUpdateSol (1 / 2) β₂ ϑ₂ 0 ∧
      ∫ x, x ∂generalizedGammaMeasure β₁ 1 ϑ₁ =
        ∫ x, x ∂generalizedGammaMeasure β₂ (1 / 2) ϑ₂ := by
  intro β₁ ϑ₁ β₂ ϑ₂
  have hβ₁ : 3 / 2 < β₁ := by dsimp [β₁]; norm_num
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; norm_num
  have hm₁ : 0 < β₁ + 1 / (1 : ℝ) := by dsimp [β₁]; norm_num
  have hϑ₁ : 0 < ϑ₁ := by dsimp [ϑ₁]; norm_num
  have hη₁ : focalityParam 1 β₁ = 3 / 10000 := by dsimp [β₁]; rw [focalityParam_one]; norm_num
  have hβ₂ : 3 < β₂ := hybridPhase2BetaHalf_gt_three hβ₁
  have hβ₂_pos : 0 < β₂ := lt_trans (by norm_num : (0 : ℝ) < 3) hβ₂
  have hm₂ : 0 < β₂ + 1 / (1 / 2 : ℝ) := by
    have hpos2 : (0 : ℝ) < 1 / (1 / 2 : ℝ) := by norm_num
    exact add_pos hβ₂_pos hpos2
  have hϑ₂ : 0 < ϑ₂ := hybridPhase2ScaleHalf_pos hβ₁ hϑ₁
  have hcons : SatisfiesHybridConsistency 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂ :=
    satisfiesHybridConsistency_hybridPhase2Half hβ₁ hϑ₁
  have hadm₁ : (0 < (1 : ℝ) ∧ 0 < focalityParam 1 β₁) ∨ ((1 : ℝ) < 0 ∧ 0 < β₁) :=
    Or.inl ⟨zero_lt_one, by rw [hη₁]; norm_num⟩
  have hadm₂ : (0 < (1 / 2 : ℝ) ∧ 0 < focalityParam (1 / 2) β₂) ∨
      ((1 / 2 : ℝ) < 0 ∧ 0 < β₂) :=
    Or.inl ⟨by norm_num, by rw [focalityParam_half]; linarith⟩
  have hsol0 : thetaUpdateSol 1 β₁ ϑ₁ 0 = thetaUpdateSol (1 / 2) β₂ ϑ₂ 0 := by
    rw [thetaUpdateSol_zero_eq_baseline hadm₁ hϑ₁, thetaUpdateSol_zero_eq_baseline hadm₂ hϑ₂]
    exact hcons.1
  have hmean : ∫ x, x ∂generalizedGammaMeasure β₁ 1 ϑ₁ =
      ∫ x, x ∂generalizedGammaMeasure β₂ (1 / 2) ϑ₂ :=
    ((satisfiesHybridConsistency_iff_baseline_and_mean
      hβ₁_pos one_ne_zero hϑ₁ hm₁ hβ₂_pos (by norm_num) hϑ₂ hm₂).mp hcons).2
  exact ⟨hη₁, hβ₂, hϑ₂, hcons, hsol0, hmean⟩

/-- Concrete verification of the KTC2023 benchmark parameter choice `η₁ = 3 / 10000`
(`β₁ = 3 / 2 + 3 / 10000`) and `ϑ₁ = 3 / 100` for the `(r₁ = 1, r₂ = -1)` gamma-to-inverse-gamma
hybrid IAS switch, yielding rational Phase II parameters `β₂ = 2001 / 2000` and
`ϑ₂ = 45009 / 2000000000`. -/
theorem satisfiesHybridConsistency_ktc23_invGamma :
    let β₁ : ℝ := 3 / 2 + 3 / 10000
    let ϑ₁ : ℝ := 3 / 100
    let β₂ : ℝ := hybridPhase2BetaInvGamma β₁
    let ϑ₂ : ℝ := hybridPhase2ScaleInvGamma β₁ ϑ₁
    β₂ = 2001 / 2000 ∧ ϑ₂ = 45009 / 2000000000 ∧
      1 < β₂ ∧ 0 < ϑ₂ ∧
      SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1) β₂ ϑ₂ ∧
      thetaUpdateSol 1 β₁ ϑ₁ 0 = thetaUpdateSol (-1) β₂ ϑ₂ 0 ∧
      ∫ x, x ∂generalizedGammaMeasure β₁ 1 ϑ₁ =
        ∫ x, x ∂generalizedGammaMeasure β₂ (-1) ϑ₂ := by
  intro β₁ ϑ₁ β₂ ϑ₂
  have hβ₁ : 3 / 2 < β₁ := by dsimp [β₁]; norm_num
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; norm_num
  have hm₁ : 0 < β₁ + 1 / (1 : ℝ) := by dsimp [β₁]; norm_num
  have hϑ₁ : 0 < ϑ₁ := by dsimp [ϑ₁]; norm_num
  have hβ₂_val : β₂ = 2001 / 2000 := by
    dsimp [β₂, β₁]
    rw [hybridPhase2BetaInvGamma_def]
    norm_num
  have hϑ₂_val : ϑ₂ = 45009 / 2000000000 := by
    dsimp [ϑ₂, β₁, ϑ₁]
    rw [hybridPhase2ScaleInvGamma_def, hybridPhase2BetaInvGamma_def]
    norm_num
  have hβ₂ : 1 < β₂ := hybridPhase2BetaInvGamma_gt_one hβ₁
  have hβ₂_pos : 0 < β₂ := lt_trans zero_lt_one hβ₂
  have hm₂ : 0 < β₂ + 1 / (-1 : ℝ) := by
    rw [hβ₂_val]
    norm_num
  have hϑ₂ : 0 < ϑ₂ := hybridPhase2ScaleInvGamma_pos hβ₁ hϑ₁
  have hcons : SatisfiesHybridConsistency 1 β₁ ϑ₁ (-1) β₂ ϑ₂ :=
    satisfiesHybridConsistency_hybridPhase2InvGamma hβ₁ hϑ₁
  have hadm₁ : (0 < (1 : ℝ) ∧ 0 < focalityParam 1 β₁) ∨ ((1 : ℝ) < 0 ∧ 0 < β₁) :=
    Or.inl ⟨zero_lt_one, by dsimp [β₁]; rw [focalityParam_one]; norm_num⟩
  have hadm₂ : (0 < (-1 : ℝ) ∧ 0 < focalityParam (-1) β₂) ∨ ((-1 : ℝ) < 0 ∧ 0 < β₂) :=
    Or.inr ⟨by norm_num, hβ₂_pos⟩
  have hsol0 : thetaUpdateSol 1 β₁ ϑ₁ 0 = thetaUpdateSol (-1) β₂ ϑ₂ 0 := by
    rw [thetaUpdateSol_zero_eq_baseline hadm₁ hϑ₁, thetaUpdateSol_zero_eq_baseline hadm₂ hϑ₂]
    exact hcons.1
  have hmean : ∫ x, x ∂generalizedGammaMeasure β₁ 1 ϑ₁ =
      ∫ x, x ∂generalizedGammaMeasure β₂ (-1) ϑ₂ :=
    ((satisfiesHybridConsistency_iff_baseline_and_mean
      hβ₁_pos one_ne_zero hϑ₁ hm₁ hβ₂_pos (by norm_num) hϑ₂ hm₂).mp hcons).2
  exact ⟨hβ₂_val, hϑ₂_val, hβ₂, hϑ₂, hcons, hsol0, hmean⟩

end Papers.arxiv_2405_03343
