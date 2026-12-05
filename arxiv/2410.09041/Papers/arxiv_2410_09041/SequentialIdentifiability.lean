module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Beckman, Heyrim Cho, Linh Huynh,
   "Inferring birth versus death dynamics for ecological interactions in stochastic
   heterogeneous populations", arXiv:2410.09041 (v1), https://arxiv.org/abs/2410.09041v1, DOI:
   https://doi.org/10.1007/s11538-025-01477-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09041.MomentInference
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sequential Least-Squares Identifiability and Bayesian Likelihood

This module formalizes the sequential $\ell_2$-minimization parameter inference procedure,
structural identifiability analysis, trial-averaged relative $\ell_2$ error metric, and Bayesian
posterior/Gaussian likelihood formulation for two-type stochastic Lotka-Volterra birth-death
processes from Beckman, Cho, and Huynh (*Inferring birth versus death dynamics for ecological
interactions in stochastic heterogeneous populations*, `arXiv:2410.09041v1`,
DOI `10.1007/s11538-025-01477-3`).

Deterministic mean-field population trajectories observe only net growth rates $b - d$, leaving
the birth-versus-death allocation parameters $(\delta_k, \gamma_k, \sigma_k)$ unidentifiable.
By separating birth and death rates via empirical increment means and variances (formalized in
`Papers.arxiv_2410_09041.MomentInference`), sequential $\ell_2$ regression uniquely recovers all
intraspecies parameters $(\delta_k, r_k, K_k, \gamma_k)$ from two distinct positive monoculture
densities and all interspecies parameters $(\sigma_k, \alpha_k)$ from a single strictly positive
coculture state whenever $\alpha_k \neq 0$ (while $\sigma_k$ remains structurally unidentifiable
at $\alpha_k = 0$).

## Main declarations

* `Papers.arxiv_2410_09041.MonoParams`, `Papers.arxiv_2410_09041.MonoParams.IsPositive`,
  `Papers.arxiv_2410_09041.MonoParams.IsAdmissible`, `Papers.arxiv_2410_09041.bMono`,
  `Papers.arxiv_2410_09041.dMono`: monoculture Lotka-Volterra birth and death rate functions.
* `Papers.arxiv_2410_09041.CoInterParams`,
  `Papers.arxiv_2410_09041.CoInterParams.IsAdmissible`, `Papers.arxiv_2410_09041.bCo`,
  `Papers.arxiv_2410_09041.dCo`: coculture Lotka-Volterra birth and death rate functions.
* `Papers.arxiv_2410_09041.monoL2Objective`,
  `Papers.arxiv_2410_09041.coL2ObjectiveS`, `Papers.arxiv_2410_09041.coL2ObjectiveR`,
  `Papers.arxiv_2410_09041.coL2ObjectiveLiteralS`,
  `Papers.arxiv_2410_09041.coL2ObjectiveLiteralR`: sequential $\ell_2$ least-squares
  objectives for monoculture and coculture rate fitting.
* `Papers.arxiv_2410_09041.monoParams_det_nonidentifiable`,
  `Papers.arxiv_2410_09041.monoParams_eq_of_eq_on_two_pos`,
  `Papers.arxiv_2410_09041.monoL2Objective_eq_zero_iff`,
  `Papers.arxiv_2410_09041.coInterParams_alpha_eq_of_eq`,
  `Papers.arxiv_2410_09041.coInterParams_eq_of_eq_of_alpha_ne_zero`,
  `Papers.arxiv_2410_09041.coInterParams_sigma_unidentifiable_of_alpha_zero`,
  `Papers.arxiv_2410_09041.coL2ObjectiveS_eq_zero_iff`,
  `Papers.arxiv_2410_09041.coL2ObjectiveR_eq_zero_iff`: structural non-identifiability of
  deterministic net growth and exact unique global recovery from separated birth-death rates.
* `Papers.arxiv_2410_09041.relL2Error`, `Papers.arxiv_2410_09041.relL2Error_eq_zero_iff`,
  `Papers.arxiv_2410_09041.abs_sub_le_of_relL2Error`: relative $\ell_2$ parameter estimation
  error across $M$ trials and coordinatewise error bound.
* `Papers.arxiv_2410_09041.uniformPriorDensity`,
  `Papers.arxiv_2410_09041.gaussianLikelihoodFactor`,
  `Papers.arxiv_2410_09041.gaussianLikelihood`,
  `Papers.arxiv_2410_09041.gaussianLikelihoodLiteralFactor`,
  `Papers.arxiv_2410_09041.gaussianLikelihoodLiteral`,
  `Papers.arxiv_2410_09041.bayesPosteriorUnnorm`,
  `Papers.arxiv_2410_09041.gaussianLikelihood_eq_peak_iff`,
  `Papers.arxiv_2410_09041.integral_gaussianLikelihoodFactor_eq_one`: Bayesian calibration
  prior, Gaussian additive-error likelihood normalization and unique peak characterization.

## Source correspondence

* `revised_unmarked_May2025.tex`:
  - Sequential inference procedure (`\label{sec:inferencealgorithm_LV}`,
    `\eqref{eq:bmono}`–`\eqref{eq:dco}`).
  - Trial-averaged relative $\ell_2$ validation metric.
  - Bayesian posterior and Gaussian likelihood.

## Formalization Notes

* In Step 4 of the Lotka-Volterra sequential inference algorithm in `arXiv:2410.09041v1`:
  1. The sensitive-species death residual evaluates $d^{co}(N_S^i, N_R^j; \theta^*_R, \theta)$
     using the resistant intraspecies parameter vector $\theta^*_R$ rather than $\theta^*_S$.
  2. The resistant-species rate residuals evaluate $b^{co}(N_S^i, N_R^j; \theta^*_R, \theta)$
     and $d^{co}(N_S^i, N_R^j; \theta^*_R, \theta)$ with unswapped density arguments
     $(N_S^i, N_R^j)$ instead of $(N_R^j, N_S^i)$.
  Both literal objectives (`coL2ObjectiveLiteralS`, `coL2ObjectiveLiteralR`) and the repaired
  focal-species objectives (`coL2ObjectiveS`, `coL2ObjectiveR`) are formalized below, with
  explicit counterexamples (`coL2ObjectiveLiteralS_pc3_ne_zero`,
  `coL2ObjectiveLiteralR_pc3_ne_zero`) showing that the literal objectives do not vanish at the
  true parameters.
* In the Gaussian likelihood display in `arXiv:2410.09041v1`, the exponent omits the minus sign,
  writing $\exp((D_i - F(N_i; \theta))^2 / (2\sigma^2))$ instead of
  $\exp(-(D_i - F(N_i; \theta))^2 / (2\sigma^2))$. Both `gaussianLikelihoodLiteral` and the
  normalized `gaussianLikelihood` are formalized, with `one_lt_gaussianLikelihoodLiteralFactor`
  showing that the literal expression exceeds $1$ and diverges rather than forming a normalized
  density peaked at $F(N_i; \theta) = D_i$.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2410_09041

/-! ### Monoculture and Coculture Parametric Rate Functions -/

/-- Intraspecies Lotka-Volterra birth-death parameter vector `(δ, r, K, γ)` for a single
subpopulation, where `δ` shifts baseline birth and death turnover, `r` is the intrinsic net growth
rate, `K` is the carrying capacity, and `γ` allocates intraspecies competition between birth and
death. -/
@[ext]
structure MonoParams where
  /-- Baseline turnover shift parameter $\delta \ge 0$. -/
  δ : ℝ
  /-- Intrinsic net growth rate $r > 0$. -/
  r : ℝ
  /-- Monoculture carrying capacity $K > 0$. -/
  K : ℝ
  /-- Intraspecies birth-versus-death allocation weight $\gamma \in [0, 1]$. -/
  γ : ℝ

/-- Positivity condition `0 < r ∧ 0 < K` required for structural identifiability of monoculture
Lotka-Volterra parameters. -/
def MonoParams.IsPositive (θ : MonoParams) : Prop :=
  0 < θ.r ∧ 0 < θ.K

theorem MonoParams.isPositive_def (θ : MonoParams) :
    θ.IsPositive ↔ 0 < θ.r ∧ 0 < θ.K :=
  Iff.rfl

@[simp, grind =]
theorem MonoParams.isPositive_iff (θ : MonoParams) :
    θ.IsPositive ↔ 0 < θ.r ∧ 0 < θ.K :=
  Iff.rfl

/-- Domain admissibility `0 ≤ δ ∧ 0 < r ∧ 0 < K ∧ γ ∈ [0, 1]` for monoculture Lotka-Volterra
parameters. -/
def MonoParams.IsAdmissible (θ : MonoParams) : Prop :=
  0 ≤ θ.δ ∧ 0 < θ.r ∧ 0 < θ.K ∧ θ.γ ∈ Set.Icc 0 1

theorem MonoParams.isAdmissible_def (θ : MonoParams) :
    θ.IsAdmissible ↔ 0 ≤ θ.δ ∧ 0 < θ.r ∧ 0 < θ.K ∧ θ.γ ∈ Set.Icc 0 1 :=
  Iff.rfl

@[simp, grind =]
theorem MonoParams.isAdmissible_iff (θ : MonoParams) :
    θ.IsAdmissible ↔ 0 ≤ θ.δ ∧ 0 < θ.r ∧ 0 < θ.K ∧ θ.γ ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Every domain-admissible monoculture parameter vector satisfies `IsPositive`. -/
theorem MonoParams.IsAdmissible.isPositive {θ : MonoParams} (h : θ.IsAdmissible) :
    θ.IsPositive :=
  ⟨h.2.1, h.2.2.1⟩

/-- Monoculture parametric birth rate function
`bMono m θ = (1 + θ.δ) * θ.r * m - θ.γ * (θ.r / θ.K) * m ^ 2`. -/
def bMono (m : ℝ) (θ : MonoParams) : ℝ :=
  (1 + θ.δ) * θ.r * m - θ.γ * (θ.r / θ.K) * m ^ 2

theorem bMono_def (m : ℝ) (θ : MonoParams) :
    bMono m θ = (1 + θ.δ) * θ.r * m - θ.γ * (θ.r / θ.K) * m ^ 2 :=
  rfl

/-- Monoculture parametric death rate function
`dMono m θ = θ.δ * θ.r * m + (1 - θ.γ) * (θ.r / θ.K) * m ^ 2`. -/
def dMono (m : ℝ) (θ : MonoParams) : ℝ :=
  θ.δ * θ.r * m + (1 - θ.γ) * (θ.r / θ.K) * m ^ 2

theorem dMono_def (m : ℝ) (θ : MonoParams) :
    dMono m θ = θ.δ * θ.r * m + (1 - θ.γ) * (θ.r / θ.K) * m ^ 2 :=
  rfl

/-- Interspecies Lotka-Volterra interaction parameter vector `(σ, α)`, where `α` measures
interspecies interaction strength and `σ` splits its effect between birth and death rates. -/
@[ext]
structure CoInterParams where
  /-- Interspecies birth-versus-death allocation weight $\sigma \in [0, 1]$. -/
  σ : ℝ
  /-- Interspecies interaction coefficient $\alpha$. -/
  α : ℝ

/-- Domain admissibility `σ ∈ [0, 1]` for interspecies birth-death allocation parameters. -/
def CoInterParams.IsAdmissible (φ : CoInterParams) : Prop :=
  φ.σ ∈ Set.Icc 0 1

theorem CoInterParams.isAdmissible_def (φ : CoInterParams) :
    φ.IsAdmissible ↔ φ.σ ∈ Set.Icc 0 1 :=
  Iff.rfl

@[simp, grind =]
theorem CoInterParams.isAdmissible_iff (φ : CoInterParams) :
    φ.IsAdmissible ↔ φ.σ ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Coculture parametric birth rate function for a focal population of size `m₁` interacting with
a partner population of size `m₂`. -/
def bCo (m₁ m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) : ℝ :=
  (1 + θ.δ) * θ.r * m₁ - θ.γ * (θ.r / θ.K) * m₁ ^ 2 - φ.σ * φ.α * (θ.r / θ.K) * m₁ * m₂

theorem bCo_def (m₁ m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    bCo m₁ m₂ θ φ =
      (1 + θ.δ) * θ.r * m₁ - θ.γ * (θ.r / θ.K) * m₁ ^ 2 -
        φ.σ * φ.α * (θ.r / θ.K) * m₁ * m₂ :=
  rfl

/-- Coculture parametric death rate function for a focal population of size `m₁` interacting with
a partner population of size `m₂`. -/
def dCo (m₁ m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) : ℝ :=
  θ.δ * θ.r * m₁ + (1 - θ.γ) * (θ.r / θ.K) * m₁ ^ 2 +
    (1 - φ.σ) * φ.α * (θ.r / θ.K) * m₁ * m₂

theorem dCo_def (m₁ m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    dCo m₁ m₂ θ φ =
      θ.δ * θ.r * m₁ + (1 - θ.γ) * (θ.r / θ.K) * m₁ ^ 2 +
        (1 - φ.σ) * φ.α * (θ.r / θ.K) * m₁ * m₂ :=
  rfl

@[simp]
theorem bMono_zero (θ : MonoParams) : bMono 0 θ = 0 := by
  rw [bMono_def]
  ring

@[simp]
theorem dMono_zero (θ : MonoParams) : dMono 0 θ = 0 := by
  rw [dMono_def]
  ring

/-- Net monoculture growth rate `bMono m θ - dMono m θ`, independent of `θ.δ` and `θ.γ`. -/
@[simp]
theorem bMono_sub_dMono (m : ℝ) (θ : MonoParams) :
    bMono m θ - dMono m θ = θ.r * m - (θ.r / θ.K) * m ^ 2 := by
  rw [bMono_def, dMono_def]
  ring

/-- Total monoculture jump rate `bMono m θ + dMono m θ`. -/
@[simp]
theorem bMono_add_dMono (m : ℝ) (θ : MonoParams) :
    bMono m θ + dMono m θ =
      (1 + 2 * θ.δ) * θ.r * m + (1 - 2 * θ.γ) * (θ.r / θ.K) * m ^ 2 := by
  rw [bMono_def, dMono_def]
  ring

/-- Net coculture growth rate `bCo m₁ m₂ θ φ - dCo m₁ m₂ θ φ`, independent of `θ.δ`, `θ.γ`, and
`φ.σ`. -/
@[simp]
theorem bCo_sub_dCo (m₁ m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    bCo m₁ m₂ θ φ - dCo m₁ m₂ θ φ =
      θ.r * m₁ - (θ.r / θ.K) * m₁ ^ 2 - φ.α * (θ.r / θ.K) * m₁ * m₂ := by
  rw [bCo_def, dCo_def]
  ring

/-- Total coculture jump rate `bCo m₁ m₂ θ φ + dCo m₁ m₂ θ φ`. -/
@[simp]
theorem bCo_add_dCo (m₁ m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    bCo m₁ m₂ θ φ + dCo m₁ m₂ θ φ =
      (1 + 2 * θ.δ) * θ.r * m₁ + (1 - 2 * θ.γ) * (θ.r / θ.K) * m₁ ^ 2 +
        (1 - 2 * φ.σ) * φ.α * (θ.r / θ.K) * m₁ * m₂ := by
  rw [bCo_def, dCo_def]
  ring

/-- When the partner population vanishes (`m₂ = 0`), the coculture birth rate reduces to the
monoculture birth rate. -/
@[simp]
theorem bCo_zero_right (m₁ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    bCo m₁ 0 θ φ = bMono m₁ θ := by
  rw [bCo_def, bMono_def]
  ring

/-- When the partner population vanishes (`m₂ = 0`), the coculture death rate reduces to the
monoculture death rate. -/
@[simp]
theorem dCo_zero_right (m₁ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    dCo m₁ 0 θ φ = dMono m₁ θ := by
  rw [dCo_def, dMono_def]
  ring

theorem bCo_zero_left (m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    bCo 0 m₂ θ φ = 0 := by
  rw [bCo_def]
  ring

theorem dCo_zero_left (m₂ : ℝ) (θ : MonoParams) (φ : CoInterParams) :
    dCo 0 m₂ θ φ = 0 := by
  rw [dCo_def]
  ring

/-! ### Sequential Least-Squares Objectives and Structural Identifiability -/

/-- Monoculture $\ell_2$ least-squares objective summing squared birth and death rate residuals
over empirical grid points `pts`. -/
def monoL2Objective {ι : Type*} (pts : Finset ι) (Nhat bhat dhat : ι → ℝ)
    (θ : MonoParams) : ℝ :=
  ∑ i ∈ pts, ((bhat i - bMono (Nhat i) θ) ^ 2 + (dhat i - dMono (Nhat i) θ) ^ 2)

theorem monoL2Objective_def {ι : Type*} (pts : Finset ι) (Nhat bhat dhat : ι → ℝ)
    (θ : MonoParams) :
    monoL2Objective pts Nhat bhat dhat θ =
      ∑ i ∈ pts, ((bhat i - bMono (Nhat i) θ) ^ 2 + (dhat i - dMono (Nhat i) θ) ^ 2) :=
  rfl

/-- Repaired coculture $\ell_2$ objective for species `S`, evaluating both `bCo` and `dCo`
with focal density `NS p`, partner density `NR p`, and monoculture parameters `θS`. -/
def coL2ObjectiveS {ι : Type*} (pts : Finset ι) (NS NR bShat dShat : ι → ℝ)
    (θS : MonoParams) (φS : CoInterParams) : ℝ :=
  ∑ p ∈ pts, ((bShat p - bCo (NS p) (NR p) θS φS) ^ 2 +
    (dShat p - dCo (NS p) (NR p) θS φS) ^ 2)

theorem coL2ObjectiveS_def {ι : Type*} (pts : Finset ι) (NS NR bShat dShat : ι → ℝ)
    (θS : MonoParams) (φS : CoInterParams) :
    coL2ObjectiveS pts NS NR bShat dShat θS φS =
      ∑ p ∈ pts, ((bShat p - bCo (NS p) (NR p) θS φS) ^ 2 +
        (dShat p - dCo (NS p) (NR p) θS φS) ^ 2) :=
  rfl

/-- Repaired coculture $\ell_2$ objective for species `R`, evaluating both `bCo` and `dCo`
with focal density `NR p`, partner density `NS p`, and monoculture parameters `θR`. -/
def coL2ObjectiveR {ι : Type*} (pts : Finset ι) (NS NR bRhat dRhat : ι → ℝ)
    (θR : MonoParams) (φR : CoInterParams) : ℝ :=
  ∑ p ∈ pts, ((bRhat p - bCo (NR p) (NS p) θR φR) ^ 2 +
    (dRhat p - dCo (NR p) (NS p) θR φR) ^ 2)

theorem coL2ObjectiveR_def {ι : Type*} (pts : Finset ι) (NS NR bRhat dRhat : ι → ℝ)
    (θR : MonoParams) (φR : CoInterParams) :
    coL2ObjectiveR pts NS NR bRhat dRhat θR φR =
      ∑ p ∈ pts, ((bRhat p - bCo (NR p) (NS p) θR φR) ^ 2 +
        (dRhat p - dCo (NR p) (NS p) θR φR) ^ 2) :=
  rfl

/-- Literal coculture $\ell_2$ objective for species `S` as written in the source preprint,
which uses `θR` instead of `θS` in the `dCo` residual. -/
def coL2ObjectiveLiteralS {ι : Type*} (pts : Finset ι) (NS NR bShat dShat : ι → ℝ)
    (θS θR : MonoParams) (φS : CoInterParams) : ℝ :=
  ∑ p ∈ pts, ((bShat p - bCo (NS p) (NR p) θS φS) ^ 2 +
    (dShat p - dCo (NS p) (NR p) θR φS) ^ 2)

theorem coL2ObjectiveLiteralS_def {ι : Type*} (pts : Finset ι) (NS NR bShat dShat : ι → ℝ)
    (θS θR : MonoParams) (φS : CoInterParams) :
    coL2ObjectiveLiteralS pts NS NR bShat dShat θS θR φS =
      ∑ p ∈ pts, ((bShat p - bCo (NS p) (NR p) θS φS) ^ 2 +
        (dShat p - dCo (NS p) (NR p) θR φS) ^ 2) :=
  rfl

/-- Literal coculture $\ell_2$ objective for species `R` as written in the source preprint,
which evaluates `bCo` and `dCo` at `(NS p, NR p)` rather than `(NR p, NS p)`. -/
def coL2ObjectiveLiteralR {ι : Type*} (pts : Finset ι) (NS NR bRhat dRhat : ι → ℝ)
    (θR : MonoParams) (φR : CoInterParams) : ℝ :=
  ∑ p ∈ pts, ((bRhat p - bCo (NS p) (NR p) θR φR) ^ 2 +
    (dRhat p - dCo (NS p) (NR p) θR φR) ^ 2)

theorem coL2ObjectiveLiteralR_def {ι : Type*} (pts : Finset ι) (NS NR bRhat dRhat : ι → ℝ)
    (θR : MonoParams) (φR : CoInterParams) :
    coL2ObjectiveLiteralR pts NS NR bRhat dRhat θR φR =
      ∑ p ∈ pts, ((bRhat p - bCo (NS p) (NR p) θR φR) ^ 2 +
        (dRhat p - dCo (NS p) (NR p) θR φR) ^ 2) :=
  rfl

private lemma eq_of_linear_quad_eq_on_two_ne_zero {A₁ B₁ A₂ B₂ m₁ m₂ : ℝ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm : m₁ ≠ m₂)
    (h1 : A₁ * m₁ + B₁ * m₁ ^ 2 = A₂ * m₁ + B₂ * m₁ ^ 2)
    (h2 : A₁ * m₂ + B₁ * m₂ ^ 2 = A₂ * m₂ + B₂ * m₂ ^ 2) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hlin₁ : A₁ - A₂ + (B₁ - B₂) * m₁ = 0 := by
    have hmul : (A₁ - A₂ + (B₁ - B₂) * m₁) * m₁ = 0 := by
      calc
        (A₁ - A₂ + (B₁ - B₂) * m₁) * m₁
            = (A₁ * m₁ + B₁ * m₁ ^ 2) - (A₂ * m₁ + B₂ * m₁ ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr h1
    exact (mul_eq_zero.mp hmul).resolve_right hm₁
  have hlin₂ : A₁ - A₂ + (B₁ - B₂) * m₂ = 0 := by
    have hmul : (A₁ - A₂ + (B₁ - B₂) * m₂) * m₂ = 0 := by
      calc
        (A₁ - A₂ + (B₁ - B₂) * m₂) * m₂
            = (A₁ * m₂ + B₁ * m₂ ^ 2) - (A₂ * m₂ + B₂ * m₂ ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr h2
    exact (mul_eq_zero.mp hmul).resolve_right hm₂
  have hB : B₁ = B₂ := by
    have hmul : (B₁ - B₂) * (m₁ - m₂) = 0 := by
      calc
        (B₁ - B₂) * (m₁ - m₂)
            = (A₁ - A₂ + (B₁ - B₂) * m₁) - (A₁ - A₂ + (B₁ - B₂) * m₂) := by ring
        _ = 0 := by rw [hlin₁, hlin₂, sub_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hm))
  have hA : A₁ = A₂ := by
    rw [hB, sub_self, zero_mul, add_zero, sub_eq_zero] at hlin₁
    exact hlin₁
  exact ⟨hA, hB⟩

private lemma sum_sq_add_sq_eq_zero_iff {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, (f i ^ 2 + g i ^ 2)) = 0 ↔ ∀ i ∈ s, f i = 0 ∧ g i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

private lemma le_zero_iff_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm h hx, fun h ↦ h.le⟩

/-- Deterministic net monoculture growth `bMono m θ - dMono m θ` depends only on `(r, K)`, so
`δ` and `γ` are structurally unidentifiable from deterministic mean-field trajectories alone. -/
theorem monoParams_det_nonidentifiable {θ₁ θ₂ : MonoParams}
    (hr : θ₁.r = θ₂.r) (hK : θ₁.K = θ₂.K) :
    ∀ m, bMono m θ₁ - dMono m θ₁ = bMono m θ₂ - dMono m θ₂ := by
  intro m
  rw [bMono_sub_dMono, bMono_sub_dMono, hr, hK]

/-- Deterministic net coculture growth `bCo m₁ m₂ θ φ - dCo m₁ m₂ θ φ` depends on `φ` only
through `φ.α`, so `φ.σ` is structurally unidentifiable from deterministic mean-field trajectories
alone. -/
theorem coInterParams_det_nonidentifiable {φ₁ φ₂ : CoInterParams}
    (hα : φ₁.α = φ₂.α) :
    ∀ m₁ m₂ θ, bCo m₁ m₂ θ φ₁ - dCo m₁ m₂ θ φ₁ = bCo m₁ m₂ θ φ₂ - dCo m₁ m₂ θ φ₂ := by
  intro m₁ m₂ θ
  rw [bCo_sub_dCo, bCo_sub_dCo, hα]

/-- Structural identifiability of monoculture Lotka-Volterra parameters: two positive parameter
vectors `θ₁, θ₂` that agree on both `bMono` and `dMono` at two distinct positive population sizes
`m₁ ≠ m₂` must be identical (`θ₁ = θ₂`). -/
theorem monoParams_eq_of_eq_on_two_pos {θ₁ θ₂ : MonoParams}
    (hθ₁ : θ₁.IsPositive) (hθ₂ : θ₂.IsPositive)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ ≠ m₂)
    (hb₁ : bMono m₁ θ₁ = bMono m₁ θ₂) (hd₁ : dMono m₁ θ₁ = dMono m₁ θ₂)
    (hb₂ : bMono m₂ θ₁ = bMono m₂ θ₂) (hd₂ : dMono m₂ θ₁ = dMono m₂ θ₂) :
    θ₁ = θ₂ := by
  have hsub₁ : θ₁.r * m₁ + (-(θ₁.r / θ₁.K)) * m₁ ^ 2 =
      θ₂.r * m₁ + (-(θ₂.r / θ₂.K)) * m₁ ^ 2 := by
    have h := congr_arg₂ (· - ·) hb₁ hd₁
    rw [bMono_sub_dMono, bMono_sub_dMono] at h
    linarith
  have hsub₂ : θ₁.r * m₂ + (-(θ₁.r / θ₁.K)) * m₂ ^ 2 =
      θ₂.r * m₂ + (-(θ₂.r / θ₂.K)) * m₂ ^ 2 := by
    have h := congr_arg₂ (· - ·) hb₂ hd₂
    rw [bMono_sub_dMono, bMono_sub_dMono] at h
    linarith
  obtain ⟨hr, hrK_neg⟩ :=
    eq_of_linear_quad_eq_on_two_ne_zero hm₁.ne' hm₂.ne' hm hsub₁ hsub₂
  have hrK : θ₁.r / θ₁.K = θ₂.r / θ₂.K := neg_inj.mp hrK_neg
  have hr_pos : 0 < θ₁.r := hθ₁.1
  have hK_pos₁ : 0 < θ₁.K := hθ₁.2
  have hK_pos₂ : 0 < θ₂.K := hθ₂.2
  have hK : θ₁.K = θ₂.K := by
    rw [hr, div_eq_div_iff hK_pos₁.ne' hK_pos₂.ne'] at hrK
    exact mul_left_cancel₀ (hr ▸ hr_pos.ne') hrK.symm
  have hadd₁ : (1 + 2 * θ₁.δ) * θ₁.r * m₁ + (1 - 2 * θ₁.γ) * (θ₁.r / θ₁.K) * m₁ ^ 2 =
      (1 + 2 * θ₂.δ) * θ₂.r * m₁ + (1 - 2 * θ₂.γ) * (θ₂.r / θ₂.K) * m₁ ^ 2 := by
    have h := congr_arg₂ (· + ·) hb₁ hd₁
    rwa [bMono_add_dMono, bMono_add_dMono] at h
  have hadd₂ : (1 + 2 * θ₁.δ) * θ₁.r * m₂ + (1 - 2 * θ₁.γ) * (θ₁.r / θ₁.K) * m₂ ^ 2 =
      (1 + 2 * θ₂.δ) * θ₂.r * m₂ + (1 - 2 * θ₂.γ) * (θ₂.r / θ₂.K) * m₂ ^ 2 := by
    have h := congr_arg₂ (· + ·) hb₂ hd₂
    rwa [bMono_add_dMono, bMono_add_dMono] at h
  obtain ⟨hδ_mul, hγ_mul⟩ :=
    eq_of_linear_quad_eq_on_two_ne_zero hm₁.ne' hm₂.ne' hm hadd₁ hadd₂
  have hδ : θ₁.δ = θ₂.δ := by
    rw [hr] at hδ_mul
    have h12 : 1 + 2 * θ₁.δ = 1 + 2 * θ₂.δ :=
      mul_right_cancel₀ (hr ▸ hr_pos.ne') hδ_mul
    linarith
  have hγ : θ₁.γ = θ₂.γ := by
    rw [hrK] at hγ_mul
    have hrK_pos : 0 < θ₂.r / θ₂.K := div_pos (hr ▸ hr_pos) hK_pos₂
    have h12 : 1 - 2 * θ₁.γ = 1 - 2 * θ₂.γ :=
      mul_right_cancel₀ hrK_pos.ne' hγ_mul
    linarith
  ext
  · exact hδ
  · exact hr
  · exact hK
  · exact hγ

/-- Nonnegativity of the monoculture $\ell_2$ objective. -/
theorem monoL2Objective_nonneg {ι : Type*} (pts : Finset ι) (Nhat bhat dhat : ι → ℝ)
    (θ : MonoParams) :
    0 ≤ monoL2Objective pts Nhat bhat dhat θ := by
  rw [monoL2Objective_def]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On exact monoculture rate observations containing at least two distinct positive population
sizes `Nhat i₁ ≠ Nhat i₂`, the monoculture $\ell_2$ objective vanishes at a positive parameter
vector `θ` if and only if `θ = θtrue`. -/
theorem monoL2Objective_eq_zero_iff {ι : Type*} (pts : Finset ι) (Nhat bhat dhat : ι → ℝ)
    {θtrue θ : MonoParams} (htrue : θtrue.IsPositive) (hθ : θ.IsPositive)
    (hexact : ∀ i ∈ pts, bhat i = bMono (Nhat i) θtrue ∧ dhat i = dMono (Nhat i) θtrue)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ pts) (hi₂ : i₂ ∈ pts)
    (hpos₁ : 0 < Nhat i₁) (hpos₂ : 0 < Nhat i₂) (hne : Nhat i₁ ≠ Nhat i₂) :
    monoL2Objective pts Nhat bhat dhat θ = 0 ↔ θ = θtrue := by
  rw [monoL2Objective_def, sum_sq_add_sq_eq_zero_iff]
  constructor
  · intro hzero
    obtain ⟨hb₁, hd₁⟩ := hzero i₁ hi₁
    obtain ⟨hb₂, hd₂⟩ := hzero i₂ hi₂
    obtain ⟨htb₁, htd₁⟩ := hexact i₁ hi₁
    obtain ⟨htb₂, htd₂⟩ := hexact i₂ hi₂
    rw [sub_eq_zero, htb₁] at hb₁
    rw [sub_eq_zero, htd₁] at hd₁
    rw [sub_eq_zero, htb₂] at hb₂
    rw [sub_eq_zero, htd₂] at hd₂
    exact monoParams_eq_of_eq_on_two_pos hθ htrue hpos₁ hpos₂ hne
      hb₁.symm hd₁.symm hb₂.symm hd₂.symm
  · rintro rfl i hi
    obtain ⟨hb, hd⟩ := hexact i hi
    simp [hb, hd]

/-- Unique global minimizer characterization for the monoculture $\ell_2$ objective on exact data
with two distinct positive sample densities. -/
theorem monoL2Objective_le_iff_eq {ι : Type*} (pts : Finset ι) (Nhat bhat dhat : ι → ℝ)
    {θtrue θ : MonoParams} (htrue : θtrue.IsPositive) (hθ : θ.IsPositive)
    (hexact : ∀ i ∈ pts, bhat i = bMono (Nhat i) θtrue ∧ dhat i = dMono (Nhat i) θtrue)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ pts) (hi₂ : i₂ ∈ pts)
    (hpos₁ : 0 < Nhat i₁) (hpos₂ : 0 < Nhat i₂) (hne : Nhat i₁ ≠ Nhat i₂) :
    monoL2Objective pts Nhat bhat dhat θ ≤ monoL2Objective pts Nhat bhat dhat θtrue ↔
      θ = θtrue := by
  have htrue_zero : monoL2Objective pts Nhat bhat dhat θtrue = 0 :=
    (monoL2Objective_eq_zero_iff pts Nhat bhat dhat htrue htrue hexact
      hi₁ hi₂ hpos₁ hpos₂ hne).mpr rfl
  rw [htrue_zero, le_zero_iff_eq_zero_of_nonneg (monoL2Objective_nonneg pts Nhat bhat dhat θ)]
  exact monoL2Objective_eq_zero_iff pts Nhat bhat dhat htrue hθ hexact
    hi₁ hi₂ hpos₁ hpos₂ hne

/-- Structural identifiability of the interspecies interaction coefficient `α`: at any strictly
positive state `(m₁, m₂)` with positive monoculture parameters `θ`, agreeing on `bCo` and `dCo`
forces `φ₁.α = φ₂.α`. -/
theorem coInterParams_alpha_eq_of_eq {θ : MonoParams} (hθ : θ.IsPositive)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {φ₁ φ₂ : CoInterParams}
    (hb : bCo m₁ m₂ θ φ₁ = bCo m₁ m₂ θ φ₂) (hd : dCo m₁ m₂ θ φ₁ = dCo m₁ m₂ θ φ₂) :
    φ₁.α = φ₂.α := by
  have hsub := congr_arg₂ (· - ·) hb hd
  rw [bCo_sub_dCo, bCo_sub_dCo] at hsub
  have hmul : (φ₁.α - φ₂.α) * ((θ.r / θ.K) * m₁ * m₂) = 0 := by
    linarith
  have hpos : 0 < (θ.r / θ.K) * m₁ * m₂ :=
    mul_pos (mul_pos (div_pos hθ.1 hθ.2) hm₁) hm₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')

/-- Structural identifiability of both interspecies parameters `(σ, α)` when `α ≠ 0`: at any
strictly positive state `(m₁, m₂)` with positive monoculture parameters `θ`, agreeing on `bCo` and
`dCo` forces `φ₁ = φ₂`. -/
theorem coInterParams_eq_of_eq_of_alpha_ne_zero {θ : MonoParams} (hθ : θ.IsPositive)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {φ₁ φ₂ : CoInterParams} (hα : φ₁.α ≠ 0)
    (hb : bCo m₁ m₂ θ φ₁ = bCo m₁ m₂ θ φ₂) (hd : dCo m₁ m₂ θ φ₁ = dCo m₁ m₂ θ φ₂) :
    φ₁ = φ₂ := by
  have hα_eq : φ₁.α = φ₂.α := coInterParams_alpha_eq_of_eq hθ hm₁ hm₂ hb hd
  have hadd := congr_arg₂ (· + ·) hb hd
  rw [bCo_add_dCo, bCo_add_dCo, hα_eq] at hadd
  have hmul : (φ₁.σ - φ₂.σ) * (2 * φ₂.α * (θ.r / θ.K) * m₁ * m₂) = 0 := by
    linarith
  have hα₂ : φ₂.α ≠ 0 := hα_eq ▸ hα
  have hnz : 2 * φ₂.α * (θ.r / θ.K) * m₁ * m₂ ≠ 0 := by
    have hpos : 0 < (θ.r / θ.K) * m₁ * m₂ :=
      mul_pos (mul_pos (div_pos hθ.1 hθ.2) hm₁) hm₂
    have h2α : 2 * φ₂.α ≠ 0 := mul_ne_zero two_ne_zero hα₂
    have hrew : 2 * φ₂.α * (θ.r / θ.K) * m₁ * m₂ =
        (2 * φ₂.α) * ((θ.r / θ.K) * m₁ * m₂) := by
      ring
    rw [hrew]
    exact mul_ne_zero h2α hpos.ne'
  have hσ : φ₁.σ = φ₂.σ := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hnz)
  ext
  · exact hσ
  · exact hα_eq

/-- Exact structural non-identifiability of the interspecies birth-death allocation weight `σ` when
`α = 0`: any two parameter vectors with `φ₁.α = 0` and `φ₂.α = 0` induce identical coculture
birth and death rates across all states and monoculture parameters. -/
theorem coInterParams_sigma_unidentifiable_of_alpha_zero {φ₁ φ₂ : CoInterParams}
    (h₁ : φ₁.α = 0) (h₂ : φ₂.α = 0) :
    ∀ m₁ m₂ θ, bCo m₁ m₂ θ φ₁ = bCo m₁ m₂ θ φ₂ ∧ dCo m₁ m₂ θ φ₁ = dCo m₁ m₂ θ φ₂ := by
  intro m₁ m₂ θ
  simp [bCo_def, dCo_def, h₁, h₂]

/-- Nonnegativity of the repaired coculture $\ell_2$ objective for species `S`. -/
theorem coL2ObjectiveS_nonneg {ι : Type*} (pts : Finset ι) (NS NR bShat dShat : ι → ℝ)
    (θS : MonoParams) (φS : CoInterParams) :
    0 ≤ coL2ObjectiveS pts NS NR bShat dShat θS φS := by
  rw [coL2ObjectiveS_def]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of the repaired coculture $\ell_2$ objective for species `R`. -/
theorem coL2ObjectiveR_nonneg {ι : Type*} (pts : Finset ι) (NS NR bRhat dRhat : ι → ℝ)
    (θR : MonoParams) (φR : CoInterParams) :
    0 ≤ coL2ObjectiveR pts NS NR bRhat dRhat θR φR := by
  rw [coL2ObjectiveR_def]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On exact coculture rate observations for species `S` with `θS.IsPositive`, `φtrue.α ≠ 0`,
and at least one strictly positive sample point `p₀ ∈ pts`, the repaired coculture objective
vanishes at `φ` if and only if `φ = φtrue`. -/
theorem coL2ObjectiveS_eq_zero_iff {ι : Type*} (pts : Finset ι)
    (NS NR bShat dShat : ι → ℝ) (θS : MonoParams) {φtrue φ : CoInterParams}
    (hθS : θS.IsPositive) (hα : φtrue.α ≠ 0)
    (hexact : ∀ p ∈ pts,
      bShat p = bCo (NS p) (NR p) θS φtrue ∧ dShat p = dCo (NS p) (NR p) θS φtrue)
    {p₀ : ι} (hp₀ : p₀ ∈ pts) (hNS : 0 < NS p₀) (hNR : 0 < NR p₀) :
    coL2ObjectiveS pts NS NR bShat dShat θS φ = 0 ↔ φ = φtrue := by
  rw [coL2ObjectiveS_def, sum_sq_add_sq_eq_zero_iff]
  constructor
  · intro hzero
    obtain ⟨hb, hd⟩ := hzero p₀ hp₀
    obtain ⟨htb, htd⟩ := hexact p₀ hp₀
    rw [sub_eq_zero, htb] at hb
    rw [sub_eq_zero, htd] at hd
    exact (coInterParams_eq_of_eq_of_alpha_ne_zero hθS hNS hNR hα hb hd).symm
  · rintro rfl p hp
    obtain ⟨hb, hd⟩ := hexact p hp
    simp [hb, hd]

/-- Unique global minimizer characterization for the repaired coculture $\ell_2$ objective for
species `S`. -/
theorem coL2ObjectiveS_le_iff_eq {ι : Type*} (pts : Finset ι)
    (NS NR bShat dShat : ι → ℝ) (θS : MonoParams) {φtrue φ : CoInterParams}
    (hθS : θS.IsPositive) (hα : φtrue.α ≠ 0)
    (hexact : ∀ p ∈ pts,
      bShat p = bCo (NS p) (NR p) θS φtrue ∧ dShat p = dCo (NS p) (NR p) θS φtrue)
    {p₀ : ι} (hp₀ : p₀ ∈ pts) (hNS : 0 < NS p₀) (hNR : 0 < NR p₀) :
    coL2ObjectiveS pts NS NR bShat dShat θS φ ≤
        coL2ObjectiveS pts NS NR bShat dShat θS φtrue ↔
      φ = φtrue := by
  have htrue_zero : coL2ObjectiveS pts NS NR bShat dShat θS φtrue = 0 :=
    (coL2ObjectiveS_eq_zero_iff pts NS NR bShat dShat θS hθS hα hexact
      hp₀ hNS hNR).mpr rfl
  rw [htrue_zero,
    le_zero_iff_eq_zero_of_nonneg (coL2ObjectiveS_nonneg pts NS NR bShat dShat θS φ)]
  exact coL2ObjectiveS_eq_zero_iff pts NS NR bShat dShat θS hθS hα hexact
    hp₀ hNS hNR

/-- On exact coculture rate observations for species `R` with `θR.IsPositive`, `φtrue.α ≠ 0`,
and at least one strictly positive sample point `p₀ ∈ pts`, the repaired coculture objective
vanishes at `φ` if and only if `φ = φtrue`. -/
theorem coL2ObjectiveR_eq_zero_iff {ι : Type*} (pts : Finset ι)
    (NS NR bRhat dRhat : ι → ℝ) (θR : MonoParams) {φtrue φ : CoInterParams}
    (hθR : θR.IsPositive) (hα : φtrue.α ≠ 0)
    (hexact : ∀ p ∈ pts,
      bRhat p = bCo (NR p) (NS p) θR φtrue ∧ dRhat p = dCo (NR p) (NS p) θR φtrue)
    {p₀ : ι} (hp₀ : p₀ ∈ pts) (hNS : 0 < NS p₀) (hNR : 0 < NR p₀) :
    coL2ObjectiveR pts NS NR bRhat dRhat θR φ = 0 ↔ φ = φtrue := by
  have hswap : coL2ObjectiveR pts NS NR bRhat dRhat θR φ =
      coL2ObjectiveS pts NR NS bRhat dRhat θR φ := rfl
  rw [hswap]
  exact coL2ObjectiveS_eq_zero_iff pts NR NS bRhat dRhat θR hθR hα hexact hp₀ hNR hNS

/-- Unique global minimizer characterization for the repaired coculture $\ell_2$ objective for
species `R`. -/
theorem coL2ObjectiveR_le_iff_eq {ι : Type*} (pts : Finset ι)
    (NS NR bRhat dRhat : ι → ℝ) (θR : MonoParams) {φtrue φ : CoInterParams}
    (hθR : θR.IsPositive) (hα : φtrue.α ≠ 0)
    (hexact : ∀ p ∈ pts,
      bRhat p = bCo (NR p) (NS p) θR φtrue ∧ dRhat p = dCo (NR p) (NS p) θR φtrue)
    {p₀ : ι} (hp₀ : p₀ ∈ pts) (hNS : 0 < NS p₀) (hNR : 0 < NR p₀) :
    coL2ObjectiveR pts NS NR bRhat dRhat θR φ ≤
        coL2ObjectiveR pts NS NR bRhat dRhat θR φtrue ↔
      φ = φtrue := by
  have htrue_zero : coL2ObjectiveR pts NS NR bRhat dRhat θR φtrue = 0 :=
    (coL2ObjectiveR_eq_zero_iff pts NS NR bRhat dRhat θR hθR hα hexact
      hp₀ hNS hNR).mpr rfl
  rw [htrue_zero,
    le_zero_iff_eq_zero_of_nonneg (coL2ObjectiveR_nonneg pts NS NR bRhat dRhat θR φ)]
  exact coL2ObjectiveR_eq_zero_iff pts NS NR bRhat dRhat θR hθR hα hexact
    hp₀ hNS hNR

/-! ### Trial-Averaged Relative $\ell_2$ Error Metric -/

/-- Trial-averaged relative $\ell_2$ parameter estimation error
`Real.sqrt (∑ i : Fin M, ((θtrue - θhat i) / θtrue) ^ 2) / M` across `M` inference trials. -/
def relL2Error {M : ℕ} (θtrue : ℝ) (θhat : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin M, ((θtrue - θhat i) / θtrue) ^ 2) / M

theorem relL2Error_def {M : ℕ} (θtrue : ℝ) (θhat : Fin M → ℝ) :
    relL2Error θtrue θhat =
      Real.sqrt (∑ i : Fin M, ((θtrue - θhat i) / θtrue) ^ 2) / M :=
  rfl

/-- Nonnegativity of the trial-averaged relative $\ell_2$ error. -/
theorem relL2Error_nonneg {M : ℕ} (θtrue : ℝ) (θhat : Fin M → ℝ) :
    0 ≤ relL2Error θtrue θhat := by
  rw [relL2Error_def]
  positivity

/-- For a positive number of trials `0 < M` and a nonzero true parameter `θtrue ≠ 0`, the relative
$\ell_2$ error vanishes if and only if every trial estimate equals `θtrue`. -/
theorem relL2Error_eq_zero_iff {M : ℕ} (hM : 0 < M) {θtrue : ℝ} (htrue : θtrue ≠ 0)
    (θhat : Fin M → ℝ) :
    relL2Error θtrue θhat = 0 ↔ ∀ i, θhat i = θtrue := by
  rw [relL2Error_def, div_eq_zero_iff]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [hM_ne, or_false,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, Finset.mem_univ,
    forall_true_left, sq_eq_zero_iff, div_eq_zero_iff, htrue, or_false,
    sub_eq_zero, eq_comm]

/-- Coordinatewise absolute error bound: for any nonzero true parameter `θtrue ≠ 0` and any
trial index `i : Fin M`, the individual error `|θtrue - θhat i|` is bounded by
`M * |θtrue| * relL2Error θtrue θhat`. -/
theorem abs_sub_le_of_relL2Error {M : ℕ} {θtrue : ℝ} (htrue : θtrue ≠ 0)
    (θhat : Fin M → ℝ) (i : Fin M) :
    |θtrue - θhat i| ≤ M * |θtrue| * relL2Error θtrue θhat := by
  have hM_pos : 0 < M := Fin.pos i
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hsingle : ((θtrue - θhat i) / θtrue) ^ 2 ≤
      ∑ j : Fin M, ((θtrue - θhat j) / θtrue) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin M ↦ ((θtrue - θhat j) / θtrue) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsqrt : |(θtrue - θhat i) / θtrue| ≤
      Real.sqrt (∑ j : Fin M, ((θtrue - θhat j) / θtrue) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsingle
  have hdiv : |θtrue - θhat i| / |θtrue| ≤ (M : ℝ) * relL2Error θtrue θhat := by
    rw [← abs_div]
    refine hsqrt.trans_eq ?_
    rw [relL2Error_def, mul_div_cancel₀ _ hM_ne]
  have habs_pos : 0 < |θtrue| := abs_pos.mpr htrue
  calc
    |θtrue - θhat i| = (|θtrue - θhat i| / |θtrue|) * |θtrue| :=
      (div_mul_cancel₀ _ habs_pos.ne').symm
    _ ≤ ((M : ℝ) * relL2Error θtrue θhat) * |θtrue| :=
      mul_le_mul_of_nonneg_right hdiv habs_pos.le
    _ = M * |θtrue| * relL2Error θtrue θhat := by ring

/-! ### Bayesian Prior, Gaussian Likelihood, and Posterior Density -/

/-- Uniform prior density on `[a, b]`, equal to `(b - a)⁻¹` on `Set.Icc a b` and `0` outside. -/
def uniformPriorDensity (a b θ : ℝ) : ℝ :=
  if θ ∈ Set.Icc a b then (b - a)⁻¹ else 0

theorem uniformPriorDensity_def (a b θ : ℝ) :
    uniformPriorDensity a b θ = if θ ∈ Set.Icc a b then (b - a)⁻¹ else 0 :=
  rfl

/-- Nonnegativity of `uniformPriorDensity` for arbitrary endpoints `a, b : ℝ`. -/
theorem uniformPriorDensity_nonneg (a b θ : ℝ) :
    0 ≤ uniformPriorDensity a b θ := by
  rw [uniformPriorDensity_def]
  split_ifs with h
  · have hab : 0 ≤ b - a := sub_nonneg.mpr (h.1.trans h.2)
    exact inv_nonneg.mpr hab
  · exact le_rfl

/-- Normalized single-observation Gaussian likelihood factor
`(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-((data - pred) ^ 2) / (2 * σ ^ 2))`
for additive Gaussian observation noise with standard deviation `σ`. -/
def gaussianLikelihoodFactor (σ data pred : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-((data - pred) ^ 2) / (2 * σ ^ 2))

theorem gaussianLikelihoodFactor_def (σ data pred : ℝ) :
    gaussianLikelihoodFactor σ data pred =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-((data - pred) ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Product Gaussian likelihood across a finite index set `I` of empirical rate observations `D`
and model predictions `F`. -/
def gaussianLikelihood {ι : Type*} (I : Finset ι) (σ : ℝ) (D F : ι → ℝ) : ℝ :=
  ∏ i ∈ I, gaussianLikelihoodFactor σ (D i) (F i)

theorem gaussianLikelihood_def {ι : Type*} (I : Finset ι) (σ : ℝ) (D F : ι → ℝ) :
    gaussianLikelihood I σ D F = ∏ i ∈ I, gaussianLikelihoodFactor σ (D i) (F i) :=
  rfl

/-- Literal single-observation Gaussian likelihood factor as printed in the source preprint,
which omits the minus sign in the exponent. -/
def gaussianLikelihoodLiteralFactor (σ data pred : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (((data - pred) ^ 2) / (2 * σ ^ 2))

theorem gaussianLikelihoodLiteralFactor_def (σ data pred : ℝ) :
    gaussianLikelihoodLiteralFactor σ data pred =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (((data - pred) ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Literal product Gaussian likelihood across `I` omitting the exponent minus sign. -/
def gaussianLikelihoodLiteral {ι : Type*} (I : Finset ι) (σ : ℝ) (D F : ι → ℝ) : ℝ :=
  ∏ i ∈ I, gaussianLikelihoodLiteralFactor σ (D i) (F i)

theorem gaussianLikelihoodLiteral_def {ι : Type*} (I : Finset ι) (σ : ℝ) (D F : ι → ℝ) :
    gaussianLikelihoodLiteral I σ D F =
      ∏ i ∈ I, gaussianLikelihoodLiteralFactor σ (D i) (F i) :=
  rfl

/-- Unnormalized Bayesian posterior density `lik * prior`. -/
def bayesPosteriorUnnorm (prior lik : ℝ) : ℝ :=
  lik * prior

theorem bayesPosteriorUnnorm_def (prior lik : ℝ) :
    bayesPosteriorUnnorm prior lik = lik * prior :=
  rfl

/-- Strict positivity of a single normalized Gaussian likelihood factor for `0 < σ`. -/
theorem gaussianLikelihoodFactor_pos {σ : ℝ} (hσ : 0 < σ) (data pred : ℝ) :
    0 < gaussianLikelihoodFactor σ data pred := by
  rw [gaussianLikelihoodFactor_def]
  positivity

/-- Strict positivity of the product Gaussian likelihood for `0 < σ`. -/
theorem gaussianLikelihood_pos {ι : Type*} (I : Finset ι) {σ : ℝ} (hσ : 0 < σ)
    (D F : ι → ℝ) :
    0 < gaussianLikelihood I σ D F := by
  rw [gaussianLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ gaussianLikelihoodFactor_pos hσ (D i) (F i)

/-- Upper bound on a single Gaussian likelihood factor by its zero-residual peak value
`(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹`. -/
theorem gaussianLikelihoodFactor_le {σ : ℝ} (hσ : 0 < σ) (data pred : ℝ) :
    gaussianLikelihoodFactor σ data pred ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
  rw [gaussianLikelihoodFactor_def]
  have hexp : Real.exp (-((data - pred) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc

/-- A single Gaussian likelihood factor attains its global peak
`(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹` if and only if `pred = data`. -/
theorem gaussianLikelihoodFactor_eq_peak_iff {σ : ℝ} (hσ : 0 < σ) (data pred : ℝ) :
    gaussianLikelihoodFactor σ data pred = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ↔
      pred = data := by
  rw [gaussianLikelihoodFactor_def]
  have hc : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≠ 0 := by positivity
  have hden : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  conv_lhs => rhs; rw [← mul_one (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹]
  rw [mul_left_cancel_iff_of_pos (lt_of_le_of_ne (by positivity) hc.symm),
    Real.exp_eq_one_iff, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hden,
    sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Upper bound on the product Gaussian likelihood across `I` by
`(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ I.card`. -/
theorem gaussianLikelihood_le_peak {ι : Type*} (I : Finset ι) {σ : ℝ} (hσ : 0 < σ)
    (D F : ι → ℝ) :
    gaussianLikelihood I σ D F ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [gaussianLikelihood_def]
  | insert a s ha ih =>
    rw [gaussianLikelihood_def, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      pow_succ', ← gaussianLikelihood_def]
    exact mul_le_mul (gaussianLikelihoodFactor_le hσ (D a) (F a)) ih
      (gaussianLikelihood_pos s hσ D F).le (by positivity)

/-- Unique maximum-likelihood characterization: for `0 < σ`, the product Gaussian likelihood
attains its global maximum `(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ I.card` if and only if
`F i = D i` for every `i ∈ I`. -/
theorem gaussianLikelihood_eq_peak_iff {ι : Type*} (I : Finset ι) {σ : ℝ} (hσ : 0 < σ)
    (D F : ι → ℝ) :
    gaussianLikelihood I σ D F = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ I.card ↔
      ∀ i ∈ I, F i = D i := by
  classical
  let c : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  have hc_pos : 0 < c := by positivity
  induction I using Finset.induction_on with
  | empty => simp [gaussianLikelihood_def]
  | insert a s ha ih =>
    rw [gaussianLikelihood_def, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      pow_succ', ← gaussianLikelihood_def, Finset.forall_mem_insert]
    have hfa_le : gaussianLikelihoodFactor σ (D a) (F a) ≤ c :=
      gaussianLikelihoodFactor_le hσ (D a) (F a)
    have hps_pos : 0 < gaussianLikelihood s σ D F :=
      gaussianLikelihood_pos s hσ D F
    have hps_le : gaussianLikelihood s σ D F ≤ c ^ s.card :=
      gaussianLikelihood_le_peak s hσ D F
    have hprod : gaussianLikelihoodFactor σ (D a) (F a) * gaussianLikelihood s σ D F =
        c * c ^ s.card ↔
        gaussianLikelihoodFactor σ (D a) (F a) = c ∧
          gaussianLikelihood s σ D F = c ^ s.card := by
      refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
      have hps_ge : c ^ s.card ≤ gaussianLikelihood s σ D F := by
        have hmul : c * c ^ s.card ≤ c * gaussianLikelihood s σ D F := by
          calc
            c * c ^ s.card
                = gaussianLikelihoodFactor σ (D a) (F a) *
                    gaussianLikelihood s σ D F := heq.symm
            _ ≤ c * gaussianLikelihood s σ D F :=
              mul_le_mul_of_nonneg_right hfa_le hps_pos.le
        exact le_of_mul_le_mul_left hmul hc_pos
      have hps_eq : gaussianLikelihood s σ D F = c ^ s.card := le_antisymm hps_le hps_ge
      have hfa_eq : gaussianLikelihoodFactor σ (D a) (F a) = c := by
        rw [hps_eq] at heq
        exact mul_right_cancel₀ (pow_pos hc_pos s.card).ne' heq
      exact ⟨hfa_eq, hps_eq⟩
    exact hprod.trans
      (and_congr (gaussianLikelihoodFactor_eq_peak_iff hσ (D a) (F a)) ih)

/-- Probability normalization of the Gaussian likelihood factor: for any `0 < σ` and mean `μ`,
`∫ x : ℝ, gaussianLikelihoodFactor σ x μ = 1`. -/
theorem integral_gaussianLikelihoodFactor_eq_one {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x : ℝ, gaussianLikelihoodFactor σ x μ = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hfun : (fun x : ℝ ↦ gaussianLikelihoodFactor σ x μ) =
      ProbabilityTheory.gaussianPDFReal μ v :=
    rfl
  rw [hfun, ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv]

/-- Lower bound on the literal Gaussian likelihood factor (without the exponent minus sign):
for `0 < σ`, `pred = data` is a global minimum rather than a maximum. -/
theorem gaussianLikelihoodLiteralFactor_ge {σ : ℝ} (hσ : 0 < σ) (data pred : ℝ) :
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≤ gaussianLikelihoodLiteralFactor σ data pred := by
  rw [gaussianLikelihoodLiteralFactor_def]
  have hexp : 1 ≤ Real.exp (((data - pred) ^ 2) / (2 * σ ^ 2)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc

/-- Unboundedness of the literal Gaussian likelihood factor (without the exponent minus sign): for
any `0 < σ`, `data : ℝ`, and bound `B : ℝ`, there exists `pred` with
`B < gaussianLikelihoodLiteralFactor σ data pred`. -/
theorem gaussianLikelihoodLiteralFactor_unbounded {σ : ℝ} (hσ : 0 < σ) (data B : ℝ) :
    ∃ pred : ℝ, B < gaussianLikelihoodLiteralFactor σ data pred := by
  set s : ℝ := Real.sqrt (2 * Real.pi * σ ^ 2)
  have hs : 0 < s := by positivity
  set M : ℝ := max B 1 * s + 1
  have hM : 0 < M := by
    have h1 : 0 < max B 1 * s := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hs
    linarith
  refine ⟨data + σ * Real.sqrt (2 * M), ?_⟩
  rw [gaussianLikelihoodLiteralFactor_def]
  have harg : ((data - (data + σ * Real.sqrt (2 * M))) ^ 2) / (2 * σ ^ 2) = M := by
    have hsq : (Real.sqrt (2 * M)) ^ 2 = 2 * M := Real.sq_sqrt (by positivity)
    calc
      ((data - (data + σ * Real.sqrt (2 * M))) ^ 2) / (2 * σ ^ 2)
          = (σ ^ 2 * (Real.sqrt (2 * M)) ^ 2) / (2 * σ ^ 2) := by ring
      _ = (σ ^ 2 * (2 * M)) / (2 * σ ^ 2) := by rw [hsq]
      _ = M := by field_simp
  rw [harg]
  have hexp : max B 1 * s < Real.exp M := by
    have hlin : M + 1 < Real.exp M := Real.add_one_lt_exp hM.ne'
    linarith
  calc
    B ≤ max B 1 := le_max_left B 1
    _ = s⁻¹ * (max B 1 * s) := by field_simp
    _ < s⁻¹ * Real.exp M := mul_lt_mul_of_pos_left hexp (inv_pos.mpr hs)

/-- Explicit witness showing the literal Gaussian likelihood factor exceeds `1` at unit noise
`σ = 1`. -/
theorem one_lt_gaussianLikelihoodLiteralFactor :
    ∃ pred : ℝ, 1 < gaussianLikelihoodLiteralFactor 1 0 pred :=
  gaussianLikelihoodLiteralFactor_unbounded zero_lt_one 0 1

/-! ### Sequential Moment-to-Least-Squares Pipeline -/

private lemma inferredCellRates_eq_of_cellMoments {n : ℕ} {dx dt : ℝ} (hdt : dt ≠ 0)
    (minCount : ℕ) (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n)
    (hcount : minCount ≤ (cellSamples dx idx samples).card)
    {rateB rateD : ℝ}
    (hmean : sampleMean (cellSamples dx idx samples) (fun s ↦ s.inc k) =
      dt * (rateB - rateD))
    (hvar : sampleVarUnbiased (cellSamples dx idx samples) (fun s ↦ s.inc k) =
      dt * (rateB + rateD)) :
    inferredCellBirthRate dx dt minCount samples idx k = rateB ∧
      inferredCellDeathRate dx dt minCount samples idx k = rateD := by
  have hnot : ¬ (cellSamples dx idx samples).card < minCount := not_lt.mpr hcount
  rw [inferredCellBirthRate_def, inferredCellDeathRate_def]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_right hnot]
  exact ⟨birthRateFromEV_eq_of_eq hdt hmean hvar, deathRateFromEV_eq_of_eq hdt hmean hvar⟩

private lemma gridCellMidpoint_pos_of_pos {n : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (idx : Fin n → ℕ) (k : Fin n) : 0 < gridCellMidpoint dx idx k := by
  rw [gridCellMidpoint_apply]
  positivity

/-- End-to-end monoculture recovery linking grid-binned moment rate estimators
(`inferredCellBirthRate`, `inferredCellDeathRate`) to monoculture $\ell_2$ minimization: when each
active cell `idx ∈ bins` meets the minimum count threshold `minCount` and exhibits exact
Lotka-Volterra monoculture mean and variance increments over step `dt ≠ 0`, minimizing
`monoL2Objective` over positive parameters uniquely recovers `θtrue` as soon as `bins` contains
two distinct cells. -/
theorem monoL2Objective_eq_zero_of_inferredCellRates_iff
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : dt ≠ 0) (minCount : ℕ)
    (samples : Finset (IncrementSample 1)) (bins : Finset (Fin 1 → ℕ))
    (hcount : ∀ idx ∈ bins, minCount ≤ (cellSamples dx idx samples).card)
    {θtrue θ : MonoParams} (htrue : θtrue.IsPositive) (hθ : θ.IsPositive)
    (hmean : ∀ idx ∈ bins,
      sampleMean (cellSamples dx idx samples) (fun s ↦ s.inc 0) =
        dt * (bMono (gridCellMidpoint dx idx 0) θtrue -
          dMono (gridCellMidpoint dx idx 0) θtrue))
    (hvar : ∀ idx ∈ bins,
      sampleVarUnbiased (cellSamples dx idx samples) (fun s ↦ s.inc 0) =
        dt * (bMono (gridCellMidpoint dx idx 0) θtrue +
          dMono (gridCellMidpoint dx idx 0) θtrue))
    {idx₁ idx₂ : Fin 1 → ℕ} (hi₁ : idx₁ ∈ bins) (hi₂ : idx₂ ∈ bins) (hne : idx₁ ≠ idx₂) :
    monoL2Objective bins
      (fun idx ↦ gridCellMidpoint dx idx 0)
      (fun idx ↦ inferredCellBirthRate dx dt minCount samples idx 0)
      (fun idx ↦ inferredCellDeathRate dx dt minCount samples idx 0) θ = 0 ↔
      θ = θtrue := by
  have hexact : ∀ idx ∈ bins,
      inferredCellBirthRate dx dt minCount samples idx 0 =
        bMono (gridCellMidpoint dx idx 0) θtrue ∧
      inferredCellDeathRate dx dt minCount samples idx 0 =
        dMono (gridCellMidpoint dx idx 0) θtrue :=
    fun idx hidx ↦ inferredCellRates_eq_of_cellMoments hdt minCount samples idx 0
      (hcount idx hidx) (hmean idx hidx) (hvar idx hidx)
  have hmid_ne : gridCellMidpoint dx idx₁ 0 ≠ gridCellMidpoint dx idx₂ 0 := by
    rw [gridCellMidpoint_apply, gridCellMidpoint_apply]
    intro heq
    have hcoord : (idx₁ 0 : ℝ) = idx₂ 0 := by
      have h1 := mul_right_cancel₀ hdx.ne' heq
      linarith
    apply hne
    ext k
    fin_cases k
    exact Nat.cast_injective hcoord
  exact monoL2Objective_eq_zero_iff bins
    (fun idx ↦ gridCellMidpoint dx idx 0)
    (fun idx ↦ inferredCellBirthRate dx dt minCount samples idx 0)
    (fun idx ↦ inferredCellDeathRate dx dt minCount samples idx 0)
    htrue hθ hexact hi₁ hi₂
    (gridCellMidpoint_pos_of_pos hdx idx₁ 0) (gridCellMidpoint_pos_of_pos hdx idx₂ 0) hmid_ne

/-- End-to-end coculture recovery for species `S` linking grid-binned moment rate estimators
to coculture $\ell_2$ minimization: on any nonempty active bin collection `bins`, exact coculture
cell means and variances uniquely recover `φtrue` whenever `φtrue.α ≠ 0`. -/
theorem coL2ObjectiveS_eq_zero_of_inferredCellRates_iff
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : dt ≠ 0) (minCount : ℕ)
    (samples : Finset (IncrementSample 2)) (bins : Finset (Fin 2 → ℕ))
    (hcount : ∀ idx ∈ bins, minCount ≤ (cellSamples dx idx samples).card)
    (θS : MonoParams) (hθS : θS.IsPositive)
    {φtrue φ : CoInterParams} (hα : φtrue.α ≠ 0)
    (hmean : ∀ idx ∈ bins,
      sampleMean (cellSamples dx idx samples) (fun s ↦ s.inc 0) =
        dt * (bCo (gridCellMidpoint dx idx 0) (gridCellMidpoint dx idx 1) θS φtrue -
          dCo (gridCellMidpoint dx idx 0) (gridCellMidpoint dx idx 1) θS φtrue))
    (hvar : ∀ idx ∈ bins,
      sampleVarUnbiased (cellSamples dx idx samples) (fun s ↦ s.inc 0) =
        dt * (bCo (gridCellMidpoint dx idx 0) (gridCellMidpoint dx idx 1) θS φtrue +
          dCo (gridCellMidpoint dx idx 0) (gridCellMidpoint dx idx 1) θS φtrue))
    {idx₀ : Fin 2 → ℕ} (hidx₀ : idx₀ ∈ bins) :
    coL2ObjectiveS bins
      (fun idx ↦ gridCellMidpoint dx idx 0)
      (fun idx ↦ gridCellMidpoint dx idx 1)
      (fun idx ↦ inferredCellBirthRate dx dt minCount samples idx 0)
      (fun idx ↦ inferredCellDeathRate dx dt minCount samples idx 0)
      θS φ = 0 ↔ φ = φtrue := by
  have hexact : ∀ idx ∈ bins,
      inferredCellBirthRate dx dt minCount samples idx 0 =
        bCo (gridCellMidpoint dx idx 0) (gridCellMidpoint dx idx 1) θS φtrue ∧
      inferredCellDeathRate dx dt minCount samples idx 0 =
        dCo (gridCellMidpoint dx idx 0) (gridCellMidpoint dx idx 1) θS φtrue :=
    fun idx hidx ↦ inferredCellRates_eq_of_cellMoments hdt minCount samples idx 0
      (hcount idx hidx) (hmean idx hidx) (hvar idx hidx)
  exact coL2ObjectiveS_eq_zero_iff bins
    (fun idx ↦ gridCellMidpoint dx idx 0)
    (fun idx ↦ gridCellMidpoint dx idx 1)
    (fun idx ↦ inferredCellBirthRate dx dt minCount samples idx 0)
    (fun idx ↦ inferredCellDeathRate dx dt minCount samples idx 0)
    θS hθS hα hexact hidx₀
    (gridCellMidpoint_pos_of_pos hdx idx₀ 0) (gridCellMidpoint_pos_of_pos hdx idx₀ 1)

/-- End-to-end coculture recovery for species `R` linking grid-binned moment rate estimators
to coculture $\ell_2$ minimization: on any nonempty active bin collection `bins`, exact coculture
cell means and variances uniquely recover `φtrue` whenever `φtrue.α ≠ 0`. -/
theorem coL2ObjectiveR_eq_zero_of_inferredCellRates_iff
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : dt ≠ 0) (minCount : ℕ)
    (samples : Finset (IncrementSample 2)) (bins : Finset (Fin 2 → ℕ))
    (hcount : ∀ idx ∈ bins, minCount ≤ (cellSamples dx idx samples).card)
    (θR : MonoParams) (hθR : θR.IsPositive)
    {φtrue φ : CoInterParams} (hα : φtrue.α ≠ 0)
    (hmean : ∀ idx ∈ bins,
      sampleMean (cellSamples dx idx samples) (fun s ↦ s.inc 1) =
        dt * (bCo (gridCellMidpoint dx idx 1) (gridCellMidpoint dx idx 0) θR φtrue -
          dCo (gridCellMidpoint dx idx 1) (gridCellMidpoint dx idx 0) θR φtrue))
    (hvar : ∀ idx ∈ bins,
      sampleVarUnbiased (cellSamples dx idx samples) (fun s ↦ s.inc 1) =
        dt * (bCo (gridCellMidpoint dx idx 1) (gridCellMidpoint dx idx 0) θR φtrue +
          dCo (gridCellMidpoint dx idx 1) (gridCellMidpoint dx idx 0) θR φtrue))
    {idx₀ : Fin 2 → ℕ} (hidx₀ : idx₀ ∈ bins) :
    coL2ObjectiveR bins
      (fun idx ↦ gridCellMidpoint dx idx 0)
      (fun idx ↦ gridCellMidpoint dx idx 1)
      (fun idx ↦ inferredCellBirthRate dx dt minCount samples idx 1)
      (fun idx ↦ inferredCellDeathRate dx dt minCount samples idx 1)
      θR φ = 0 ↔ φ = φtrue := by
  have hexact : ∀ idx ∈ bins,
      inferredCellBirthRate dx dt minCount samples idx 1 =
        bCo (gridCellMidpoint dx idx 1) (gridCellMidpoint dx idx 0) θR φtrue ∧
      inferredCellDeathRate dx dt minCount samples idx 1 =
        dCo (gridCellMidpoint dx idx 1) (gridCellMidpoint dx idx 0) θR φtrue :=
    fun idx hidx ↦ inferredCellRates_eq_of_cellMoments hdt minCount samples idx 1
      (hcount idx hidx) (hmean idx hidx) (hvar idx hidx)
  exact coL2ObjectiveR_eq_zero_iff bins
    (fun idx ↦ gridCellMidpoint dx idx 0)
    (fun idx ↦ gridCellMidpoint dx idx 1)
    (fun idx ↦ inferredCellBirthRate dx dt minCount samples idx 1)
    (fun idx ↦ inferredCellDeathRate dx dt minCount samples idx 1)
    θR hθR hα hexact hidx₀
    (gridCellMidpoint_pos_of_pos hdx idx₀ 0) (gridCellMidpoint_pos_of_pos hdx idx₀ 1)

/-! ### Prostate Cancer Cell Line Benchmark Witnesses and Errata Counterexamples -/

/-- Monoculture Lotka-Volterra parameters for the drug-sensitive prostate cancer cell line PC3
(`δ_S = 0.3784`, `r_S = 0.293`, `K_S = 843`, `γ_S = 0.5`). -/
def pc3SensitiveMono : MonoParams :=
  ⟨0.3784, 0.293, 843, 0.5⟩

/-- Monoculture Lotka-Volterra parameters for the drug-resistant prostate cancer cell line PC3
(`δ_R = 0.3396`, `r_R = 0.363`, `K_R = 2217`, `γ_R = 0.5`). -/
def pc3ResistantMono : MonoParams :=
  ⟨0.3396, 0.363, 2217, 0.5⟩

/-- Coculture interspecies parameters for the drug-sensitive prostate cancer cell line PC3
(`σ_S = 0.5`, `α_S = 0.027`). -/
def pc3SensitiveCo : CoInterParams :=
  ⟨0.5, 0.027⟩

/-- Coculture interspecies parameters for the drug-resistant prostate cancer cell line PC3
(`σ_R = 0.5`, `α_R = 0.159`). -/
def pc3ResistantCo : CoInterParams :=
  ⟨0.5, 0.159⟩

/-- All four PC3 prostate cancer parameter vectors satisfy domain admissibility. -/
theorem pc3_params_isAdmissible :
    pc3SensitiveMono.IsAdmissible ∧ pc3ResistantMono.IsAdmissible ∧
      pc3SensitiveCo.IsAdmissible ∧ pc3ResistantCo.IsAdmissible := by
  simp [pc3SensitiveMono, pc3ResistantMono, pc3SensitiveCo, pc3ResistantCo]
  norm_num

/-- Non-degenerate benchmark witness on the PC3 parameter set: exact monoculture and coculture
rate evaluations on two positive states uniquely identify `pc3SensitiveMono` and
`pc3SensitiveCo`. -/
theorem pc3_sequential_identifiability_witness :
    let pts : Finset (Fin 2) := Finset.univ
    let Nmono : Fin 2 → ℝ := ![100, 200]
    let NS : Fin 2 → ℝ := ![100, 300]
    let NR : Fin 2 → ℝ := ![200, 400]
    (∀ θ : MonoParams, θ.IsPositive →
      (monoL2Objective pts Nmono
        (fun i ↦ bMono (Nmono i) pc3SensitiveMono)
        (fun i ↦ dMono (Nmono i) pc3SensitiveMono) θ = 0 ↔ θ = pc3SensitiveMono)) ∧
    (∀ φ : CoInterParams,
      (coL2ObjectiveS pts NS NR
        (fun p ↦ bCo (NS p) (NR p) pc3SensitiveMono pc3SensitiveCo)
        (fun p ↦ dCo (NS p) (NR p) pc3SensitiveMono pc3SensitiveCo)
        pc3SensitiveMono φ = 0 ↔ φ = pc3SensitiveCo)) := by
  intro pts Nmono NS NR
  have hposS : pc3SensitiveMono.IsPositive := pc3_params_isAdmissible.1.isPositive
  have hαS : pc3SensitiveCo.α ≠ 0 := by norm_num [pc3SensitiveCo]
  refine ⟨fun θ hθ ↦ ?_, fun φ ↦ ?_⟩
  · exact monoL2Objective_eq_zero_iff pts Nmono
      (fun i ↦ bMono (Nmono i) pc3SensitiveMono)
      (fun i ↦ dMono (Nmono i) pc3SensitiveMono)
      hposS hθ (fun _ _ ↦ ⟨rfl, rfl⟩)
      (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
      (by norm_num [Nmono]) (by norm_num [Nmono]) (by norm_num [Nmono])
  · exact coL2ObjectiveS_eq_zero_iff pts NS NR
      (fun p ↦ bCo (NS p) (NR p) pc3SensitiveMono pc3SensitiveCo)
      (fun p ↦ dCo (NS p) (NR p) pc3SensitiveMono pc3SensitiveCo)
      pc3SensitiveMono hposS hαS (fun _ _ ↦ ⟨rfl, rfl⟩)
      (Finset.mem_univ (0 : Fin 2)) (by norm_num [NS]) (by norm_num [NR])

/-- Counterexample witness on the PC3 parameter set showing that the literal coculture objective
`coL2ObjectiveLiteralS` (which substitutes `pc3ResistantMono` into `dCo`) fails to vanish at the
true interspecies parameters `pc3SensitiveCo`. -/
theorem coL2ObjectiveLiteralS_pc3_ne_zero :
    let pts : Finset Unit := {()}
    let NS : Unit → ℝ := fun _ ↦ 100
    let NR : Unit → ℝ := fun _ ↦ 200
    0 < coL2ObjectiveLiteralS pts NS NR
      (fun p ↦ bCo (NS p) (NR p) pc3SensitiveMono pc3SensitiveCo)
      (fun p ↦ dCo (NS p) (NR p) pc3SensitiveMono pc3SensitiveCo)
      pc3SensitiveMono pc3ResistantMono pc3SensitiveCo := by
  simp only [coL2ObjectiveLiteralS_def, Finset.sum_singleton, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)
  norm_num [dCo_def, pc3SensitiveMono, pc3ResistantMono, pc3SensitiveCo]

/-- Counterexample witness on the PC3 parameter set showing that the literal coculture objective
`coL2ObjectiveLiteralR` (which passes unswapped `(NS, NR)` arguments to `bCo` and `dCo`) fails to
vanish at the true interspecies parameters `pc3ResistantCo`. -/
theorem coL2ObjectiveLiteralR_pc3_ne_zero :
    let pts : Finset Unit := {()}
    let NS : Unit → ℝ := fun _ ↦ 100
    let NR : Unit → ℝ := fun _ ↦ 200
    0 < coL2ObjectiveLiteralR pts NS NR
      (fun p ↦ bCo (NR p) (NS p) pc3ResistantMono pc3ResistantCo)
      (fun p ↦ dCo (NR p) (NS p) pc3ResistantMono pc3ResistantCo)
      pc3ResistantMono pc3ResistantCo := by
  simp only [coL2ObjectiveLiteralR_def, Finset.sum_singleton]
  refine add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)) (sq_pos_of_ne_zero (sub_ne_zero.mpr ?_))
  · norm_num [bCo_def, pc3ResistantMono, pc3ResistantCo]
  · norm_num [dCo_def, pc3ResistantMono, pc3ResistantCo]

end Papers.arxiv_2410_09041
