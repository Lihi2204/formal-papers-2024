module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaputoIVP
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

/-!
# AMR Reversal Model Formulation, Thresholds, Lyapunov Operators, and Stability Definitions

Formalizes the antimicrobial resistance (AMR) plasmid-reversal model of Builes, Romero-Leiton,
and Valencia (`arXiv:2411.05235v1`, Section 2, Section 3.1, and Appendix A.1):

1. **Coupled sensitive–resistant system and reduced vector fields**: coupled 2D sensitive/resistant
   drifts `amrSensitiveDrift` and `amrResistantDrift` (`\eqref{model-gen}`), reduced deterministic
   and fractional drift
   `amrDrift N μ γ β ε R = β * (R / (1 + ε * R)) * (N - R) - (γ + μ) * R` (`\eqref{model-det}`,
   `\eqref{model-fra}`), and stochastic dispersion
   `amrVolatility N ε σ R = σ * (R / (1 + ε * R)) * (N - R)` (`\eqref{model-stoc}`).
2. **Reproduction thresholds and Lyapunov operators (Table 2)**:
   `detThreshold` ($\mathcal{K}_0^d$), `stochThreshold` ($\mathcal{K}_0^s$),
   `fracThreshold` ($\mathcal{K}_0^f$), and the operators `detLyapunovOp` ($L_d$),
   `stochLyapunovOp` ($L_s$), and `fracLyapunovOp` ($L_f$).
3. **Equilibria and persistence levels**: `detEndemicEquilibrium` ($\xi_d$),
   `fracEndemicEquilibrium` ($\xi_f$), the repaired stochastic persistence level
   `stochPersistenceLevel` ($\xi_s$), and the printed expression `stochPersistenceLevelPrinted`
   from `main.tex:377`.
4. **Equilibrium and stability definitions (Appendix A.1)**: `SolvesODE`, `IsODEEquilibrium`,
   `IsODEStable`, `IsODEAsymptoticallyStable`, `IsODEGloballyAsymptoticallyStable`,
   `ExistsSDESolutionOn`, `IsSDEEquilibrium`, `IsSDEStableInProb`,
   `IsSDEAsymptoticallyStableInProb`, `IsSDEGloballyAsymptoticallyStableInProb`,
   `IsCaputoEquilibrium`, `IsCaputoStable`, `IsCaputoAsymptoticallyStable`, and
   `IsCaputoGloballyAsymptoticallyStable`.

## Main declarations

* `Papers.arxiv_2411_05235.amrSensitiveDrift`, `Papers.arxiv_2411_05235.amrResistantDrift`,
  `Papers.arxiv_2411_05235.amrDrift`, `Papers.arxiv_2411_05235.amrVolatility`
* `Papers.arxiv_2411_05235.detThreshold`, `Papers.arxiv_2411_05235.stochThreshold`,
  `Papers.arxiv_2411_05235.fracThreshold`
* `Papers.arxiv_2411_05235.detLyapunovOp`, `Papers.arxiv_2411_05235.stochLyapunovOp`,
  `Papers.arxiv_2411_05235.fracLyapunovOp`
* `Papers.arxiv_2411_05235.detEndemicEquilibrium`,
  `Papers.arxiv_2411_05235.fracEndemicEquilibrium`,
  `Papers.arxiv_2411_05235.stochPersistenceLevel`,
  `Papers.arxiv_2411_05235.stochPersistenceLevelPrinted`
* `Papers.arxiv_2411_05235.SolvesODE`, `Papers.arxiv_2411_05235.IsODEEquilibrium`,
  `Papers.arxiv_2411_05235.IsODEStable`, `Papers.arxiv_2411_05235.IsODEAsymptoticallyStable`,
  `Papers.arxiv_2411_05235.IsODEGloballyAsymptoticallyStable`
* `Papers.arxiv_2411_05235.ExistsSDESolutionOn`, `Papers.arxiv_2411_05235.IsSDEEquilibrium`,
  `Papers.arxiv_2411_05235.IsSDEStableInProb`,
  `Papers.arxiv_2411_05235.IsSDEAsymptoticallyStableInProb`,
  `Papers.arxiv_2411_05235.IsSDEGloballyAsymptoticallyStableInProb`
* `Papers.arxiv_2411_05235.IsCaputoEquilibrium`, `Papers.arxiv_2411_05235.IsCaputoStable`,
  `Papers.arxiv_2411_05235.IsCaputoAsymptoticallyStable`,
  `Papers.arxiv_2411_05235.IsCaputoGloballyAsymptoticallyStable`

## Source correspondence

`main.tex` (`arXiv:2411.05235v1`):
* Equations `\eqref{model-gen}`, `\eqref{model-det}`, `\eqref{model-stoc}`, `\eqref{model-fra}`
  (`main.tex:85-118`): `amrSensitiveDrift`, `amrResistantDrift`, `amrDrift`, `amrVolatility`.
* Table 2 (`main.tex:131-143`): `detThreshold`, `stochThreshold`, `fracThreshold`,
  `detLyapunovOp`, `stochLyapunovOp`, `fracLyapunovOp`.
* Equations `\eqref{eq-det}`, `\eqref{eq-fra}` (`main.tex:151-153`, `277`, `435-437`):
  `detEndemicEquilibrium`, `fracEndemicEquilibrium`, `isODEEquilibrium_amrDrift_iff`,
  `isSDEEquilibrium_amrDrift_iff`, `isCaputoEquilibrium_amrDrift_iff`.
* Persistence level formula (`main.tex:377`): `stochPersistenceLevel` (repaired signs) and
  `stochPersistenceLevelPrinted` (verbatim printed expression).
* Appendix A.1 Definitions (`main.tex:827-891`): `IsODEEquilibrium`, `IsODEStable`,
  `IsODEAsymptoticallyStable`, `IsODEGloballyAsymptoticallyStable`, `IsSDEEquilibrium`,
  `IsSDEStableInProb`, `IsSDEAsymptoticallyStableInProb`,
  `IsSDEGloballyAsymptoticallyStableInProb`, `IsCaputoEquilibrium`, `IsCaputoStable`,
  `IsCaputoAsymptoticallyStable`, `IsCaputoGloballyAsymptoticallyStable`.

## Formalization Notes

* In `main.tex:377` (Theorem ), the formula for $\xi_s$ is printed with
  $-\sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}$ in the numerator and $+\epsilon\sqrt{\cdots}$ in the
  denominator, making $\xi_s < 0 \notin (0, N)$ whenever $\mathcal{K}_0^s > 1$.
  `stochPersistenceLevel` uses the positive-root signs $+\sqrt{\cdots}$ in the numerator and
  $-\epsilon\sqrt{\cdots}$ in the denominator, while `stochPersistenceLevelPrinted` preserves the
  verbatim formula for disproof in `Papers/arxiv_2411_05235/Errata.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_05235

/-! ### 1. Model Vector Fields, Thresholds, and Lyapunov Operators -/

section ModelDefinitions

/-- Sensitive-bacteria rate of change in the coupled 2D AMR system `\eqref{model-gen}`:
$\frac{dS}{dt} = \mu(N - S) + \gamma R - \beta \frac{R}{1 + \epsilon R} S$. -/
def amrSensitiveDrift (N μ γ β ε S R : ℝ) : ℝ :=
  μ * (N - S) + γ * R - β * (R / (1 + ε * R)) * S

/-- Definitional unfolding of `amrSensitiveDrift`. -/
lemma amrSensitiveDrift_def (N μ γ β ε : ℝ) :
    amrSensitiveDrift N μ γ β ε =
      fun S R ↦ μ * (N - S) + γ * R - β * (R / (1 + ε * R)) * S := by rfl

/-- Evaluation formula for `amrSensitiveDrift`. -/
@[simp, grind =]
lemma amrSensitiveDrift_apply (N μ γ β ε S R : ℝ) :
    amrSensitiveDrift N μ γ β ε S R =
      μ * (N - S) + γ * R - β * (R / (1 + ε * R)) * S := by rfl

/-- Resistant-bacteria rate of change in the coupled 2D AMR system `\eqref{model-gen}`:
$\frac{dR}{dt} = \beta \frac{R}{1 + \epsilon R} S - (\gamma + \mu) R$. -/
def amrResistantDrift (μ γ β ε S R : ℝ) : ℝ :=
  β * (R / (1 + ε * R)) * S - (γ + μ) * R

/-- Definitional unfolding of `amrResistantDrift`. -/
lemma amrResistantDrift_def (μ γ β ε : ℝ) :
    amrResistantDrift μ γ β ε =
      fun S R ↦ β * (R / (1 + ε * R)) * S - (γ + μ) * R := by rfl

/-- Evaluation formula for `amrResistantDrift`. -/
@[simp, grind =]
lemma amrResistantDrift_apply (μ γ β ε S R : ℝ) :
    amrResistantDrift μ γ β ε S R =
      β * (R / (1 + ε * R)) * S - (γ + μ) * R := by rfl

/-- Total-population balance law for `\eqref{model-gen}`:
$\frac{dS}{dt} + \frac{dR}{dt} = \mu(N - (S + R))$. -/
theorem amrSensitiveDrift_add_amrResistantDrift (N μ γ β ε S R : ℝ) :
    amrSensitiveDrift N μ γ β ε S R + amrResistantDrift μ γ β ε S R = μ * (N - (S + R)) := by
  simp only [amrSensitiveDrift_apply, amrResistantDrift_apply]
  ring

/-- Deterministic and fractional AMR plasmid-reversal drift field
$b(R) = \beta \frac{R}{1 + \epsilon R}(N - R) - (\gamma + \mu)R$. -/
def amrDrift (N μ γ β ε R : ℝ) : ℝ :=
  β * (R / (1 + ε * R)) * (N - R) - (γ + μ) * R

/-- Definitional unfolding of `amrDrift`. -/
lemma amrDrift_def (N μ γ β ε : ℝ) :
    amrDrift N μ γ β ε = fun R ↦ β * (R / (1 + ε * R)) * (N - R) - (γ + μ) * R := by rfl

/-- Evaluation formula for `amrDrift`. -/
@[simp, grind =]
lemma amrDrift_apply (N μ γ β ε R : ℝ) :
    amrDrift N μ γ β ε R = β * (R / (1 + ε * R)) * (N - R) - (γ + μ) * R := by rfl

/-- Evaluation of `amrDrift` at `R = 0`. -/
@[grind =]
lemma amrDrift_zero (N μ γ β ε : ℝ) : amrDrift N μ γ β ε 0 = 0 := by
  simp [amrDrift_apply]

/-- Evaluation of `amrDrift` at `R = N`. -/
@[grind =]
lemma amrDrift_at_N (N μ γ β ε : ℝ) : amrDrift N μ γ β ε N = -((γ + μ) * N) := by
  simp [amrDrift_apply]

/-- Stochastic volatility coefficient
$\sigma_{\mathrm{diff}}(R) = \sigma \frac{R}{1 + \epsilon R}(N - R)$. -/
def amrVolatility (N ε σ R : ℝ) : ℝ :=
  σ * (R / (1 + ε * R)) * (N - R)

/-- Definitional unfolding of `amrVolatility`. -/
lemma amrVolatility_def (N ε σ : ℝ) :
    amrVolatility N ε σ = fun R ↦ σ * (R / (1 + ε * R)) * (N - R) := by rfl

/-- Evaluation formula for `amrVolatility`. -/
@[simp, grind =]
lemma amrVolatility_apply (N ε σ R : ℝ) :
    amrVolatility N ε σ R = σ * (R / (1 + ε * R)) * (N - R) := by rfl

/-- Evaluation of `amrVolatility` at `R = 0`. -/
@[grind =]
lemma amrVolatility_zero (N ε σ : ℝ) : amrVolatility N ε σ 0 = 0 := by
  simp [amrVolatility_apply]

/-- Evaluation of `amrVolatility` at `R = N`. -/
@[grind =]
lemma amrVolatility_at_N (N ε σ : ℝ) : amrVolatility N ε σ N = 0 := by
  simp [amrVolatility_apply]

/-- Deterministic threshold parameter $\mathcal{K}_0^d := \frac{\beta N}{\gamma + \mu}$. -/
def detThreshold (N μ γ β : ℝ) : ℝ :=
  β * N / (γ + μ)

/-- Definitional unfolding of `detThreshold`. -/
lemma detThreshold_def (N μ γ β : ℝ) : detThreshold N μ γ β = β * N / (γ + μ) := by rfl

/-- Stochastic threshold parameter
$\mathcal{K}_0^s := \frac{\beta N}{\gamma + \mu} - \frac{\sigma^2 N^2}{2(\gamma + \mu)}$. -/
def stochThreshold (N μ γ β σ : ℝ) : ℝ :=
  β * N / (γ + μ) - σ ^ 2 * N ^ 2 / (2 * (γ + μ))

/-- Definitional unfolding of `stochThreshold`. -/
lemma stochThreshold_def (N μ γ β σ : ℝ) :
    stochThreshold N μ γ β σ = β * N / (γ + μ) - σ ^ 2 * N ^ 2 / (2 * (γ + μ)) := by rfl

/-- Fractional threshold parameter $\mathcal{K}_0^f := \frac{\beta N}{\gamma + \mu}$. -/
def fracThreshold (N μ γ β : ℝ) : ℝ :=
  β * N / (γ + μ)

/-- Definitional unfolding of `fracThreshold`. -/
lemma fracThreshold_def (N μ γ β : ℝ) : fracThreshold N μ γ β = β * N / (γ + μ) := by rfl

/-- Deterministic Lyapunov operator $(L_d V)(R) := b(R)\,V'(R)$. -/
def detLyapunovOp (N μ γ β ε : ℝ) (V : ℝ → ℝ) (R : ℝ) : ℝ :=
  amrDrift N μ γ β ε R * deriv V R

/-- Definitional unfolding of `detLyapunovOp`. -/
lemma detLyapunovOp_def (N μ γ β ε : ℝ) (V : ℝ → ℝ) :
    detLyapunovOp N μ γ β ε V = fun R ↦ amrDrift N μ γ β ε R * deriv V R := by rfl

/-- Evaluation formula for `detLyapunovOp`. -/
@[simp, grind =]
lemma detLyapunovOp_apply (N μ γ β ε : ℝ) (V : ℝ → ℝ) (R : ℝ) :
    detLyapunovOp N μ γ β ε V R = amrDrift N μ γ β ε R * deriv V R := by rfl

/-- Stochastic Lyapunov generator
$(L_s V)(R) := (L_d V)(R) + \frac{1}{2}\,\sigma_{\mathrm{diff}}(R)^2\,V''(R)$. -/
def stochLyapunovOp (N μ γ β ε σ : ℝ) (V : ℝ → ℝ) (R : ℝ) : ℝ :=
  detLyapunovOp N μ γ β ε V R + (1 / 2 : ℝ) * (amrVolatility N ε σ R) ^ 2 * deriv (deriv V) R

/-- Definitional unfolding of `stochLyapunovOp`. -/
lemma stochLyapunovOp_def (N μ γ β ε σ : ℝ) (V : ℝ → ℝ) :
    stochLyapunovOp N μ γ β ε σ V = fun R ↦
      detLyapunovOp N μ γ β ε V R +
        (1 / 2 : ℝ) * (amrVolatility N ε σ R) ^ 2 * deriv (deriv V) R := by rfl

/-- Evaluation formula for `stochLyapunovOp`. -/
@[simp, grind =]
lemma stochLyapunovOp_apply (N μ γ β ε σ : ℝ) (V : ℝ → ℝ) (R : ℝ) :
    stochLyapunovOp N μ γ β ε σ V R =
      detLyapunovOp N μ γ β ε V R +
        (1 / 2 : ℝ) * (amrVolatility N ε σ R) ^ 2 * deriv (deriv V) R := by rfl

/-- Fractional Caputo Lyapunov operator $(L_f V)(t) := ({}^C D_{0^+}^\alpha V)(t)$. -/
def fracLyapunovOp (α : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.caputoDeriv α 0 V t

/-- Definitional unfolding of `fracLyapunovOp`. -/
lemma fracLyapunovOp_def (α : ℝ) (V : ℝ → ℝ) :
    fracLyapunovOp α V = fun t ↦ MeasureTheory.caputoDeriv α 0 V t := by rfl

/-- Evaluation formula for `fracLyapunovOp`. -/
@[simp, grind =]
lemma fracLyapunovOp_apply (α : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    fracLyapunovOp α V t = MeasureTheory.caputoDeriv α 0 V t := by rfl

/-- Non-trivial deterministic endemic equilibrium
$\xi_d := \frac{\beta N - \gamma - \mu}{\beta + \epsilon(\gamma + \mu)}$. -/
def detEndemicEquilibrium (N μ γ β ε : ℝ) : ℝ :=
  (β * N - γ - μ) / (β + ε * (γ + μ))

/-- Definitional unfolding of `detEndemicEquilibrium`. -/
lemma detEndemicEquilibrium_def (N μ γ β ε : ℝ) :
    detEndemicEquilibrium N μ γ β ε = (β * N - γ - μ) / (β + ε * (γ + μ)) := by rfl

/-- Non-trivial fractional endemic equilibrium
$\xi_f := \frac{\beta N - \gamma - \mu}{\beta + \epsilon(\gamma + \mu)}$. -/
def fracEndemicEquilibrium (N μ γ β ε : ℝ) : ℝ :=
  (β * N - γ - μ) / (β + ε * (γ + μ))

/-- Definitional unfolding of `fracEndemicEquilibrium`. -/
lemma fracEndemicEquilibrium_def (N μ γ β ε : ℝ) :
    fracEndemicEquilibrium N μ γ β ε = (β * N - γ - μ) / (β + ε * (γ + μ)) := by rfl

/-- Repaired stochastic persistence level
$\xi_s := (\sigma^2 N - \beta + \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}) /
  (\sigma^2 + \epsilon\beta - \epsilon\sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)})$. -/
def stochPersistenceLevel (N μ γ β ε σ : ℝ) : ℝ :=
  (σ ^ 2 * N - β + Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) /
    (σ ^ 2 + ε * β - ε * Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ)))

/-- Definitional unfolding of `stochPersistenceLevel`. -/
lemma stochPersistenceLevel_def (N μ γ β ε σ : ℝ) :
    stochPersistenceLevel N μ γ β ε σ =
      (σ ^ 2 * N - β + Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) /
        (σ ^ 2 + ε * β - ε * Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) := by rfl

/-- Verbatim printed persistence expression from `main.tex:377`, with $-\sqrt{\cdots}$ in the
numerator and $+\epsilon\sqrt{\cdots}$ in the denominator. -/
def stochPersistenceLevelPrinted (N μ γ β ε σ : ℝ) : ℝ :=
  (σ ^ 2 * N - β - Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) /
    (σ ^ 2 + ε * β + ε * Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ)))

/-- Definitional unfolding of `stochPersistenceLevelPrinted`. -/
lemma stochPersistenceLevelPrinted_def (N μ γ β ε σ : ℝ) :
    stochPersistenceLevelPrinted N μ γ β ε σ =
      (σ ^ 2 * N - β - Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) /
        (σ ^ 2 + ε * β + ε * Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) := by rfl

end ModelDefinitions

/-! ### 2. Algebraic Factorization and Equilibrium Identities -/

section AlgebraicProperties

/-- Exact factorization of `amrDrift` around `detEndemicEquilibrium`:
`amrDrift N μ γ β ε R = R * ((β + ε * (γ + μ)) / (1 + ε * R)) * (ξ_d - R)`
whenever `1 + ε * R ≠ 0` and `β + ε * (γ + μ) ≠ 0`. -/
lemma amrDrift_eq_mul_sub_endemic {N μ γ β ε R : ℝ}
    (h1 : 1 + ε * R ≠ 0) (h2 : β + ε * (γ + μ) ≠ 0) :
    amrDrift N μ γ β ε R =
      R * ((β + ε * (γ + μ)) / (1 + ε * R)) * (detEndemicEquilibrium N μ γ β ε - R) := by
  rw [amrDrift_apply, detEndemicEquilibrium_def]
  apply mul_right_cancel₀ h1
  apply mul_right_cancel₀ h2
  calc (β * (R / (1 + ε * R)) * (N - R) - (γ + μ) * R) * (1 + ε * R) * (β + ε * (γ + μ))
      = (β * (R / (1 + ε * R) * (1 + ε * R)) * (N - R) - (γ + μ) * R * (1 + ε * R)) *
          (β + ε * (γ + μ)) := by ring
    _ = (β * R * (N - R) - (γ + μ) * R * (1 + ε * R)) * (β + ε * (γ + μ)) := by
        rw [div_mul_cancel₀ _ h1]
    _ = R * (β + ε * (γ + μ)) * ((β * N - γ - μ) - R * (β + ε * (γ + μ))) := by ring
    _ = R * ((β + ε * (γ + μ)) / (1 + ε * R) * (1 + ε * R)) *
          ((β * N - γ - μ) / (β + ε * (γ + μ)) * (β + ε * (γ + μ)) - R * (β + ε * (γ + μ))) := by
        rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
    _ = R * ((β + ε * (γ + μ)) / (1 + ε * R)) *
          ((β * N - γ - μ) / (β + ε * (γ + μ)) - R) * (1 + ε * R) * (β + ε * (γ + μ)) := by ring

/-- `amrDrift` vanishes at `detEndemicEquilibrium` whenever `1 + ε * ξ_d ≠ 0`. -/
lemma amrDrift_detEndemicEquilibrium {N μ γ β ε : ℝ}
    (h1 : 1 + ε * detEndemicEquilibrium N μ γ β ε ≠ 0) (h2 : β + ε * (γ + μ) ≠ 0) :
    amrDrift N μ γ β ε (detEndemicEquilibrium N μ γ β ε) = 0 := by
  rw [amrDrift_eq_mul_sub_endemic h1 h2, sub_self, mul_zero]

/-- Derivative of `amrDrift` at `R = 0` equals `β * N - (γ + μ)`. -/
lemma hasDerivAt_amrDrift_zero (N μ γ β ε : ℝ) :
    HasDerivAt (amrDrift N μ γ β ε) (β * N - (γ + μ)) 0 := by
  have hden : HasDerivAt (fun R : ℝ ↦ 1 + ε * R) ε 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul ε).const_add 1
  have h1 : (1 + ε * (0 : ℝ)) ≠ 0 := by norm_num
  have hquot : HasDerivAt (fun R : ℝ ↦ R / (1 + ε * R)) 1 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div hden h1).congr_deriv (by norm_num)
  have hsub : HasDerivAt (fun R : ℝ ↦ N - R) (-1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_sub N).congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun R : ℝ ↦ β * (R / (1 + ε * R)) * (N - R)) (β * N) 0 :=
    (((hquot.const_mul β).mul hsub)).congr_deriv (by ring)
  have hlin : HasDerivAt (fun R : ℝ ↦ (γ + μ) * R) (γ + μ) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul (γ + μ)).congr_deriv (by ring)
  rw [amrDrift_def]
  exact hprod.sub hlin

/-- When `N > 0`, `μ > 0`, `γ ≥ 0`, `β > 0`, `ε ≥ 0`, and `detThreshold N μ γ β > 1`, the endemic
equilibrium `detEndemicEquilibrium N μ γ β ε` lies strictly inside `(0, N)`. -/
lemma detEndemicEquilibrium_mem_Ioo {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hK : 1 < detThreshold N μ γ β) :
    detEndemicEquilibrium N μ γ β ε ∈ Ioo 0 N := by
  have hgm : 0 < γ + μ := by linarith
  have hden : 0 < β + ε * (γ + μ) := by positivity
  have hβN : γ + μ < β * N := by
    rw [detThreshold_def, one_lt_div hgm] at hK
    exact hK
  rw [mem_Ioo, detEndemicEquilibrium_def]
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_iff₀ hden]
  have hεN : 0 ≤ N * (ε * (γ + μ)) := by positivity
  linarith

/-- Characterization of when `fracEndemicEquilibrium < fracThreshold`: this holds iff
`(β * N - γ - μ) / (β * N) - β / (γ + μ) < ε` (under standing parameter positivity). -/
lemma fracEndemicEquilibrium_lt_fracThreshold_iff {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hε : 0 ≤ ε) :
    fracEndemicEquilibrium N μ γ β ε < fracThreshold N μ γ β ↔
      (β * N - γ - μ) / (β * N) - β / (γ + μ) < ε := by
  have hgm : 0 < γ + μ := by linarith
  have hden : 0 < β + ε * (γ + μ) := by positivity
  have hβN : 0 < β * N := mul_pos hβ hN
  rw [fracEndemicEquilibrium_def, fracThreshold_def, div_lt_div_iff₀ hden hgm]
  constructor
  · intro h
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hβN, add_mul, div_mul_eq_mul_div]
    have h3 : (β * N - γ - μ) * (γ + μ) < (ε * (β * N) + β * (β * N) / (γ + μ)) * (γ + μ) := by
      have hmul : (ε * (β * N) + β * (β * N) / (γ + μ)) * (γ + μ) =
          β * N * (β + ε * (γ + μ)) := by
        field_simp
        ring
      linarith
    exact lt_of_mul_lt_mul_right h3 hgm.le
  · intro h
    have hmul : (ε * (β * N) + β * (β * N) / (γ + μ)) * (γ + μ) =
        β * N * (β + ε * (γ + μ)) := by
      field_simp
      ring
    rw [← hmul]
    refine mul_lt_mul_of_pos_right ?_ hgm
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hβN] at h
    have h2 : (ε + β / (γ + μ)) * (β * N) = ε * (β * N) + β * (β * N) / (γ + μ) := by
      rw [add_mul, div_mul_eq_mul_div]
    linarith

/-- When `stochThreshold N μ γ β σ > 1`, the discriminant `β^2 - 2 σ^2 (γ + μ)` strictly exceeds
`(β - σ^2 N)^2` and `stochPersistenceLevel N μ γ β ε σ` lies strictly in `(0, N)`. -/
lemma stochPersistenceLevel_mem_Ioo {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) :
    stochPersistenceLevel N μ γ β ε σ ∈ Ioo 0 N := by
  have hgm : 0 < γ + μ := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hK' : γ + μ + (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 < β * N := by
    rw [stochThreshold_def] at hK
    have h2gm : 0 < 2 * (γ + μ) := by linarith
    have hmul : 1 * (2 * (γ + μ)) < (β * N / (γ + μ) - σ ^ 2 * N ^ 2 / (2 * (γ + μ))) *
        (2 * (γ + μ)) := by
      gcongr
    have hrew : (β * N / (γ + μ) - σ ^ 2 * N ^ 2 / (2 * (γ + μ))) * (2 * (γ + μ)) =
        2 * (β * N) - σ ^ 2 * N ^ 2 := by
      field_simp
    linarith
  have hβ : 0 < β := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 := by positivity
    have : 0 < β * N := by linarith
    exact pos_of_mul_pos_left this hN.le
  let D : ℝ := β ^ 2 - 2 * σ ^ 2 * (γ + μ)
  have hD_gt : (β - σ ^ 2 * N) ^ 2 < D := by
    dsimp [D]
    nlinarith
  have hD_pos : 0 < D := lt_of_le_of_lt (sq_nonneg _) hD_gt
  have hsqrt_gt : |β - σ ^ 2 * N| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
  have hsqrt_lt_β : Real.sqrt D < β := by
    rw [← Real.sqrt_sq hβ.le]
    apply Real.sqrt_lt_sqrt hD_pos.le
    dsimp [D]
    nlinarith
  have hnum_pos : 0 < σ ^ 2 * N - β + Real.sqrt D := by
    have h1 : β - σ ^ 2 * N ≤ |β - σ ^ 2 * N| := le_abs_self _
    linarith
  have hden_pos : 0 < σ ^ 2 + ε * β - ε * Real.sqrt D := by
    have : 0 ≤ ε * (β - Real.sqrt D) := mul_nonneg hε (by linarith)
    linarith
  rw [mem_Ioo, stochPersistenceLevel_def]
  change 0 < (σ ^ 2 * N - β + Real.sqrt D) / (σ ^ 2 + ε * β - ε * Real.sqrt D) ∧
    (σ ^ 2 * N - β + Real.sqrt D) / (σ ^ 2 + ε * β - ε * Real.sqrt D) < N
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  have hεN : 0 ≤ N * ε * (β - Real.sqrt D) :=
    mul_nonneg (mul_nonneg hN.le hε) (by linarith)
  linarith

/-- On the constant-population manifold $S + R = N$, the resistant equation of `\eqref{model-gen}`
reduces identically to `\eqref{model-det}` (`main.tex:93-98`). -/
theorem amrResistantDrift_of_add_eq {N μ γ β ε S R : ℝ} (hSR : S + R = N) :
    amrResistantDrift μ γ β ε S R = amrDrift N μ γ β ε R := by
  have hS : S = N - R := eq_sub_of_add_eq hSR
  rw [hS, amrResistantDrift_apply, amrDrift_apply]

end AlgebraicProperties

/-! ### 3. Equilibrium and Stability Definitions (Appendix A.1) -/

section StabilityDefinitions

/-- Global forward trajectory of a scalar autonomous ordinary differential equation
`dx/dt = b(x)` starting at `x₀` on `[0, ∞)`. -/
def SolvesODE (b : ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (b (x t)) (Ici 0) t

/-- Definitional unfolding of `SolvesODE`. -/
lemma solvesODE_def (b : ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) :
    SolvesODE b x₀ x =
      (x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (b (x t)) (Ici 0) t) := by rfl

/-- Characterization of `SolvesODE`. -/
@[simp, grind =]
theorem solvesODE_iff {b : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ} :
    SolvesODE b x₀ x ↔
      x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (b (x t)) (Ici 0) t := by rfl

/-- Equilibrium point of an ordinary differential equation `dx/dt = b(x)` on `I`
(Appendix A.1, Definition `type` / `ODE`). -/
def IsODEEquilibrium (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  ξ ∈ I ∧ b ξ = 0

/-- Definitional unfolding of `IsODEEquilibrium`. -/
lemma isODEEquilibrium_def (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsODEEquilibrium b I ξ = (ξ ∈ I ∧ b ξ = 0) := by rfl

/-- Characterization of `IsODEEquilibrium`. -/
@[simp, grind =]
theorem isODEEquilibrium_iff {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsODEEquilibrium b I ξ ↔ ξ ∈ I ∧ b ξ = 0 := by rfl

/-- Lyapunov stability of an equilibrium point `ξ ∈ I` of `dx/dt = b(x)` on `I`
(Appendix A.1, Definition `deterministic_type` (1)), bundling global solution existence so the
condition cannot hold vacuously via finite-time blowup. -/
def IsODEStable (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsODEEquilibrium b I ξ ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
      (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
      ∀ x : ℝ → ℝ, SolvesODE b x₀ x → ∀ t ∈ Ici (0 : ℝ), |x t - ξ| < ε

/-- Definitional unfolding of `IsODEStable`. -/
lemma isODEStable_def (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsODEStable b I ξ =
      (IsODEEquilibrium b I ξ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
          ∀ x : ℝ → ℝ, SolvesODE b x₀ x → ∀ t ∈ Ici (0 : ℝ), |x t - ξ| < ε) := by rfl

/-- Characterization of `IsODEStable`. -/
@[simp, grind =]
theorem isODEStable_iff {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsODEStable b I ξ ↔
      IsODEEquilibrium b I ξ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
          ∀ x : ℝ → ℝ, SolvesODE b x₀ x → ∀ t ∈ Ici (0 : ℝ), |x t - ξ| < ε := by rfl

/-- Asymptotic stability of an equilibrium point `ξ ∈ I` of `dx/dt = b(x)` on `I`
(Appendix A.1, Definition `deterministic_type` (2)). -/
def IsODEAsymptoticallyStable (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsODEStable b I ξ ∧
    ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
      (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
      ∀ x : ℝ → ℝ, SolvesODE b x₀ x → Tendsto x atTop (𝓝 ξ)

/-- Definitional unfolding of `IsODEAsymptoticallyStable`. -/
lemma isODEAsymptoticallyStable_def (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsODEAsymptoticallyStable b I ξ =
      (IsODEStable b I ξ ∧
        ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
          ∀ x : ℝ → ℝ, SolvesODE b x₀ x → Tendsto x atTop (𝓝 ξ)) := by rfl

/-- Characterization of `IsODEAsymptoticallyStable`. -/
@[simp, grind =]
theorem isODEAsymptoticallyStable_iff {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsODEAsymptoticallyStable b I ξ ↔
      IsODEStable b I ξ ∧
        ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
          ∀ x : ℝ → ℝ, SolvesODE b x₀ x → Tendsto x atTop (𝓝 ξ) := by rfl

/-- Global asymptotic stability of an equilibrium point `ξ ∈ I` of `dx/dt = b(x)` on `I`
(Appendix A.1, Definition `deterministic_type` (3)). -/
def IsODEGloballyAsymptoticallyStable (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsODEStable b I ξ ∧
    ∀ x₀ ∈ I,
      (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
      ∀ x : ℝ → ℝ, SolvesODE b x₀ x → Tendsto x atTop (𝓝 ξ)

/-- Definitional unfolding of `IsODEGloballyAsymptoticallyStable`. -/
lemma isODEGloballyAsymptoticallyStable_def (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsODEGloballyAsymptoticallyStable b I ξ =
      (IsODEStable b I ξ ∧
        ∀ x₀ ∈ I,
          (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
          ∀ x : ℝ → ℝ, SolvesODE b x₀ x → Tendsto x atTop (𝓝 ξ)) := by rfl

/-- Characterization of `IsODEGloballyAsymptoticallyStable`. -/
@[simp, grind =]
theorem isODEGloballyAsymptoticallyStable_iff {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsODEGloballyAsymptoticallyStable b I ξ ↔
      IsODEStable b I ξ ∧
        ∀ x₀ ∈ I,
          (∃ x : ℝ → ℝ, SolvesODE b x₀ x) ∧
          ∀ x : ℝ → ℝ, SolvesODE b x₀ x → Tendsto x atTop (𝓝 ξ) := by rfl

/-- Existence of an `I`-valued global Brownian Itô solution of
`dX = b(X) dt + σ_diff(X) dB(t)` starting at `x₀`. -/
def ExistsSDESolutionOn (b σ_diff : ℝ → ℝ) (I : Set ℝ) (x₀ : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    let _ : MeasurableSpace Ω := mΩ
    ∃ (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W X : ℝ≥0 → Ω → ℝ),
      (∀ t ω, X t ω ∈ I) ∧ (∀ ω, X 0 ω = x₀) ∧
      IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω))

/-- Definitional unfolding of `ExistsSDESolutionOn`. -/
lemma existsSDESolutionOn_def (b σ_diff : ℝ → ℝ) (I : Set ℝ) (x₀ : ℝ) :
    ExistsSDESolutionOn b σ_diff I x₀ =
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        let _ : MeasurableSpace Ω := mΩ
        ∃ (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (W X : ℝ≥0 → Ω → ℝ),
          (∀ t ω, X t ω ∈ I) ∧ (∀ ω, X 0 ω = x₀) ∧
          IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) := by rfl

/-- Equilibrium point of a scalar stochastic differential equation
`dX = b(X) dt + σ_diff(X) dB(t)` on `I` (Appendix A.1, Definition `type` / `SDE`). -/
def IsSDEEquilibrium (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  ξ ∈ I ∧ b ξ = 0 ∧ σ_diff ξ = 0

/-- Definitional unfolding of `IsSDEEquilibrium`. -/
lemma isSDEEquilibrium_def (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsSDEEquilibrium b σ_diff I ξ = (ξ ∈ I ∧ b ξ = 0 ∧ σ_diff ξ = 0) := by rfl

/-- Characterization of `IsSDEEquilibrium`. -/
@[simp, grind =]
theorem isSDEEquilibrium_iff {b σ_diff : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsSDEEquilibrium b σ_diff I ξ ↔ ξ ∈ I ∧ b ξ = 0 ∧ σ_diff ξ = 0 := by rfl

/-- Stability in probability of an equilibrium point `ξ ∈ I` of
`dX = b(X) dt + σ_diff(X) dB(t)` on `I` (Appendix A.1, Definition `type_stochastic` (1)). -/
def IsSDEStableInProb.{u} (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsSDEEquilibrium b σ_diff I ξ ∧
    ∀ ε > 0, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
      ExistsSDESolutionOn b σ_diff I x₀ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
        IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ I) →
        (∀ᵐ ω ∂P, X 0 ω = x₀) →
        ENNReal.ofReal (1 - r) ≤ P {ω | ∀ t : ℝ≥0, |X t ω - ξ| < ε}

/-- Definitional unfolding of `IsSDEStableInProb`. -/
lemma isSDEStableInProb_def.{u} (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsSDEStableInProb.{u} b σ_diff I ξ =
      (IsSDEEquilibrium b σ_diff I ξ ∧
        ∀ ε > 0, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          ExistsSDESolutionOn b σ_diff I x₀ ∧
          ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
            IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) →
            (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ I) →
            (∀ᵐ ω ∂P, X 0 ω = x₀) →
            ENNReal.ofReal (1 - r) ≤ P {ω | ∀ t : ℝ≥0, |X t ω - ξ| < ε}) := by rfl

/-- Asymptotic stability in probability of an equilibrium point `ξ ∈ I` of
`dX = b(X) dt + σ_diff(X) dB(t)` on `I` (Appendix A.1, Definition `type_stochastic` (2)). -/
def IsSDEAsymptoticallyStableInProb.{u} (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsSDEStableInProb.{u} b σ_diff I ξ ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
      ExistsSDESolutionOn b σ_diff I x₀ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
        IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ I) →
        (∀ᵐ ω ∂P, X 0 ω = x₀) →
        ENNReal.ofReal (1 - r) ≤ P {ω | Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 ξ)}

/-- Definitional unfolding of `IsSDEAsymptoticallyStableInProb`. -/
lemma isSDEAsymptoticallyStableInProb_def.{u} (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsSDEAsymptoticallyStableInProb.{u} b σ_diff I ξ =
      (IsSDEStableInProb.{u} b σ_diff I ξ ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          ExistsSDESolutionOn b σ_diff I x₀ ∧
          ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
            IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) →
            (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ I) →
            (∀ᵐ ω ∂P, X 0 ω = x₀) →
            ENNReal.ofReal (1 - r) ≤ P {ω | Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 ξ)}) := by rfl

/-- Global asymptotic stability in probability of an equilibrium point `ξ ∈ I` of
`dX = b(X) dt + σ_diff(X) dB(t)` on `I` (Appendix A.1, Definition `type_stochastic` (3)). -/
def IsSDEGloballyAsymptoticallyStableInProb.{u} (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsSDEStableInProb.{u} b σ_diff I ξ ∧
    ∀ x₀ ∈ I,
      ExistsSDESolutionOn b σ_diff I x₀ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
        IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ I) →
        (∀ᵐ ω ∂P, X 0 ω = x₀) →
        P {ω | Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 ξ)} = 1

/-- Definitional unfolding of `IsSDEGloballyAsymptoticallyStableInProb`. -/
lemma isSDEGloballyAsymptoticallyStableInProb_def.{u} (b σ_diff : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsSDEGloballyAsymptoticallyStableInProb.{u} b σ_diff I ξ =
      (IsSDEStableInProb.{u} b σ_diff I ξ ∧
        ∀ x₀ ∈ I,
          ExistsSDESolutionOn b σ_diff I x₀ ∧
          ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
            IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ_diff (X t ω)) →
            (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ I) →
            (∀ᵐ ω ∂P, X 0 ω = x₀) →
            P {ω | Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 ξ)} = 1) := by rfl

/-- Equilibrium point of a Caputo fractional differential equation
`d^α x / dt^α = b(x)` on `I` (Appendix A.1, Definition `fractional_type` / `EDF`). -/
def IsCaputoEquilibrium (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  ξ ∈ I ∧ b ξ = 0

/-- Definitional unfolding of `IsCaputoEquilibrium`. -/
lemma isCaputoEquilibrium_def (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsCaputoEquilibrium b I ξ = (ξ ∈ I ∧ b ξ = 0) := by rfl

/-- Characterization of `IsCaputoEquilibrium`. -/
@[simp, grind =]
theorem isCaputoEquilibrium_iff {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsCaputoEquilibrium b I ξ ↔ ξ ∈ I ∧ b ξ = 0 := by rfl

/-- Lyapunov stability of an equilibrium point `ξ ∈ I` of `d^α x / dt^α = b(x)` on `I`
(Appendix A.1, Definition `type` / `EDF` (1)). -/
def IsCaputoStable (α : ℝ) (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsCaputoEquilibrium b I ξ ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
      (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
      ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → ∀ t ∈ Ici (0 : ℝ), |x t - ξ| < ε

/-- Definitional unfolding of `IsCaputoStable`. -/
lemma isCaputoStable_def (α : ℝ) (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsCaputoStable α b I ξ =
      (IsCaputoEquilibrium b I ξ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
          ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → ∀ t ∈ Ici (0 : ℝ), |x t - ξ| < ε) := by rfl

/-- Characterization of `IsCaputoStable`. -/
@[simp, grind =]
theorem isCaputoStable_iff {α : ℝ} {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsCaputoStable α b I ξ ↔
      IsCaputoEquilibrium b I ξ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
          ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → ∀ t ∈ Ici (0 : ℝ), |x t - ξ| < ε := by rfl

/-- Asymptotic stability of an equilibrium point `ξ ∈ I` of `d^α x / dt^α = b(x)` on `I`
(Appendix A.1, Definition `type` / `EDF` (2)). -/
def IsCaputoAsymptoticallyStable (α : ℝ) (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsCaputoStable α b I ξ ∧
    ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
      (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
      ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → Tendsto x atTop (𝓝 ξ)

/-- Definitional unfolding of `IsCaputoAsymptoticallyStable`. -/
lemma isCaputoAsymptoticallyStable_def (α : ℝ) (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsCaputoAsymptoticallyStable α b I ξ =
      (IsCaputoStable α b I ξ ∧
        ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
          ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → Tendsto x atTop (𝓝 ξ)) := by rfl

/-- Characterization of `IsCaputoAsymptoticallyStable`. -/
@[simp, grind =]
theorem isCaputoAsymptoticallyStable_iff {α : ℝ} {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsCaputoAsymptoticallyStable α b I ξ ↔
      IsCaputoStable α b I ξ ∧
        ∃ δ > 0, ∀ x₀ ∈ I, |x₀ - ξ| < δ →
          (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
          ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → Tendsto x atTop (𝓝 ξ) := by rfl

/-- Global asymptotic stability of an equilibrium point `ξ ∈ I` of `d^α x / dt^α = b(x)` on `I`
(Appendix A.1, Definition `type` / `EDF` (3)). -/
def IsCaputoGloballyAsymptoticallyStable (α : ℝ) (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) : Prop :=
  IsCaputoStable α b I ξ ∧
    ∀ x₀ ∈ I,
      (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
      ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → Tendsto x atTop (𝓝 ξ)

/-- Definitional unfolding of `IsCaputoGloballyAsymptoticallyStable`. -/
lemma isCaputoGloballyAsymptoticallyStable_def (α : ℝ) (b : ℝ → ℝ) (I : Set ℝ) (ξ : ℝ) :
    IsCaputoGloballyAsymptoticallyStable α b I ξ =
      (IsCaputoStable α b I ξ ∧
        ∀ x₀ ∈ I,
          (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
          ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → Tendsto x atTop (𝓝 ξ)) := by rfl

/-- Characterization of `IsCaputoGloballyAsymptoticallyStable`. -/
@[simp, grind =]
theorem isCaputoGloballyAsymptoticallyStable_iff {α : ℝ} {b : ℝ → ℝ} {I : Set ℝ} {ξ : ℝ} :
    IsCaputoGloballyAsymptoticallyStable α b I ξ ↔
      IsCaputoStable α b I ξ ∧
        ∀ x₀ ∈ I,
          (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x) ∧
          ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α b x₀ x → Tendsto x atTop (𝓝 ξ) := by rfl

/-- Complete characterization of ODE equilibria of `\eqref{model-det}` on any set `I` avoiding the
pole `1 + ε * R = 0` (`\eqref{eq-det}`, `main.tex:151-153`). -/
theorem isODEEquilibrium_amrDrift_iff {N μ γ β ε : ℝ} {I : Set ℝ} {R : ℝ}
    (hden : β + ε * (γ + μ) ≠ 0) (hpole : ∀ x ∈ I, 1 + ε * x ≠ 0) :
    IsODEEquilibrium (amrDrift N μ γ β ε) I R ↔
      R ∈ I ∧ (R = 0 ∨ R = detEndemicEquilibrium N μ γ β ε) := by
  rw [isODEEquilibrium_iff]
  refine and_congr_right fun hR ↦ ?_
  have hne : (β + ε * (γ + μ)) / (1 + ε * R) ≠ 0 := div_ne_zero hden (hpole R hR)
  rw [amrDrift_eq_mul_sub_endemic (hpole R hR) hden, mul_assoc, mul_eq_zero,
    mul_eq_zero, sub_eq_zero]
  simp [hne, eq_comm]

/-- Complete characterization of SDE equilibria of `\eqref{model-stoc}` on `[0, N)` when `σ ≠ 0`:
$R = 0$ is the unique equilibrium point (`main.tex:277`). -/
theorem isSDEEquilibrium_amrDrift_iff {N μ γ β ε σ : ℝ} {I : Set ℝ} {R : ℝ}
    (hσ : σ ≠ 0) (hpole : ∀ x ∈ I, 1 + ε * x ≠ 0 ∧ x ≠ N) :
    IsSDEEquilibrium (amrDrift N μ γ β ε) (amrVolatility N ε σ) I R ↔ R ∈ I ∧ R = 0 := by
  rw [isSDEEquilibrium_iff]
  refine and_congr_right fun hR ↦ ?_
  obtain ⟨h1, hN⟩ := hpole R hR
  constructor
  · rintro ⟨_, hvol⟩
    rw [amrVolatility_apply, mul_eq_zero, mul_eq_zero, div_eq_zero_iff] at hvol
    rcases hvol with ((hσ0 | hR0 | hden0) | hNR0)
    · exact (hσ hσ0).elim
    · exact hR0
    · exact (h1 hden0).elim
    · exact (hN (sub_eq_zero.mp hNR0).symm).elim
  · rintro rfl
    exact ⟨amrDrift_zero N μ γ β ε, amrVolatility_zero N ε σ⟩

/-- Complete characterization of Caputo equilibria of `\eqref{model-fra}` on any set `I` avoiding
`1 + ε * R = 0` (`\eqref{eq-fra}`, `main.tex:435-437`). -/
theorem isCaputoEquilibrium_amrDrift_iff {N μ γ β ε : ℝ} {I : Set ℝ} {R : ℝ}
    (hden : β + ε * (γ + μ) ≠ 0) (hpole : ∀ x ∈ I, 1 + ε * x ≠ 0) :
    IsCaputoEquilibrium (amrDrift N μ γ β ε) I R ↔
      R ∈ I ∧ (R = 0 ∨ R = fracEndemicEquilibrium N μ γ β ε) := by
  rw [isCaputoEquilibrium_iff, ← isODEEquilibrium_iff,
    isODEEquilibrium_amrDrift_iff hden hpole, detEndemicEquilibrium_def,
    fracEndemicEquilibrium_def]

/-- Negative sanity benchmark for `IsODEStable`: the unstable linear ODE `dx/dt = x` on `ℝ` is not
Lyapunov stable at `ξ = 0`. -/
theorem not_isODEStable_id_zero : ¬ IsODEStable id univ 0 := by
  rintro ⟨_, hstab⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := hstab 1 zero_lt_one
  let x₀ : ℝ := min (δ / 2) (1 / 2)
  have hx₀_pos : 0 < x₀ := lt_min (by linarith) (by norm_num)
  have hx₀_lt : |x₀ - 0| < δ := by
    rw [sub_zero, abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  let x : ℝ → ℝ := fun t ↦ x₀ * Real.exp t
  have hsol : SolvesODE id x₀ x := by
    refine ⟨by simp [x], fun t _ ↦ ?_⟩
    have hd : HasDerivAt x (x t) t := by
      simpa [x] using (Real.hasDerivAt_exp t).const_mul x₀
    exact hd.hasDerivWithinAt
  let T : ℝ := Real.log (2 / x₀)
  have h2x₀ : 1 < 2 / x₀ := by
    rw [one_lt_div hx₀_pos]
    linarith [min_le_right (δ / 2) (1 / 2)]
  have hT_nonneg : T ∈ Ici (0 : ℝ) := mem_Ici.mpr (Real.log_nonneg h2x₀.le)
  have hlt := (hδ_spec x₀ (mem_univ x₀) hx₀_lt).2 x hsol T hT_nonneg
  have hxT : x T = 2 := by
    dsimp [x, T]
    rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hx₀_pos.ne']
  rw [hxT, sub_zero, abs_of_pos zero_lt_two] at hlt
  linarith

end StabilityDefinitions

end Papers.arxiv_2411_05235

end
end
