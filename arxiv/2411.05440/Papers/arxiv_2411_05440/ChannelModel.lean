module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel O. Ferreira, Chiara Ravazzi,
   Fabrizio Dabbene, Giuseppe C. Calafiore, "Power minimization and resource allocation in
   HetNets with uncertain channel-gains", arXiv:2411.05440, https://arxiv.org/abs/2411.05440.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05440.ProblemFormulation
public import TauCeti.Probability.Distributions.LogNormal.Basic

/-!
# Log-Normal Channel Gain Model and Chance-Constrained MIGP

This module formalizes Section III-A (`\subsection{The channel gains as random quantities}`) and
Section III-B (`\subsection{Stochastic MIGP}`) of Ferreira, Ravazzi, Dabbene, and Calafiore
(`arXiv:2411.05440`). It defines the decibel conversion constant $c = \frac{\log 10}{10}$, the
normalized Gaussian gain $\rho_{ij}$, the log-normal channel gain parameterization
$g_{ij}(\rho) = e^{c(\tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij})}$, proves the exact
inverse transformations and distributional pushforwards (`gaussianReal` to `logNormalMeasure`), and
defines feasibility for the chance-constrained Mixed-Integer Geometric Program `(CC-MIGP)`.

## Main declarations

- `Papers.arxiv_2411_05440.dbScale`: decibel-to-natural-log scaling constant $c = \log(10) / 10$.
- `Papers.arxiv_2411_05440.normalizedGain`: normalized channel gain
  $\rho_{ij} = (10 \log_{10} g_{ij} - \tilde{\mu}_{ij}) / \tilde{\sigma}_{ij}$.
- `Papers.arxiv_2411_05440.channelGainOfNorm`: exponential channel gain
  $g_{ij}(\rho) = e^{c(\tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij})}$.
- `Papers.arxiv_2411_05440.channelGainOfNorm_normalizedGain`,
  `Papers.arxiv_2411_05440.normalizedGain_channelGainOfNorm`: mutual inverse identities.
- `Papers.arxiv_2411_05440.hasLaw_channelGainOfNorm_logNormalMeasure`: if $\rho_{ij}$ has a
  standard normal law $\mathcal{N}(0, 1)$, then $g_{ij}(\rho)$ has log-normal law
  $\mathcal{LN}(c\tilde{\mu}_{ij}, (c\tilde{\sigma}_{ij})^2)$.
- `Papers.arxiv_2411_05440.IsCCMIGPFeasible`: feasibility predicate for `(CC-MIGP)`.

## Source correspondence

Compiled source `MainArXiv.tex` (`arXiv:2411.05440`,
Section III-A–B):
- `\label{eq:rho_ij}`: `normalizedGain`, `normalizedGain_def`.
- `\label{eq_g_exp}`: `dbScale`, `channelGainOfNorm`, `channelGainOfNorm_normalizedGain`,
  `normalizedGain_channelGainOfNorm`, `hasLaw_dbGain_of_hasLaw_gaussianReal`,
  `hasLaw_channelGainOfNorm_logNormalMeasure`.
- `\label{min_SGP}`, `\label{prob:CC-MIGP}`: `IsCCMIGPFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2411_05440

section ChannelGainAlgebra

/-- Scaling constant $c = \frac{\log 10}{10}$ converting decibels $10 \log_{10} g_{ij}$ to
natural logarithms $\log g_{ij}$. -/
noncomputable def dbScale : ℝ :=
  Real.log 10 / 10

theorem dbScale_def : dbScale = Real.log 10 / 10 := rfl

/-- Positivity of $c = \frac{\log 10}{10}$. -/
theorem dbScale_pos : 0 < dbScale := by
  rw [dbScale_def]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- Non-vanishing of $c = \frac{\log 10}{10}$. -/
theorem dbScale_ne_zero : dbScale ≠ 0 :=
  dbScale_pos.ne'

/-- Standardized Gaussian channel gain
$$\rho_{ij} = \frac{10 \log_{10} g_{ij} - \tilde{\mu}_{ij}}{\tilde{\sigma}_{ij}}$$
associated with channel gain $g_{ij} > 0$, decibel mean $\tilde{\mu}_{ij}$, and decibel
standard deviation $\tilde{\sigma}_{ij}$. -/
noncomputable def normalizedGain (muTilde sigmaTilde g : ℝ) : ℝ :=
  (10 * Real.logb 10 g - muTilde) / sigmaTilde

theorem normalizedGain_def (muTilde sigmaTilde g : ℝ) :
    normalizedGain muTilde sigmaTilde g = (10 * Real.logb 10 g - muTilde) / sigmaTilde := rfl

/-- Channel gain parameterized by a normalized variable $\rho_{ij}$:
$$g_{ij} = e^{c(\tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij})}.$$ -/
noncomputable def channelGainOfNorm (muTilde sigmaTilde rho : ℝ) : ℝ :=
  Real.exp (dbScale * (muTilde + rho * sigmaTilde))

theorem channelGainOfNorm_def (muTilde sigmaTilde rho : ℝ) :
    channelGainOfNorm muTilde sigmaTilde rho =
      Real.exp (dbScale * (muTilde + rho * sigmaTilde)) := rfl

/-- Strict positivity of `channelGainOfNorm`. -/
theorem channelGainOfNorm_pos (muTilde sigmaTilde rho : ℝ) :
    0 < channelGainOfNorm muTilde sigmaTilde rho :=
  Real.exp_pos _

/-- Zero-variance specialization $\tilde{\sigma}_{ij} = 0$: the channel gain reduces to the
deterministic value $e^{c \tilde{\mu}_{ij}}$. -/
@[simp]
theorem channelGainOfNorm_zero_sigma (muTilde rho : ℝ) :
    channelGainOfNorm muTilde 0 rho = Real.exp (dbScale * muTilde) := by
  simp [channelGainOfNorm_def]

/-- Inverting `normalizedGain`: for $g > 0$ and $\tilde{\sigma}_{ij} \neq 0$,
$e^{c(\tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij})} = g$. -/
theorem channelGainOfNorm_normalizedGain {muTilde sigmaTilde g : ℝ}
    (hg : 0 < g) (hsigma : sigmaTilde ≠ 0) :
    channelGainOfNorm muTilde sigmaTilde (normalizedGain muTilde sigmaTilde g) = g := by
  rw [channelGainOfNorm_def, normalizedGain_def, dbScale_def, Real.logb]
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have harg : (Real.log 10 / 10) *
      (muTilde + ((10 * (Real.log g / Real.log 10) - muTilde) / sigmaTilde) * sigmaTilde) =
      Real.log g := by
    field_simp
    ring
  rw [harg, Real.exp_log hg]

/-- Inverting `channelGainOfNorm`: for $\tilde{\sigma}_{ij} \neq 0$,
$\frac{10 \log_{10}(e^{c(\tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij})}) - \tilde{\mu}_{ij}}
{\tilde{\sigma}_{ij}} = \rho_{ij}$. -/
theorem normalizedGain_channelGainOfNorm {muTilde sigmaTilde rho : ℝ}
    (hsigma : sigmaTilde ≠ 0) :
    normalizedGain muTilde sigmaTilde (channelGainOfNorm muTilde sigmaTilde rho) = rho := by
  rw [normalizedGain_def, channelGainOfNorm_def, dbScale_def, Real.logb, Real.log_exp]
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

end ChannelGainAlgebra

section ChannelGainDistribution

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If $\rho_{ij}$ has standard Gaussian law $\mathcal{N}(0, 1)$, then the decibel channel gain
$g_{ij}^{(dB)} = \tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij}$ has Gaussian law
$\mathcal{N}(\tilde{\mu}_{ij}, \tilde{\sigma}_{ij}^2)$. -/
theorem hasLaw_dbGain_of_hasLaw_gaussianReal {muTilde sigmaTilde : ℝ} {ρ : Ω → ℝ}
    (hρ : HasLaw ρ (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ muTilde + ρ ω * sigmaTilde)
      (gaussianReal muTilde ⟨sigmaTilde ^ 2, sq_nonneg _⟩) P := by
  have h1 := gaussianReal_mul_const hρ sigmaTilde
  have h2 := gaussianReal_const_add h1 muTilde
  have heq : gaussianReal (sigmaTilde * 0 + muTilde)
      (NNReal.mk (sigmaTilde ^ 2) (sq_nonneg _) * 1) =
      gaussianReal muTilde ⟨sigmaTilde ^ 2, sq_nonneg _⟩ := by
    congr 1
    · ring
    · rw [mul_one]
      exact Subtype.ext rfl
  rwa [heq] at h2

/-- If $\rho_{ij}$ has standard Gaussian law $\mathcal{N}(0, 1)$, then the channel gain
$g_{ij} = e^{c(\tilde{\mu}_{ij} + \rho_{ij} \tilde{\sigma}_{ij})}$ has log-normal law
$\mathcal{LN}(c \tilde{\mu}_{ij}, (c \tilde{\sigma}_{ij})^2)$. -/
theorem hasLaw_channelGainOfNorm_logNormalMeasure {muTilde sigmaTilde : ℝ} {ρ : Ω → ℝ}
    (hρ : HasLaw ρ (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ channelGainOfNorm muTilde sigmaTilde (ρ ω))
      (TauCeti.Probability.logNormalMeasure
        (dbScale * muTilde) ⟨(dbScale * sigmaTilde) ^ 2, sq_nonneg _⟩) P := by
  have hdb := hasLaw_dbGain_of_hasLaw_gaussianReal (muTilde := muTilde)
    (sigmaTilde := sigmaTilde) hρ
  have hscaled := gaussianReal_const_mul hdb dbScale
  have heq : gaussianReal (dbScale * muTilde)
      (NNReal.mk (dbScale ^ 2) (sq_nonneg _) * ⟨sigmaTilde ^ 2, sq_nonneg _⟩) =
      gaussianReal (dbScale * muTilde) ⟨(dbScale * sigmaTilde) ^ 2, sq_nonneg _⟩ := by
    congr 1
    exact Subtype.ext (mul_pow dbScale sigmaTilde 2).symm
  rw [heq] at hscaled
  exact HasLaw.comp
    ⟨measurable_exp.aemeasurable, (TauCeti.Probability.logNormalMeasure_map_exp _ _).symm⟩
    hscaled

end ChannelGainDistribution

section StochasticMIGP

variable {Ω : Type*} [MeasurableSpace Ω] {n N m : ℕ}

/-- Feasibility predicate for the Chance-Constrained Mixed-Integer Geometric Program `(CC-MIGP)`:
the deterministic resource, power, and association constraints hold together with the individual
user outage-tolerance chance constraints
$$\mathbb{P}_i\left(\hat{f}_\ell(q_j, u_{ij}) \leq A_{ij\ell} + M \bar{z}_{ij}\right) \geq 1 -
\alpha_i$$
for all $\ell \in \{1, \dots, m\}$, $i \in \{1, \dots, n\}$, and $j \in \{1, \dots, N\}$. -/
noncomputable def IsCCMIGPFeasible (P : Fin n → Measure Ω) (etaSq bigM : ℝ)
    (pHat B : Fin N → ℝ) (r α : Fin n → ℝ) (a b : Fin m → ℝ)
    (g : Ω → Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u zBar : Fin n → Fin N → ℝ) : Prop :=
  (∀ i j, Real.exp (u i j) ≤ 1) ∧
  (∀ i j, zBar i j = 0 ∨ zBar i j = 1) ∧
  (∀ j, Real.exp (q j) ≤ pHat j) ∧
  (∀ i, ∑ j : Fin N, zBar i j = (N : ℝ) - 1) ∧
  (∀ j, ∑ i : Fin n, Real.exp (u i j) ≤ 1) ∧
  (∀ i j l, 1 - α i ≤
    (P i).real {ω | migpConstraintVal etaSq b (g ω) q u i j l ≤
      migpRhs B r a b i j l + bigM * zBar i j})

theorem isCCMIGPFeasible_def (P : Fin n → Measure Ω) (etaSq bigM : ℝ)
    (pHat B : Fin N → ℝ) (r α : Fin n → ℝ) (a b : Fin m → ℝ)
    (g : Ω → Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u zBar : Fin n → Fin N → ℝ) :
    IsCCMIGPFeasible P etaSq bigM pHat B r α a b g q u zBar ↔
      (∀ i j, Real.exp (u i j) ≤ 1) ∧
      (∀ i j, zBar i j = 0 ∨ zBar i j = 1) ∧
      (∀ j, Real.exp (q j) ≤ pHat j) ∧
      (∀ i, ∑ j : Fin N, zBar i j = (N : ℝ) - 1) ∧
      (∀ j, ∑ i : Fin n, Real.exp (u i j) ≤ 1) ∧
      (∀ i j l, 1 - α i ≤
        (P i).real {ω | migpConstraintVal etaSq b (g ω) q u i j l ≤
          migpRhs B r a b i j l + bigM * zBar i j}) := Iff.rfl

end StochasticMIGP

end Papers.arxiv_2411_05440
