module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.FilippovStability
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Sliding-Mode Nash Equilibrium Seeking in a Quadratic Duopoly Game

This module defines the two-player quadratic duopoly game, its pseudogradient and Hessian matrix,
Assumption 1 (strict row diagonal dominance and sign alignment of `H * K`), sinusoidal probing
and demodulation signals, exact and linearized pseudogradient estimates, and the Filippov
set-valued average closed-loop vector fields on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2405_15762.DuopolyGame`: quadratic payoff parameters for both players.
- `Papers.arxiv_2405_15762.DuopolyGame.payoff`: player payoff map `Fin 2 → (Fin 2 → ℝ) → ℝ`.
- `Papers.arxiv_2405_15762.DuopolyGame.hessian`, `linearVec`, `pseudogradient`,
  `nashEquilibrium`: Hessian matrix `H`, linear vector `h`, pseudogradient `G(θ) = H θ + h`,
  and closed-form Nash equilibrium candidate `θ* = -H⁻¹ h`.
- `Papers.arxiv_2405_15762.gainMatrix`, `Assumption1`, `alpha1`, `alpha2`, `alpha0`: diagonal
  control gain `K`, strict row diagonal dominance + sign condition on `H * K`, and dominance
  margins.
- `Papers.arxiv_2405_15762.NESParams`: probing amplitudes, frequencies, and control gains,
  together with `probingSignal`, `demodSignal`, `pseudoGradEst`, exact `scriptH`, `deltaVec`,
  and `pseudoGradEstLin`.
- `Papers.arxiv_2405_15762.matToEuclidCLM`, `avgSetField`, `avgSetFieldOrig`: Euclidean
  continuous linear operators and Filippov set-valued average dynamics.

## Source correspondence

Corresponds to `VSS_2024_SMC-NES_v10.tex` (`arXiv:2405.15762`),
Section II (`\label{eq:J1}`,
`\label{eq:hatG1_20240318}`–`\label{eq:hatG2_v2_20240318}`, `\label{eq:dotHatGav_event_1}`–
`\label{eq:hatGav_event_1}`).

## Formalization Notes

The exact trigonometric decompositions `scriptH` and `deltaVec` correct sign and index
transcription discrepancies in the printed formulas of Section II-A; see
`README.md#formalization-notes` and `DemodulationAveraging.lean`.
-/

namespace Papers.arxiv_2405_15762

public section

open Matrix

/-- Parameters of a two-player noncooperative quadratic duopoly game:
`J₁(θ) = (h11₁/2) θ₁² + (h22₁/2) θ₂² + h12₁ θ₁ θ₂ + lin1₁ θ₁ + lin2₁ θ₂ + c₁`,
`J₂(θ) = (h11₂/2) θ₁² + (h22₂/2) θ₂² + h21₂ θ₁ θ₂ + lin1₂ θ₁ + lin2₂ θ₂ + c₂`. -/
@[ext]
structure DuopolyGame where
  /-- Quadratic self-action coefficient `H₁₁¹` of player 1. -/
  h11₁ : ℝ
  /-- Quadratic opponent-action coefficient `H₂₂¹` of player 1. -/
  h22₁ : ℝ
  /-- Bilinear cross-action coefficient `H₁₂¹` of player 1. -/
  h12₁ : ℝ
  /-- Linear self-action coefficient `h₁¹` of player 1. -/
  lin1₁ : ℝ
  /-- Linear opponent-action coefficient `h₂¹` of player 1. -/
  lin2₁ : ℝ
  /-- Constant payoff offset `c₁` of player 1. -/
  c₁ : ℝ
  /-- Quadratic opponent-action coefficient `H₁₁²` of player 2. -/
  h11₂ : ℝ
  /-- Quadratic self-action coefficient `H₂₂²` of player 2. -/
  h22₂ : ℝ
  /-- Bilinear cross-action coefficient `H₂₁²` of player 2. -/
  h21₂ : ℝ
  /-- Linear opponent-action coefficient `h₁²` of player 2. -/
  lin1₂ : ℝ
  /-- Linear self-action coefficient `h₂²` of player 2. -/
  lin2₂ : ℝ
  /-- Constant payoff offset `c₂` of player 2. -/
  c₂ : ℝ

/-- Standing strict concavity in each player's own action: `H₁₁¹ < 0` and `H₂₂² < 0`. -/
def DuopolyGame.IsStrictlyConcaveSelf (g : DuopolyGame) : Prop :=
  g.h11₁ < 0 ∧ g.h22₂ < 0

/-- Definitional unfolding of `DuopolyGame.IsStrictlyConcaveSelf`. -/
theorem DuopolyGame.isStrictlyConcaveSelf_def (g : DuopolyGame) :
    g.IsStrictlyConcaveSelf = (g.h11₁ < 0 ∧ g.h22₂ < 0) := by rfl

@[simp]
theorem DuopolyGame.isStrictlyConcaveSelf_iff {g : DuopolyGame} :
    g.IsStrictlyConcaveSelf ↔ g.h11₁ < 0 ∧ g.h22₂ < 0 := by rfl

/-- Quadratic payoff `J₁(θ)` of player 1. -/
noncomputable def DuopolyGame.payoff1 (g : DuopolyGame) (θ : Fin 2 → ℝ) : ℝ :=
  (g.h11₁ / 2) * (θ 0) ^ 2 + (g.h22₁ / 2) * (θ 1) ^ 2 + g.h12₁ * θ 0 * θ 1 +
    g.lin1₁ * θ 0 + g.lin2₁ * θ 1 + g.c₁

/-- Definitional unfolding of `DuopolyGame.payoff1`. -/
theorem DuopolyGame.payoff1_def (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.payoff1 θ = (g.h11₁ / 2) * (θ 0) ^ 2 + (g.h22₁ / 2) * (θ 1) ^ 2 +
      g.h12₁ * θ 0 * θ 1 + g.lin1₁ * θ 0 + g.lin2₁ * θ 1 + g.c₁ := by rfl

@[simp]
theorem DuopolyGame.payoff1_apply (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.payoff1 θ = (g.h11₁ / 2) * (θ 0) ^ 2 + (g.h22₁ / 2) * (θ 1) ^ 2 +
      g.h12₁ * θ 0 * θ 1 + g.lin1₁ * θ 0 + g.lin2₁ * θ 1 + g.c₁ := by rfl

/-- Quadratic payoff `J₂(θ)` of player 2. -/
noncomputable def DuopolyGame.payoff2 (g : DuopolyGame) (θ : Fin 2 → ℝ) : ℝ :=
  (g.h11₂ / 2) * (θ 0) ^ 2 + (g.h22₂ / 2) * (θ 1) ^ 2 + g.h21₂ * θ 0 * θ 1 +
    g.lin1₂ * θ 0 + g.lin2₂ * θ 1 + g.c₂

/-- Definitional unfolding of `DuopolyGame.payoff2`. -/
theorem DuopolyGame.payoff2_def (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.payoff2 θ = (g.h11₂ / 2) * (θ 0) ^ 2 + (g.h22₂ / 2) * (θ 1) ^ 2 +
      g.h21₂ * θ 0 * θ 1 + g.lin1₂ * θ 0 + g.lin2₂ * θ 1 + g.c₂ := by rfl

@[simp]
theorem DuopolyGame.payoff2_apply (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.payoff2 θ = (g.h11₂ / 2) * (θ 0) ^ 2 + (g.h22₂ / 2) * (θ 1) ^ 2 +
      g.h21₂ * θ 0 * θ 1 + g.lin1₂ * θ 0 + g.lin2₂ * θ 1 + g.c₂ := by rfl

/-- Joint payoff map `Fin 2 → (Fin 2 → ℝ) → ℝ` matching `GameTheory.IsNashEquilibrium`. -/
noncomputable def DuopolyGame.payoff (g : DuopolyGame) (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  Fin.cases (g.payoff1 θ) (fun _ ↦ g.payoff2 θ) i

/-- Definitional unfolding of `DuopolyGame.payoff`. -/
theorem DuopolyGame.payoff_def (g : DuopolyGame) (i : Fin 2) (θ : Fin 2 → ℝ) :
    g.payoff i θ = Fin.cases (g.payoff1 θ) (fun _ ↦ g.payoff2 θ) i := by rfl

@[simp]
theorem DuopolyGame.payoff_zero (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.payoff 0 θ = g.payoff1 θ := by rfl

@[simp]
theorem DuopolyGame.payoff_one (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.payoff 1 θ = g.payoff2 θ := by rfl

/-- The `2 × 2` pseudogradient Hessian matrix `H = [[H₁₁¹, H₁₂¹], [H₂₁², H₂₂²]]`. -/
def DuopolyGame.hessian (g : DuopolyGame) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases g.h11₁ (fun _ ↦ g.h12₁) j)
      (fun _ ↦ Fin.cases g.h21₂ (fun _ ↦ g.h22₂) j) i

/-- Definitional unfolding of `DuopolyGame.hessian`. -/
theorem DuopolyGame.hessian_def (g : DuopolyGame) :
    g.hessian = Matrix.of fun i j ↦
      Fin.cases (Fin.cases g.h11₁ (fun _ ↦ g.h12₁) j)
        (fun _ ↦ Fin.cases g.h21₂ (fun _ ↦ g.h22₂) j) i := by rfl

@[simp] theorem DuopolyGame.hessian_00 (g : DuopolyGame) : g.hessian 0 0 = g.h11₁ := by rfl
@[simp] theorem DuopolyGame.hessian_01 (g : DuopolyGame) : g.hessian 0 1 = g.h12₁ := by rfl
@[simp] theorem DuopolyGame.hessian_10 (g : DuopolyGame) : g.hessian 1 0 = g.h21₂ := by rfl
@[simp] theorem DuopolyGame.hessian_11 (g : DuopolyGame) : g.hessian 1 1 = g.h22₂ := by rfl

/-- The linear term vector `h = [h₁¹, h₂²]ᵀ` appearing in the pseudogradient. -/
def DuopolyGame.linearVec (g : DuopolyGame) : Fin 2 → ℝ :=
  ![g.lin1₁, g.lin2₂]

/-- Definitional unfolding of `DuopolyGame.linearVec`. -/
theorem DuopolyGame.linearVec_def (g : DuopolyGame) :
    g.linearVec = ![g.lin1₁, g.lin2₂] := by rfl

@[simp] theorem DuopolyGame.linearVec_zero (g : DuopolyGame) : g.linearVec 0 = g.lin1₁ := by rfl
@[simp] theorem DuopolyGame.linearVec_one (g : DuopolyGame) : g.linearVec 1 = g.lin2₂ := by rfl

/-- The pseudogradient vector `G(θ) = H *ᵥ θ + h = [∂J₁/∂θ₁, ∂J₂/∂θ₂]ᵀ`. -/
def DuopolyGame.pseudogradient (g : DuopolyGame) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  g.hessian *ᵥ θ + g.linearVec

/-- Definitional unfolding of `DuopolyGame.pseudogradient`. -/
theorem DuopolyGame.pseudogradient_def (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.pseudogradient θ = g.hessian *ᵥ θ + g.linearVec := by rfl

@[simp]
theorem DuopolyGame.pseudogradient_zero (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.pseudogradient θ 0 = g.h11₁ * θ 0 + g.h12₁ * θ 1 + g.lin1₁ := by
  simp [pseudogradient_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem DuopolyGame.pseudogradient_one (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    g.pseudogradient θ 1 = g.h21₂ * θ 0 + g.h22₂ * θ 1 + g.lin2₂ := by
  simp [pseudogradient_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Closed-form Nash equilibrium formula `θ* = -H⁻¹ h` (valid whenever `H` is invertible). -/
noncomputable def DuopolyGame.nashEquilibrium (g : DuopolyGame) : Fin 2 → ℝ :=
  -(g.hessian⁻¹ *ᵥ g.linearVec)

/-- Definitional unfolding of `DuopolyGame.nashEquilibrium`. -/
theorem DuopolyGame.nashEquilibrium_def (g : DuopolyGame) :
    g.nashEquilibrium = -(g.hessian⁻¹ *ᵥ g.linearVec) := by rfl

/-- Diagonal sliding-mode control gain matrix `K = diag(K₁, K₂)`. -/
def gainMatrix (K₁ K₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![K₁, K₂]

/-- Definitional unfolding of `gainMatrix`. -/
theorem gainMatrix_def (K₁ K₂ : ℝ) : gainMatrix K₁ K₂ = Matrix.diagonal ![K₁, K₂] := by rfl

@[simp] theorem gainMatrix_00 (K₁ K₂ : ℝ) : gainMatrix K₁ K₂ 0 0 = K₁ := by rfl
@[simp] theorem gainMatrix_01 (K₁ K₂ : ℝ) : gainMatrix K₁ K₂ 0 1 = 0 := by rfl
@[simp] theorem gainMatrix_10 (K₁ K₂ : ℝ) : gainMatrix K₁ K₂ 1 0 = 0 := by rfl
@[simp] theorem gainMatrix_11 (K₁ K₂ : ℝ) : gainMatrix K₁ K₂ 1 1 = K₂ := by rfl

@[simp]
theorem hessian_mul_gainMatrix_00 (g : DuopolyGame) (K₁ K₂ : ℝ) :
    (g.hessian * gainMatrix K₁ K₂) 0 0 = g.h11₁ * K₁ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem hessian_mul_gainMatrix_01 (g : DuopolyGame) (K₁ K₂ : ℝ) :
    (g.hessian * gainMatrix K₁ K₂) 0 1 = g.h12₁ * K₂ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem hessian_mul_gainMatrix_10 (g : DuopolyGame) (K₁ K₂ : ℝ) :
    (g.hessian * gainMatrix K₁ K₂) 1 0 = g.h21₂ * K₁ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem hessian_mul_gainMatrix_11 (g : DuopolyGame) (K₁ K₂ : ℝ) :
    (g.hessian * gainMatrix K₁ K₂) 1 1 = g.h22₂ * K₂ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Assumption 1 of the paper: `H * K` is strictly row diagonally dominant and
`sgn(Kᵢ) = -sgn(Hᵢᵢⁱ)` for `i ∈ {1, 2}`. -/
def Assumption1 (g : DuopolyGame) (K₁ K₂ : ℝ) : Prop :=
  (g.hessian * gainMatrix K₁ K₂).IsStrictlyRowDiagDominant ∧
    ODE.scalarSgn K₁ = -ODE.scalarSgn g.h11₁ ∧
    ODE.scalarSgn K₂ = -ODE.scalarSgn g.h22₂

/-- Definitional unfolding of `Assumption1`. -/
theorem assumption1_def (g : DuopolyGame) (K₁ K₂ : ℝ) :
    Assumption1 g K₁ K₂ =
      ((g.hessian * gainMatrix K₁ K₂).IsStrictlyRowDiagDominant ∧
        ODE.scalarSgn K₁ = -ODE.scalarSgn g.h11₁ ∧
        ODE.scalarSgn K₂ = -ODE.scalarSgn g.h22₂) := by rfl

@[simp]
theorem assumption1_iff {g : DuopolyGame} {K₁ K₂ : ℝ} :
    Assumption1 g K₁ K₂ ↔
      (g.hessian * gainMatrix K₁ K₂).IsStrictlyRowDiagDominant ∧
        ODE.scalarSgn K₁ = -ODE.scalarSgn g.h11₁ ∧
        ODE.scalarSgn K₂ = -ODE.scalarSgn g.h22₂ := by rfl

/-- Row-1 diagonal-dominance margin `α₁ = |H₁₁¹ K₁| - |H₁₂¹ K₂|`. -/
noncomputable def alpha1 (g : DuopolyGame) (K₁ K₂ : ℝ) : ℝ :=
  (g.hessian * gainMatrix K₁ K₂).rowDomMargin 0

/-- Definitional unfolding of `alpha1`. -/
theorem alpha1_def (g : DuopolyGame) (K₁ K₂ : ℝ) :
    alpha1 g K₁ K₂ = (g.hessian * gainMatrix K₁ K₂).rowDomMargin 0 := by rfl

@[simp]
theorem alpha1_eq (g : DuopolyGame) (K₁ K₂ : ℝ) :
    alpha1 g K₁ K₂ = |g.h11₁ * K₁| - |g.h12₁ * K₂| := by
  have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp [alpha1_def, Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def, h01]

/-- Row-2 diagonal-dominance margin `α₂ = |H₂₂² K₂| - |H₂₁² K₁|`. -/
noncomputable def alpha2 (g : DuopolyGame) (K₁ K₂ : ℝ) : ℝ :=
  (g.hessian * gainMatrix K₁ K₂).rowDomMargin 1

/-- Definitional unfolding of `alpha2`. -/
theorem alpha2_def (g : DuopolyGame) (K₁ K₂ : ℝ) :
    alpha2 g K₁ K₂ = (g.hessian * gainMatrix K₁ K₂).rowDomMargin 1 := by rfl

@[simp]
theorem alpha2_eq (g : DuopolyGame) (K₁ K₂ : ℝ) :
    alpha2 g K₁ K₂ = |g.h22₂ * K₂| - |g.h21₂ * K₁| := by
  have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp [alpha2_def, Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def, h10]

/-- Minimum diagonal-dominance margin `α₀ = min {α₁, α₂}`. -/
noncomputable def alpha0 (g : DuopolyGame) (K₁ K₂ : ℝ) : ℝ :=
  min (alpha1 g K₁ K₂) (alpha2 g K₁ K₂)

/-- Definitional unfolding of `alpha0`. -/
theorem alpha0_def (g : DuopolyGame) (K₁ K₂ : ℝ) :
    alpha0 g K₁ K₂ = min (alpha1 g K₁ K₂) (alpha2 g K₁ K₂) := by rfl

/-- Dither probing and sliding-mode controller parameters for the two-player NES loop. -/
@[ext]
structure NESParams where
  /-- Probing amplitude `a₁ > 0` for player 1. -/
  a₁ : ℝ
  /-- Probing amplitude `a₂ > 0` for player 2. -/
  a₂ : ℝ
  /-- Base frequency scale `ω > 0`. -/
  ω : ℝ
  /-- Dimensionless frequency multiplier `ω₁'` (`ω₁ = ω₁' ω`). -/
  ω₁' : ℝ
  /-- Dimensionless frequency multiplier `ω₂'` (`ω₂ = ω₂' ω`). -/
  ω₂' : ℝ
  /-- Sliding-mode control gain `K₁` for player 1. -/
  K₁ : ℝ
  /-- Sliding-mode control gain `K₂` for player 2. -/
  K₂ : ℝ

/-- Probing frequency `ω₁ = ω₁' ω` of player 1. -/
def NESParams.ω₁ (p : NESParams) : ℝ := p.ω₁' * p.ω

/-- Definitional unfolding of `NESParams.ω₁`. -/
theorem NESParams.ω₁_def (p : NESParams) : p.ω₁ = p.ω₁' * p.ω := by rfl

@[simp] theorem NESParams.ω₁_apply (p : NESParams) : p.ω₁ = p.ω₁' * p.ω := by rfl

/-- Probing frequency `ω₂ = ω₂' ω` of player 2. -/
def NESParams.ω₂ (p : NESParams) : ℝ := p.ω₂' * p.ω

/-- Definitional unfolding of `NESParams.ω₂`. -/
theorem NESParams.ω₂_def (p : NESParams) : p.ω₂ = p.ω₂' * p.ω := by rfl

@[simp] theorem NESParams.ω₂_apply (p : NESParams) : p.ω₂ = p.ω₂' * p.ω := by rfl

/-- Combined Euclidean probing amplitude `a = √(a₁² + a₂²)`. -/
noncomputable def NESParams.ditherAmp (p : NESParams) : ℝ :=
  Real.sqrt (p.a₁ ^ 2 + p.a₂ ^ 2)

/-- Definitional unfolding of `NESParams.ditherAmp`. -/
theorem NESParams.ditherAmp_def (p : NESParams) :
    p.ditherAmp = Real.sqrt (p.a₁ ^ 2 + p.a₂ ^ 2) := by rfl

/-- Probing signal vector `S(t) = [a₁ sin(ω₁ t), a₂ sin(ω₂ t)]ᵀ`. -/
noncomputable def NESParams.probingSignal (p : NESParams) (t : ℝ) : Fin 2 → ℝ :=
  ![p.a₁ * Real.sin (p.ω₁ * t), p.a₂ * Real.sin (p.ω₂ * t)]

/-- Definitional unfolding of `NESParams.probingSignal`. -/
theorem NESParams.probingSignal_def (p : NESParams) (t : ℝ) :
    p.probingSignal t = ![p.a₁ * Real.sin (p.ω₁ * t), p.a₂ * Real.sin (p.ω₂ * t)] := by rfl

@[simp]
theorem NESParams.probingSignal_zero (p : NESParams) (t : ℝ) :
    p.probingSignal t 0 = p.a₁ * Real.sin (p.ω₁ * t) := by rfl

@[simp]
theorem NESParams.probingSignal_one (p : NESParams) (t : ℝ) :
    p.probingSignal t 1 = p.a₂ * Real.sin (p.ω₂ * t) := by rfl

/-- Demodulating signal vector `M(t) = [(2/a₁) sin(ω₁ t), (2/a₂) sin(ω₂ t)]ᵀ`. -/
noncomputable def NESParams.demodSignal (p : NESParams) (t : ℝ) : Fin 2 → ℝ :=
  ![(2 / p.a₁) * Real.sin (p.ω₁ * t), (2 / p.a₂) * Real.sin (p.ω₂ * t)]

/-- Definitional unfolding of `NESParams.demodSignal`. -/
theorem NESParams.demodSignal_def (p : NESParams) (t : ℝ) :
    p.demodSignal t =
      ![(2 / p.a₁) * Real.sin (p.ω₁ * t), (2 / p.a₂) * Real.sin (p.ω₂ * t)] := by rfl

@[simp]
theorem NESParams.demodSignal_zero (p : NESParams) (t : ℝ) :
    p.demodSignal t 0 = (2 / p.a₁) * Real.sin (p.ω₁ * t) := by rfl

@[simp]
theorem NESParams.demodSignal_one (p : NESParams) (t : ℝ) :
    p.demodSignal t 1 = (2 / p.a₂) * Real.sin (p.ω₂ * t) := by rfl

/-- Exact demodulated pseudogradient estimate `Ĝᵢ(t) = Mᵢ(t) Jᵢ(θ̂ + S(t))`. -/
noncomputable def pseudoGradEst (g : DuopolyGame) (p : NESParams) (t : ℝ)
    (θHat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ p.demodSignal t i * g.payoff i (θHat + p.probingSignal t)

/-- Definitional unfolding of `pseudoGradEst`. -/
theorem pseudoGradEst_def (g : DuopolyGame) (p : NESParams) (t : ℝ) (θHat : Fin 2 → ℝ) :
    pseudoGradEst g p t θHat =
      fun i ↦ p.demodSignal t i * g.payoff i (θHat + p.probingSignal t) := by rfl

@[simp]
theorem pseudoGradEst_apply (g : DuopolyGame) (p : NESParams) (t : ℝ) (θHat : Fin 2 → ℝ)
    (i : Fin 2) :
    pseudoGradEst g p t θHat i =
      p.demodSignal t i * g.payoff i (θHat + p.probingSignal t) := by rfl

/-- Exact time-varying matrix entry `ℋ₁₁(t)` in the expansion of `Ĝ₁(t)` around `θ*`. -/
noncomputable def scriptH11 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  g.h11₁ - g.h11₁ * Real.cos (2 * p.ω₁ * t) +
    (2 / p.a₁) * (g.lin1₁ + g.h11₁ * θStar 0 + g.h12₁ * θStar 1) * Real.sin (p.ω₁ * t) +
    (g.h12₁ * p.a₂ / p.a₁) * (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t))

/-- Exact time-varying matrix entry `ℋ₁₂(t)` in the expansion of `Ĝ₁(t)` around `θ*`. -/
noncomputable def scriptH12 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  g.h12₁ - g.h12₁ * Real.cos (2 * p.ω₁ * t) +
    (2 / p.a₁) * (g.lin2₁ + g.h12₁ * θStar 0 + g.h22₁ * θStar 1) * Real.sin (p.ω₁ * t) +
    (g.h22₁ * p.a₂ / p.a₁) * (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t))

/-- Exact time-varying matrix entry `ℋ₂₁(t)` in the expansion of `Ĝ₂(t)` around `θ*`. -/
noncomputable def scriptH21 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  g.h21₂ - g.h21₂ * Real.cos (2 * p.ω₂ * t) +
    (2 / p.a₂) * (g.lin1₂ + g.h11₂ * θStar 0 + g.h21₂ * θStar 1) * Real.sin (p.ω₂ * t) +
    (g.h11₂ * p.a₁ / p.a₂) * (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t))

/-- Exact time-varying matrix entry `ℋ₂₂(t)` in the expansion of `Ĝ₂(t)` around `θ*`. -/
noncomputable def scriptH22 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  g.h22₂ - g.h22₂ * Real.cos (2 * p.ω₂ * t) +
    (2 / p.a₂) * (g.lin2₂ + g.h21₂ * θStar 0 + g.h22₂ * θStar 1) * Real.sin (p.ω₂ * t) +
    (g.h21₂ * p.a₁ / p.a₂) * (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t))

/-- Definitional unfolding of `scriptH11`. -/
theorem scriptH11_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH11 g p θStar t = g.h11₁ - g.h11₁ * Real.cos (2 * p.ω₁ * t) +
      (2 / p.a₁) * (g.lin1₁ + g.h11₁ * θStar 0 + g.h12₁ * θStar 1) * Real.sin (p.ω₁ * t) +
      (g.h12₁ * p.a₂ / p.a₁) *
        (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) := by rfl

/-- Definitional unfolding of `scriptH12`. -/
theorem scriptH12_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH12 g p θStar t = g.h12₁ - g.h12₁ * Real.cos (2 * p.ω₁ * t) +
      (2 / p.a₁) * (g.lin2₁ + g.h12₁ * θStar 0 + g.h22₁ * θStar 1) * Real.sin (p.ω₁ * t) +
      (g.h22₁ * p.a₂ / p.a₁) *
        (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) := by rfl

/-- Definitional unfolding of `scriptH21`. -/
theorem scriptH21_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH21 g p θStar t = g.h21₂ - g.h21₂ * Real.cos (2 * p.ω₂ * t) +
      (2 / p.a₂) * (g.lin1₂ + g.h11₂ * θStar 0 + g.h21₂ * θStar 1) * Real.sin (p.ω₂ * t) +
      (g.h11₂ * p.a₁ / p.a₂) *
        (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t)) := by rfl

/-- Definitional unfolding of `scriptH22`. -/
theorem scriptH22_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH22 g p θStar t = g.h22₂ - g.h22₂ * Real.cos (2 * p.ω₂ * t) +
      (2 / p.a₂) * (g.lin2₂ + g.h21₂ * θStar 0 + g.h22₂ * θStar 1) * Real.sin (p.ω₂ * t) +
      (g.h21₂ * p.a₁ / p.a₂) *
        (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t)) := by rfl

/-- Exact time-varying matrix `ℋ(t)` in the expansion of `Ĝ(t)` around `θ*`. -/
noncomputable def scriptH (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (scriptH11 g p θStar t) (fun _ ↦ scriptH12 g p θStar t) j)
      (fun _ ↦ Fin.cases (scriptH21 g p θStar t) (fun _ ↦ scriptH22 g p θStar t) j) i

@[simp]
theorem scriptH_00 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH g p θStar t 0 0 = scriptH11 g p θStar t := by rfl

@[simp]
theorem scriptH_01 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH g p θStar t 0 1 = scriptH12 g p θStar t := by rfl

@[simp]
theorem scriptH_10 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH g p θStar t 1 0 = scriptH21 g p θStar t := by rfl

@[simp]
theorem scriptH_11 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH g p θStar t 1 1 = scriptH22 g p θStar t := by rfl

/-- Exact oscillatory disturbance `δ₁(t)` in the expansion of `Ĝ₁(t)` around `θ*`. -/
noncomputable def delta1 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (3 * g.h11₁ * p.a₁ / 4) * Real.sin (p.ω₁ * t) -
    (g.h11₁ * p.a₁ / 4) * Real.sin (3 * p.ω₁ * t) +
    (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.sin (p.ω₁ * t) -
    (g.h22₁ * p.a₂ ^ 2 / (4 * p.a₁)) * Real.sin ((p.ω₁ - 2 * p.ω₂) * t) -
    (g.h22₁ * p.a₂ ^ 2 / (4 * p.a₁)) * Real.sin ((p.ω₁ + 2 * p.ω₂) * t) +
    (g.h12₁ * p.a₂) * Real.sin (p.ω₂ * t) +
    (g.h12₁ * p.a₂ / 2) * Real.sin ((2 * p.ω₁ - p.ω₂) * t) -
    (g.h12₁ * p.a₂ / 2) * Real.sin ((2 * p.ω₁ + p.ω₂) * t) -
    (g.lin1₁ + g.h11₁ * θStar 0 + g.h12₁ * θStar 1) * Real.cos (2 * p.ω₁ * t) +
    ((p.a₂ / p.a₁) * (g.lin2₁ + g.h12₁ * θStar 0 + g.h22₁ * θStar 1)) *
      (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) +
    (2 / p.a₁) * g.payoff1 θStar * Real.sin (p.ω₁ * t)

/-- Definitional unfolding of `delta1`. -/
theorem delta1_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    delta1 g p θStar t =
      (3 * g.h11₁ * p.a₁ / 4) * Real.sin (p.ω₁ * t) -
      (g.h11₁ * p.a₁ / 4) * Real.sin (3 * p.ω₁ * t) +
      (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.sin (p.ω₁ * t) -
      (g.h22₁ * p.a₂ ^ 2 / (4 * p.a₁)) * Real.sin ((p.ω₁ - 2 * p.ω₂) * t) -
      (g.h22₁ * p.a₂ ^ 2 / (4 * p.a₁)) * Real.sin ((p.ω₁ + 2 * p.ω₂) * t) +
      (g.h12₁ * p.a₂) * Real.sin (p.ω₂ * t) +
      (g.h12₁ * p.a₂ / 2) * Real.sin ((2 * p.ω₁ - p.ω₂) * t) -
      (g.h12₁ * p.a₂ / 2) * Real.sin ((2 * p.ω₁ + p.ω₂) * t) -
      (g.lin1₁ + g.h11₁ * θStar 0 + g.h12₁ * θStar 1) * Real.cos (2 * p.ω₁ * t) +
      ((p.a₂ / p.a₁) * (g.lin2₁ + g.h12₁ * θStar 0 + g.h22₁ * θStar 1)) *
        (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) +
      (2 / p.a₁) * g.payoff1 θStar * Real.sin (p.ω₁ * t) := by rfl

/-- Exact oscillatory disturbance `δ₂(t)` in the expansion of `Ĝ₂(t)` around `θ*`. -/
noncomputable def delta2 (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (3 * g.h22₂ * p.a₂ / 4) * Real.sin (p.ω₂ * t) -
    (g.h22₂ * p.a₂ / 4) * Real.sin (3 * p.ω₂ * t) +
    (g.h11₂ * p.a₁ ^ 2 / (2 * p.a₂)) * Real.sin (p.ω₂ * t) -
    (g.h11₂ * p.a₁ ^ 2 / (4 * p.a₂)) * Real.sin ((p.ω₂ - 2 * p.ω₁) * t) -
    (g.h11₂ * p.a₁ ^ 2 / (4 * p.a₂)) * Real.sin ((p.ω₂ + 2 * p.ω₁) * t) +
    (g.h21₂ * p.a₁) * Real.sin (p.ω₁ * t) +
    (g.h21₂ * p.a₁ / 2) * Real.sin ((2 * p.ω₂ - p.ω₁) * t) -
    (g.h21₂ * p.a₁ / 2) * Real.sin ((2 * p.ω₂ + p.ω₁) * t) -
    (g.lin2₂ + g.h21₂ * θStar 0 + g.h22₂ * θStar 1) * Real.cos (2 * p.ω₂ * t) +
    ((p.a₁ / p.a₂) * (g.lin1₂ + g.h11₂ * θStar 0 + g.h21₂ * θStar 1)) *
      (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t)) +
    (2 / p.a₂) * g.payoff2 θStar * Real.sin (p.ω₂ * t)

/-- Definitional unfolding of `delta2`. -/
theorem delta2_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    delta2 g p θStar t =
      (3 * g.h22₂ * p.a₂ / 4) * Real.sin (p.ω₂ * t) -
      (g.h22₂ * p.a₂ / 4) * Real.sin (3 * p.ω₂ * t) +
      (g.h11₂ * p.a₁ ^ 2 / (2 * p.a₂)) * Real.sin (p.ω₂ * t) -
      (g.h11₂ * p.a₁ ^ 2 / (4 * p.a₂)) * Real.sin ((p.ω₂ - 2 * p.ω₁) * t) -
      (g.h11₂ * p.a₁ ^ 2 / (4 * p.a₂)) * Real.sin ((p.ω₂ + 2 * p.ω₁) * t) +
      (g.h21₂ * p.a₁) * Real.sin (p.ω₁ * t) +
      (g.h21₂ * p.a₁ / 2) * Real.sin ((2 * p.ω₂ - p.ω₁) * t) -
      (g.h21₂ * p.a₁ / 2) * Real.sin ((2 * p.ω₂ + p.ω₁) * t) -
      (g.lin2₂ + g.h21₂ * θStar 0 + g.h22₂ * θStar 1) * Real.cos (2 * p.ω₂ * t) +
      ((p.a₁ / p.a₂) * (g.lin1₂ + g.h11₂ * θStar 0 + g.h21₂ * θStar 1)) *
        (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t)) +
      (2 / p.a₂) * g.payoff2 θStar * Real.sin (p.ω₂ * t) := by rfl

/-- Vector disturbance `δ(t) = [δ₁(t), δ₂(t)]ᵀ`. -/
noncomputable def deltaVec (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    Fin 2 → ℝ :=
  ![delta1 g p θStar t, delta2 g p θStar t]

@[simp]
theorem deltaVec_zero (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    deltaVec g p θStar t 0 = delta1 g p θStar t := by rfl

@[simp]
theorem deltaVec_one (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    deltaVec g p θStar t 1 = delta2 g p θStar t := by rfl

/-- Local linearized pseudogradient estimate `Ĝ^lin(t) = ℋ(t) θ̃ + δ(t)`. -/
noncomputable def pseudoGradEstLin (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ)
    (t : ℝ) (θTilde : Fin 2 → ℝ) : Fin 2 → ℝ :=
  scriptH g p θStar t *ᵥ θTilde + deltaVec g p θStar t

/-- Definitional unfolding of `pseudoGradEstLin`. -/
theorem pseudoGradEstLin_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ)
    (t : ℝ) (θTilde : Fin 2 → ℝ) :
    pseudoGradEstLin g p θStar t θTilde =
      scriptH g p θStar t *ᵥ θTilde + deltaVec g p θStar t := by rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` induced by a `2 × 2` real matrix. -/
noncomputable def matToEuclidCLM (A : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    (Matrix.mulVecLin A)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toContinuousLinearMap

@[simp]
theorem matToEuclidCLM_apply_ofLp (A : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (matToEuclidCLM A z).ofLp i = (A *ᵥ z.ofLp) i := by rfl

/-- Coordinate `0` of `matToEuclidCLM A z`. -/
theorem matToEuclidCLM_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (matToEuclidCLM A z).ofLp 0 = A 0 0 * z.ofLp 0 + A 0 1 * z.ofLp 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Coordinate `1` of `matToEuclidCLM A z`. -/
theorem matToEuclidCLM_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (matToEuclidCLM A z).ofLp 1 = A 1 0 * z.ofLp 0 + A 1 1 * z.ofLp 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem matToEuclidCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matToEuclidCLM (A * B) = (matToEuclidCLM A).comp (matToEuclidCLM B) := by
  ext z i
  change ((A * B) *ᵥ z.ofLp) i = (A *ᵥ (B *ᵥ z.ofLp)) i
  rw [Matrix.mulVec_mulVec]

@[simp]
theorem matToEuclidCLM_one :
    matToEuclidCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext z i
  simp

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` given by `H`. -/
noncomputable def hessianCLM (g : DuopolyGame) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matToEuclidCLM g.hessian

/-- Definitional unfolding of `hessianCLM`. -/
theorem hessianCLM_def (g : DuopolyGame) : hessianCLM g = matToEuclidCLM g.hessian := by rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` given by `H⁻¹`. -/
noncomputable def hessianInvCLM (g : DuopolyGame) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matToEuclidCLM g.hessian⁻¹

/-- Definitional unfolding of `hessianInvCLM`. -/
theorem hessianInvCLM_def (g : DuopolyGame) :
    hessianInvCLM g = matToEuclidCLM g.hessian⁻¹ := by rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` given by `K = diag(K₁, K₂)`. -/
noncomputable def gainCLM (K₁ K₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matToEuclidCLM (gainMatrix K₁ K₂)

/-- Definitional unfolding of `gainCLM`. -/
theorem gainCLM_def (K₁ K₂ : ℝ) : gainCLM K₁ K₂ = matToEuclidCLM (gainMatrix K₁ K₂) := by rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` given by `H * K`. -/
noncomputable def avgMatrixCLM (g : DuopolyGame) (K₁ K₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matToEuclidCLM (g.hessian * gainMatrix K₁ K₂)

/-- Definitional unfolding of `avgMatrixCLM`. -/
theorem avgMatrixCLM_def (g : DuopolyGame) (K₁ K₂ : ℝ) :
    avgMatrixCLM g K₁ K₂ = matToEuclidCLM (g.hessian * gainMatrix K₁ K₂) := by rfl

/-- Unscaled average Filippov set-valued vector field `z ↦ (H * K) '' Sgn(z)` in `t`-time. -/
noncomputable def avgSetFieldOrig (g : DuopolyGame) (K₁ K₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (avgMatrixCLM g K₁ K₂) '' ODE.euclideanSetValuedSgn z

/-- Definitional unfolding of `avgSetFieldOrig`. -/
theorem avgSetFieldOrig_def (g : DuopolyGame) (K₁ K₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    avgSetFieldOrig g K₁ K₂ z = (avgMatrixCLM g K₁ K₂) '' ODE.euclideanSetValuedSgn z := by rfl

@[simp]
theorem mem_avgSetFieldOrig_iff {g : DuopolyGame} {K₁ K₂ : ℝ}
    {z v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ avgSetFieldOrig g K₁ K₂ z ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn z, avgMatrixCLM g K₁ K₂ η = v := by rfl

/-- Time-scaled average Filippov set-valued vector field `z ↦ ((1/ω) H K) '' Sgn(z)` in
`t̄ = ω t`-time. -/
noncomputable def avgSetField (g : DuopolyGame) (K₁ K₂ ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((1 / ω) • avgMatrixCLM g K₁ K₂) '' ODE.euclideanSetValuedSgn z

/-- Definitional unfolding of `avgSetField`. -/
theorem avgSetField_def (g : DuopolyGame) (K₁ K₂ ω : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    avgSetField g K₁ K₂ ω z =
      ((1 / ω) • avgMatrixCLM g K₁ K₂) '' ODE.euclideanSetValuedSgn z := by rfl

@[simp]
theorem mem_avgSetField_iff {g : DuopolyGame} {K₁ K₂ ω : ℝ}
    {z v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ avgSetField g K₁ K₂ ω z ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn z, (1 / ω) • avgMatrixCLM g K₁ K₂ η = v := by rfl

/-- Parameter-error average Filippov set-valued vector field `θ̃ ↦ K '' Sgn(H θ̃)` in `t`-time. -/
noncomputable def avgThetaSetFieldOrig (g : DuopolyGame) (K₁ K₂ : ℝ)
    (θTilde : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (gainCLM K₁ K₂) '' ODE.euclideanSetValuedSgn (hessianCLM g θTilde)

/-- Definitional unfolding of `avgThetaSetFieldOrig`. -/
theorem avgThetaSetFieldOrig_def (g : DuopolyGame) (K₁ K₂ : ℝ)
    (θTilde : EuclideanSpace ℝ (Fin 2)) :
    avgThetaSetFieldOrig g K₁ K₂ θTilde =
      (gainCLM K₁ K₂) '' ODE.euclideanSetValuedSgn (hessianCLM g θTilde) := by rfl

@[simp]
theorem mem_avgThetaSetFieldOrig_iff {g : DuopolyGame} {K₁ K₂ : ℝ}
    {θTilde v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ avgThetaSetFieldOrig g K₁ K₂ θTilde ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn (hessianCLM g θTilde), gainCLM K₁ K₂ η = v := by rfl

/-- Time-scaled parameter-error average Filippov set-valued vector field
`θ̃ ↦ ((1/ω) K) '' Sgn(H θ̃)` in `t̄ = ω t`-time. -/
noncomputable def avgThetaSetField (g : DuopolyGame) (K₁ K₂ ω : ℝ)
    (θTilde : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((1 / ω) • gainCLM K₁ K₂) '' ODE.euclideanSetValuedSgn (hessianCLM g θTilde)

/-- Definitional unfolding of `avgThetaSetField`. -/
theorem avgThetaSetField_def (g : DuopolyGame) (K₁ K₂ ω : ℝ)
    (θTilde : EuclideanSpace ℝ (Fin 2)) :
    avgThetaSetField g K₁ K₂ ω θTilde =
      ((1 / ω) • gainCLM K₁ K₂) '' ODE.euclideanSetValuedSgn (hessianCLM g θTilde) := by rfl

@[simp]
theorem mem_avgThetaSetField_iff {g : DuopolyGame} {K₁ K₂ ω : ℝ}
    {θTilde v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ avgThetaSetField g K₁ K₂ ω θTilde ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn (hessianCLM g θTilde),
        (1 / ω) • gainCLM K₁ K₂ η = v := by rfl

end

end Papers.arxiv_2405_15762
