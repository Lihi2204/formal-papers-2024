module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05369.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

/-!
# Stochastic Optimal Control for the Coupled SIR-Replicator Model

Formalization of the stochastic optimal control problem in Balogh and Oraby (`arXiv:2411.05369`,
`main_2.tex`, `\eqref{SIR3.1}` at lines 415–429 and Appendix `\ref{optimal}` at lines 1107–1171)
under standard Lean axioms.

## Main declarations

* `ControlWeights`, `controlledDrift`, `controlledDiff`, `IsAdmissibleControl`,
  `IsControlledSIRSolution`, `runningCost`, `objectiveFunctional`: controlled SDE `\eqref{SIR3.1}`,
  admissible `[0, u_max]` controls, quadratic running cost, and objective `J(u)`.
* `hamiltonian`, `hamiltonian_eq_expanded`, `optimalControl`, `hasDerivAt_hamiltonian_u`,
  `strictConcaveOn_hamiltonian_u`, `optimalControl_mem_Icc`, `hamiltonian_optimalControl_max`,
  `optimalControl_unique`, `optimal_control_feedback_eq`: concavity in `u` and `\eqref{ustar}`.
* `hasDerivAt_hamiltonian_s`, `hasDerivAt_hamiltonian_i`, `hasDerivAt_hamiltonian_x`,
  `neg_deriv_hamiltonian_*`, `paperAdjointVolatility`, `neg_deriv_hamiltonian_*_sub`: partial
  derivatives of `H` and adjoint BSDE drift `-∂H/∂y`.
* `exists_controlledSIRSolution_and_optimalControl_witness`,
  `exists_paperAdjointBSDE_factor_two_mismatch`: non-vacuous witnesses and erratum check.

## Formalization Notes

* **Adjoint BSDE drift factor (`main_2.tex:1166–1169`)**: In the stochastic maximum principle
  (`main_2.tex:1154`), `q(t)` is an adapted martingale-representation volatility process rather
  than `q_j = g_j(y) p_j` (and `W₁` drives both `S` and `I` while `W₂` drives `x`). Moreover, under
  the paper's substitution `q₁ = -σ₁ p₁ S I`, `q₂ = σ₁ p₂ S I`,
  `q₃ = κ √(σ₂² + σ₃²) p₃ x (1 - x)` matching `main_2.tex:1166–1169`, differentiating `H`
  (`main_2.tex:1140–1143`) gives coefficient `1` (not `2`) on `σ₁² S I² (p₁ + p₂)`,
  `σ₁² S² I (p₁ + p₂)`, and `κ² (σ₂² + σ₃²) p₃ x (1 - x) (1 - 2 x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05369

open MeasureTheory ProbabilityTheory Filter Set intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal

/-! ### 1. Controlled System, Admissible Controls, and Objective Functional -/

/-- Weights, control upper bound `u_max`, and finite horizon `T_f` (`main_2.tex:1127–1132`). -/
@[ext]
structure ControlWeights where
  /-- Penalty weight `α₁ ≥ 0` on susceptible proportion `S(t)`. -/
  α₁ : ℝ
  /-- Penalty weight `α₂ ≥ 0` on infected proportion `I(t)`. -/
  α₂ : ℝ
  /-- Quadratic control cost weight `α₃ ≥ 0` (`α₃ > 0` for `\eqref{ustar}`). -/
  α₃ : ℝ
  /-- Upper bound `u_max ∈ [0, 1)` on vaccination cost reduction. -/
  uMax : ℝ
  /-- Finite control time horizon `T_f > 0`. -/
  Tf : ℝ
  hα₁ : 0 ≤ α₁
  hα₂ : 0 ≤ α₂
  hα₃ : 0 ≤ α₃
  huMax_nonneg : 0 ≤ uMax
  huMax_lt_one : uMax < 1
  hTf : 0 < Tf

/-- Controlled drift `f(y, u) = (f₁, f₂, f₃)` (`\eqref{SIR3.1}`, `main_2.tex:1114–1116`). -/
def controlledDrift (p : ModelParams) (s i x u : ℝ) : Fin 3 → ℝ
  | 0 => p.sirDriftS s i x
  | 1 => p.sirDriftI s i x
  | 2 => p.κ * x * (1 - x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
      p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x))

/-- Unapplied definitional equation for `controlledDrift`. -/
lemma controlledDrift_def (p : ModelParams) (s i x u : ℝ) :
    controlledDrift p s i x u = fun j ↦ match j with
      | 0 => p.sirDriftS s i x | 1 => p.sirDriftI s i x
      | 2 => p.κ * x * (1 - x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
          p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) := by rfl

/-- First coordinate `f₁(y, u)` of `controlledDrift`. -/
@[simp, grind =] lemma controlledDrift_zero (p : ModelParams) (s i x u : ℝ) :
    controlledDrift p s i x u 0 = p.sirDriftS s i x := by rfl

/-- Second coordinate `f₂(y, u)` of `controlledDrift`. -/
@[simp, grind =] lemma controlledDrift_one (p : ModelParams) (s i x u : ℝ) :
    controlledDrift p s i x u 1 = p.sirDriftI s i x := by rfl

/-- Third coordinate `f₃(y, u)` of `controlledDrift`. -/
@[simp, grind =] lemma controlledDrift_two (p : ModelParams) (s i x u : ℝ) :
    controlledDrift p s i x u 2 = p.κ * x * (1 - x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
      p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) := by rfl

/-- Zero control `u = 0` recovers the uncontrolled replicator drift `sirDriftX`. -/
lemma controlledDrift_two_zero (p : ModelParams) (s i x : ℝ) :
    controlledDrift p s i x 0 2 = p.sirDriftX s i x := by simp [ModelParams.sirDriftX_def]

/-- Controlled diffusion `g(y) = (g₁, g₂, g₃)` (`main_2.tex:1122–1124`). -/
def controlledDiff (p : ModelParams) (s i x : ℝ) : Fin 3 → ℝ
  | 0 => p.sirDiffS s i x | 1 => p.sirDiffI s i x | 2 => p.sirDiffX s i x

/-- Unapplied definitional equation for `controlledDiff`. -/
lemma controlledDiff_def (p : ModelParams) (s i x : ℝ) :
    controlledDiff p s i x = fun j ↦ match j with
      | 0 => p.sirDiffS s i x | 1 => p.sirDiffI s i x | 2 => p.sirDiffX s i x := by rfl

/-- First coordinate `g₁(y)` of `controlledDiff`. -/
@[simp, grind =] lemma controlledDiff_zero (p : ModelParams) (s i x : ℝ) :
    controlledDiff p s i x 0 = p.sirDiffS s i x := by rfl

/-- Second coordinate `g₂(y)` of `controlledDiff`. -/
@[simp, grind =] lemma controlledDiff_one (p : ModelParams) (s i x : ℝ) :
    controlledDiff p s i x 1 = p.sirDiffI s i x := by rfl

/-- Third coordinate `g₃(y)` of `controlledDiff`. -/
@[simp, grind =] lemma controlledDiff_two (p : ModelParams) (s i x : ℝ) :
    controlledDiff p s i x 2 = p.sirDiffX s i x := by rfl

/-- Admissibility of a control process `u` on `(0, T_f]` (`main_2.tex:1131`). -/
def IsAdmissibleControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (w : ControlWeights) (u : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ u ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ∈ Ioc 0 w.Tf → u t ω ∈ Icc 0 w.uMax

/-- Characterization of `IsAdmissibleControl`. -/
@[simp, grind =] lemma isAdmissibleControl_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (w : ControlWeights) (u : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleControl ℱ P w u ↔ IsStronglyPredictable ℱ u ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ∈ Ioc 0 w.Tf → u t ω ∈ Icc 0 w.uMax := Iff.rfl

/-- Strong solution `(S, I, x)` to the controlled SDE `\eqref{SIR3.1}` with control `u`. -/
structure IsControlledSIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (p : ModelParams) (w : ControlWeights) (S I x u : ℝ≥0 → Ω → ℝ) : Prop where
  hW₁ : IsFilteredPreBrownianReal ℱ W₁ P
  hW₂ : IsFilteredPreBrownianReal ℱ W₂ P
  hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω)
  hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)
  hu_adm : IsAdmissibleControl ℱ P w u
  hS_ito : IsItoProcess ℱ W₁ P S (fun t ω ↦ controlledDrift p (S t ω) (I t ω) (x t ω) (u t ω) 0)
    (fun t ω ↦ controlledDiff p (S t ω) (I t ω) (x t ω) 0)
  hI_ito : IsItoProcess ℱ W₁ P I (fun t ω ↦ controlledDrift p (S t ω) (I t ω) (x t ω) (u t ω) 1)
    (fun t ω ↦ controlledDiff p (S t ω) (I t ω) (x t ω) 1)
  hx_ito : IsItoProcess ℱ W₂ P x (fun t ω ↦ controlledDrift p (S t ω) (I t ω) (x t ω) (u t ω) 2)
    (fun t ω ↦ controlledDiff p (S t ω) (I t ω) (x t ω) 2)
  ae_in_simplex : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex

/-- Characterization of `IsControlledSIRSolution`. -/
lemma isControlledSIRSolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {w : ControlWeights} {S I x u : ℝ≥0 → Ω → ℝ} :
    IsControlledSIRSolution ℱ P W₁ W₂ p w S I x u ↔
      IsFilteredPreBrownianReal ℱ W₁ P ∧ IsFilteredPreBrownianReal ℱ W₂ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω)) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)) ∧
      IsAdmissibleControl ℱ P w u ∧
      IsItoProcess ℱ W₁ P S (fun t ω ↦ controlledDrift p (S t ω) (I t ω) (x t ω) (u t ω) 0)
        (fun t ω ↦ controlledDiff p (S t ω) (I t ω) (x t ω) 0) ∧
      IsItoProcess ℱ W₁ P I (fun t ω ↦ controlledDrift p (S t ω) (I t ω) (x t ω) (u t ω) 1)
        (fun t ω ↦ controlledDiff p (S t ω) (I t ω) (x t ω) 1) ∧
      IsItoProcess ℱ W₂ P x (fun t ω ↦ controlledDrift p (S t ω) (I t ω) (x t ω) (u t ω) 2)
        (fun t ω ↦ controlledDiff p (S t ω) (I t ω) (x t ω) 2) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- A controlled solution with `u = 0` reduces to `IsCoupledSIRSolution`. -/
lemma IsControlledSIRSolution.toIsCoupledSIRSolution_of_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} {p : ModelParams} {w : ControlWeights} {S I x : ℝ≥0 → Ω → ℝ}
    (h : IsControlledSIRSolution ℱ P W₁ W₂ p w S I x 0) :
    IsCoupledSIRSolution ℱ P W₁ W₂ p S I x :=
  ⟨h.1, h.2, h.3, h.4, h.6, h.7,
    (funext₂ fun t ω ↦ controlledDrift_two_zero p (S t ω) (I t ω) (x t ω)) ▸ h.8, h.9⟩

/-- An uncontrolled solution `IsCoupledSIRSolution` is a controlled solution at `u = 0`. -/
lemma IsCoupledSIRSolution.toIsControlledSIRSolution_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} {p : ModelParams} (w : ControlWeights) {S I x : ℝ≥0 → Ω → ℝ}
    (h : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    IsControlledSIRSolution ℱ P W₁ W₂ p w S I x 0 :=
  ⟨h.1, h.2, h.3, h.4, ⟨stronglyMeasurable_const, .of_forall fun _ _ _ ↦ ⟨le_rfl, w.huMax_nonneg⟩⟩,
    h.5, h.6, (funext₂ fun t ω ↦ controlledDrift_two_zero p (S t ω) (I t ω) (x t ω)) ▸ h.7, h.8⟩

/-- Quadratic running cost `l(y, u) = α₁ S + α₂ I + (α₃ / 2) u²` (`main_2.tex:1129, 1137`). -/
def runningCost (w : ControlWeights) (s i u : ℝ) : ℝ := w.α₁ * s + w.α₂ * i + (w.α₃ / 2) * u ^ 2

/-- Unapplied definitional equation for `runningCost`. -/
lemma runningCost_def (w : ControlWeights) :
    runningCost w = fun s i u ↦ w.α₁ * s + w.α₂ * i + (w.α₃ / 2) * u ^ 2 := by rfl

/-- Evaluation of `runningCost`. -/
@[simp, grind =] lemma runningCost_apply (w : ControlWeights) (s i u : ℝ) :
    runningCost w s i u = w.α₁ * s + w.α₂ * i + (w.α₃ / 2) * u ^ 2 := by rfl

/-- On nonnegative state coordinates `(s, i)`, `runningCost` is nonnegative. -/
lemma runningCost_nonneg (w : ControlWeights) {s i : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) (u : ℝ) :
    0 ≤ runningCost w s i u := by
  have := w.hα₁; have := w.hα₂; have := w.hα₃; rw [runningCost_apply]; positivity

/-- Expected quadratic objective `J(u) = -E[∫₀^{T_f} l(y(t), u(t)) dt]` (`main_2.tex:1129`). -/
def objectiveFunctional {Ω : Type*} [MeasurableSpace Ω]
    (w : ControlWeights) (P : Measure Ω) (S I u : ℝ≥0 → Ω → ℝ) : ℝ :=
  -∫ ω, (∫ t in (0 : ℝ)..w.Tf,
    runningCost w (S t.toNNReal ω) (I t.toNNReal ω) (u t.toNNReal ω)) ∂P

/-- Unapplied definitional equation for `objectiveFunctional`. -/
lemma objectiveFunctional_def {Ω : Type*} [MeasurableSpace Ω] (w : ControlWeights) (P : Measure Ω) :
    objectiveFunctional w P = fun S I u ↦ -∫ ω, (∫ t in (0 : ℝ)..w.Tf,
      runningCost w (S t.toNNReal ω) (I t.toNNReal ω) (u t.toNNReal ω)) ∂P := by rfl

/-- Evaluation of `objectiveFunctional`. -/
lemma objectiveFunctional_apply {Ω : Type*} [MeasurableSpace Ω]
    (w : ControlWeights) (P : Measure Ω) (S I u : ℝ≥0 → Ω → ℝ) :
    objectiveFunctional w P S I u = -∫ ω, (∫ t in (0 : ℝ)..w.Tf,
      runningCost w (S t.toNNReal ω) (I t.toNNReal ω) (u t.toNNReal ω)) ∂P := by rfl

/-- For almost surely nonnegative `(S, I)`, `J(u) ≤ 0`. -/
lemma objectiveFunctional_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (w : ControlWeights) (P : Measure Ω) {S I u : ℝ≥0 → Ω → ℝ}
    (hS : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ S t ω) (hI : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ I t ω) :
    objectiveFunctional w P S I u ≤ 0 := by
  rw [objectiveFunctional_apply, neg_nonpos]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hS, hI] with ω hSω hIω
  exact intervalIntegral.integral_nonneg w.hTf.le fun t _ ↦ runningCost_nonneg w (hSω _) (hIω _) _

/-! ### 2. Pontryagin Hamiltonian, Strict Concavity in `u`, and Closed-Form `u*` -/

/-- Pontryagin Hamiltonian `H(y, u, p, q) = -l(y, u) + ⟨f(y, u), p⟩ + ⟨g(y), q⟩`
(`main_2.tex:1135`). -/
def hamiltonian (p : ModelParams) (w : ControlWeights) (s i x u : ℝ) (pv qv : Fin 3 → ℝ) : ℝ :=
  -runningCost w s i u + ∑ j : Fin 3, controlledDrift p s i x u j * pv j +
    ∑ j : Fin 3, controlledDiff p s i x j * qv j

/-- Unapplied definitional equation for `hamiltonian`. -/
lemma hamiltonian_def (p : ModelParams) (w : ControlWeights) :
    hamiltonian p w = fun s i x u pv qv ↦ -runningCost w s i u +
      ∑ j : Fin 3, controlledDrift p s i x u j * pv j +
      ∑ j : Fin 3, controlledDiff p s i x j * qv j := by rfl

/-- Exact expanded expression for `H(y, u, p, q)` matching `main_2.tex:1140–1143`. -/
theorem hamiltonian_eq_expanded (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    hamiltonian p w s i x u pv qv =
      -w.α₁ * s - w.α₂ * i - (w.α₃ / 2) * u ^ 2 +
        pv 0 * (p.μ * (1 - x) - p.β * s * i - p.μ * s) +
        pv 1 * (p.β * s * i - (p.μ + p.γ) * i) +
        pv 2 * (p.κ * x * (1 - x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
          p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x))) +
        qv 0 * (-p.σ₁ * s * i) + qv 1 * (p.σ₁ * s * i) +
        qv 2 * (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x * (1 - x)) := by
  rw [hamiltonian_def]
  simp only [Fin.sum_univ_three, runningCost_apply, controlledDrift_zero, controlledDrift_one,
    controlledDrift_two, controlledDiff_zero, controlledDiff_one, controlledDiff_two,
    ModelParams.sirDriftS_def, ModelParams.sirDriftI_def, ModelParams.sirDiffS_def,
    ModelParams.sirDiffI_def, ModelParams.sirDiffX_def]
  ring

/-- Closed-form optimal feedback control `\eqref{ustar}` (`main_2.tex:1162`). -/
def optimalControl (p : ModelParams) (w : ControlWeights) (x p₃ : ℝ) : ℝ :=
  max 0 (min ((p.κ * p.ω / w.α₃) * p₃ * x * (1 - x)) w.uMax)

/-- Unapplied definitional equation for `optimalControl`. -/
lemma optimalControl_def (p : ModelParams) (w : ControlWeights) :
    optimalControl p w = fun x p₃ ↦
      max 0 (min ((p.κ * p.ω / w.α₃) * p₃ * x * (1 - x)) w.uMax) := by rfl

/-- Evaluation of `optimalControl`. -/
lemma optimalControl_apply (p : ModelParams) (w : ControlWeights) (x p₃ : ℝ) :
    optimalControl p w x p₃ =
      max 0 (min ((p.κ * p.ω / w.α₃) * p₃ * x * (1 - x)) w.uMax) := by rfl

/-- Admissibility of `optimalControl`: `u* ∈ [0, u_max]`. -/
theorem optimalControl_mem_Icc (p : ModelParams) (w : ControlWeights) (x p₃ : ℝ) :
    optimalControl p w x p₃ ∈ Icc 0 w.uMax :=
  ⟨le_max_left _ _, max_le w.huMax_nonneg (min_le_right _ _)⟩

/-- Exact partial derivative `∂H/∂u = -α₃ u + κ ω p₃ x (1 - x)` (`main_2.tex:1158`). -/
theorem hasDerivAt_hamiltonian_u (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    HasDerivAt (fun v ↦ hamiltonian p w s i x v pv qv)
      (-w.α₃ * u + p.κ * p.ω * pv 2 * x * (1 - x)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ -(w.α₃ / 2) * v ^ 2) (-w.α₃ * u) u := by
    convert (hasDerivAt_pow 2 u).const_mul (-(w.α₃ / 2)) using 1; ring
  have h2 := (hasDerivAt_id u).const_mul (p.κ * p.ω * pv 2 * x * (1 - x))
  have hd := (h1.add h2).add_const (hamiltonian p w s i x 0 pv qv)
  rw [show -w.α₃ * u + p.κ * p.ω * pv 2 * x * (1 - x) =
    -w.α₃ * u + p.κ * p.ω * pv 2 * x * (1 - x) * 1 by ring]
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  dsimp only; simp only [Pi.add_apply, id_eq]; rw [hamiltonian_eq_expanded, hamiltonian_eq_expanded]
  ring

/-- Critical-point equivalence `∂H/∂u = 0 ↔ u = (κ ω / α₃) p₃ x (1 - x)` for `α₃ > 0`. -/
lemma hasDerivAt_hamiltonian_u_eq_zero_iff (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (x u p₃ : ℝ) :
    -w.α₃ * u + p.κ * p.ω * p₃ * x * (1 - x) = 0 ↔
      u = (p.κ * p.ω / w.α₃) * p₃ * x * (1 - x) := by
  have hne : w.α₃ ≠ 0 := hα₃.ne'
  constructor <;> intro h
  · field_simp; linarith
  · rw [h]; field_simp; ring

/-- When `α₃ > 0`, `u ↦ H(y, u, p, q)` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_hamiltonian_u (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x : ℝ) (pv qv : Fin 3 → ℝ) :
    StrictConcaveOn ℝ univ (fun u ↦ hamiltonian p w s i x u pv qv) := by
  have hd := fun u ↦ hasDerivAt_hamiltonian_u p w s i x u pv qv
  refine StrictAnti.strictConcaveOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun u ↦ (hd u).continuousAt) fun u v huv ↦ ?_
  rw [(hd u).deriv, (hd v).deriv]; nlinarith

/-- When `α₃ > 0`, `u ↦ H(y, u, p, q)` is strictly concave on `[0, u_max]`. -/
theorem strictConcaveOn_hamiltonian_u_Icc (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x : ℝ) (pv qv : Fin 3 → ℝ) :
    StrictConcaveOn ℝ (Icc 0 w.uMax) (fun u ↦ hamiltonian p w s i x u pv qv) :=
  ⟨convex_Icc _ _, fun a _ b _ hab _ _ hc hd hcd ↦
    (strictConcaveOn_hamiltonian_u p w hα₃ s i x pv qv).2
      (mem_univ a) (mem_univ b) hab hc hd hcd⟩

private lemma hamiltonian_sub_eq_quad (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x u v : ℝ) (pv qv : Fin 3 → ℝ) :
    hamiltonian p w s i x v pv qv - hamiltonian p w s i x u pv qv =
      (w.α₃ / 2) * ((u - v) ^ 2 + 2 * (u - v) *
        (v - (p.κ * p.ω / w.α₃) * pv 2 * x * (1 - x))) := by
  have hne : w.α₃ ≠ 0 := hα₃.ne'
  rw [hamiltonian_eq_expanded, hamiltonian_eq_expanded]; field_simp; ring

/-- Quantitative quadratic lower bound on the Hamiltonian gap at `optimalControl`. -/
lemma hamiltonian_optimalControl_sub_ge (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x : ℝ) (pv qv : Fin 3 → ℝ) {u : ℝ} (hu : u ∈ Icc 0 w.uMax) :
    (w.α₃ / 2) * (u - optimalControl p w x (pv 2)) ^ 2 ≤
      hamiltonian p w s i x (optimalControl p w x (pv 2)) pv qv -
        hamiltonian p w s i x u pv qv := by
  set u0 : ℝ := (p.κ * p.ω / w.α₃) * pv 2 * x * (1 - x)
  set us : ℝ := optimalControl p w x (pv 2)
  have hus_def : us = max 0 (min u0 w.uMax) := rfl
  have hcross : 0 ≤ (u - us) * (us - u0) := by
    by_cases h0 : u0 ≤ 0
    · have hus0 : us = 0 := by rw [hus_def, min_eq_left (h0.trans w.huMax_nonneg), max_eq_left h0]
      rw [hus0]; exact mul_nonneg (sub_nonneg.mpr hu.1) (by linarith)
    · push Not at h0
      by_cases h1 : u0 ≤ w.uMax
      · have hus1 : us = u0 := by rw [hus_def, min_eq_left h1, max_eq_right h0.le]
        rw [hus1, sub_self, mul_zero]
      · push Not at h1
        have hus2 : us = w.uMax := by
          rw [hus_def, min_eq_right h1.le, max_eq_right w.huMax_nonneg]
        rw [hus2]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu.2) (sub_nonpos.mpr h1.le)
  rw [hamiltonian_sub_eq_quad p w hα₃ s i x u us pv qv]; nlinarith [hα₃]

/-- Global optimality of `optimalControl` on `[0, u_max]` (`main_2.tex:1147, 1162`). -/
theorem hamiltonian_optimalControl_max (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x : ℝ) (pv qv : Fin 3 → ℝ) {u : ℝ} (hu : u ∈ Icc 0 w.uMax) :
    hamiltonian p w s i x u pv qv ≤
      hamiltonian p w s i x (optimalControl p w x (pv 2)) pv qv := by
  have hgap := hamiltonian_optimalControl_sub_ge p w hα₃ s i x pv qv hu
  have hsq : 0 ≤ (w.α₃ / 2) * (u - optimalControl p w x (pv 2)) ^ 2 := by positivity
  linarith

/-- Uniqueness of the maximizer of `u ↦ H(y, u, p, q)` on `[0, u_max]` when `α₃ > 0`. -/
theorem optimalControl_unique (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x : ℝ) (pv qv : Fin 3 → ℝ) {u : ℝ} (hu : u ∈ Icc 0 w.uMax)
    (hmax : ∀ v ∈ Icc 0 w.uMax, hamiltonian p w s i x v pv qv ≤ hamiltonian p w s i x u pv qv) :
    u = optimalControl p w x (pv 2) := by
  have hgap := hamiltonian_optimalControl_sub_ge p w hα₃ s i x pv qv hu
  have hle := hmax (optimalControl p w x (pv 2)) (optimalControl_mem_Icc p w x (pv 2))
  have hsq0 : (u - optimalControl p w x (pv 2)) ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

/-- Exact feedback characterization (`\eqref{ustar}`, `main_2.tex:1162`). -/
theorem optimal_control_feedback_eq (p : ModelParams) (w : ControlWeights)
    (hα₃ : 0 < w.α₃) (s i x : ℝ) (pv qv : Fin 3 → ℝ) {u : ℝ} (hu : u ∈ Icc 0 w.uMax) :
    (∀ v ∈ Icc 0 w.uMax, hamiltonian p w s i x v pv qv ≤ hamiltonian p w s i x u pv qv) ↔
      u = max 0 (min ((p.κ * p.ω / w.α₃) * pv 2 * x * (1 - x)) w.uMax) :=
  ⟨fun h ↦ optimalControl_unique p w hα₃ s i x pv qv hu h,
    fun h _ hv ↦ by subst h; exact hamiltonian_optimalControl_max p w hα₃ s i x pv qv hv⟩

/-! ### 3. Partial Derivatives of the Hamiltonian and Adjoint BSDE Drifts -/

/-- Partial derivative `∂H/∂p_j = f_j(y, u)` recovering the state drift (`main_2.tex:1150`). -/
theorem hasDerivAt_hamiltonian_pv (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun r ↦ hamiltonian p w s i x u (Function.update pv j r) qv)
      (controlledDrift p s i x u j) (pv j) := by
  set c : ℝ := -runningCost w s i u +
    ∑ k ∈ Finset.univ.erase j, controlledDrift p s i x u k * pv k +
    ∑ k : Fin 3, controlledDiff p s i x k * qv k
  have hd := ((hasDerivAt_id (pv j)).const_mul (controlledDrift p s i x u j)).add_const c
  rw [show controlledDrift p s i x u j = controlledDrift p s i x u j * 1 by ring]
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  rw [hamiltonian_def]
  dsimp only [id_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  have hsum : ∑ k ∈ Finset.univ.erase j, controlledDrift p s i x u k * Function.update pv j r k =
      ∑ k ∈ Finset.univ.erase j, controlledDrift p s i x u k * pv k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum]; simp only [c]; ring

/-- Exact partial derivative `∂H/∂S` (`main_2.tex:1140–1143, 1154`). -/
theorem hasDerivAt_hamiltonian_s (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    HasDerivAt (fun s' ↦ hamiltonian p w s' i x u pv qv)
      (-w.α₁ - pv 0 * (p.β * i + p.μ) + pv 1 * (p.β * i) + (-qv 0 + qv 1) * p.σ₁ * i) s := by
  set a : ℝ := -w.α₁ - pv 0 * (p.β * i + p.μ) + pv 1 * (p.β * i) + (-qv 0 + qv 1) * p.σ₁ * i
  have hd := ((hasDerivAt_id s).const_mul a).add_const (hamiltonian p w 0 i x u pv qv)
  rw [show a = a * 1 by ring]
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)
  dsimp only [id_eq]; rw [hamiltonian_eq_expanded, hamiltonian_eq_expanded]; simp only [a]; ring

/-- Exact partial derivative `∂H/∂I` (`main_2.tex:1140–1143, 1154`). -/
theorem hasDerivAt_hamiltonian_i (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    HasDerivAt (fun i' ↦ hamiltonian p w s i' x u pv qv)
      (-w.α₂ - pv 0 * (p.β * s) + pv 1 * (p.β * s - (p.μ + p.γ)) +
        pv 2 * (p.κ * x * (1 - x)) + (-qv 0 + qv 1) * p.σ₁ * s) i := by
  set a : ℝ := -w.α₂ - pv 0 * (p.β * s) + pv 1 * (p.β * s - (p.μ + p.γ)) +
    pv 2 * (p.κ * x * (1 - x)) + (-qv 0 + qv 1) * p.σ₁ * s
  have hd := ((hasDerivAt_id i).const_mul a).add_const (hamiltonian p w s 0 x u pv qv)
  rw [show a = a * 1 by ring]
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun i' ↦ ?_)
  dsimp only [id_eq]; rw [hamiltonian_eq_expanded, hamiltonian_eq_expanded]; simp only [a]; ring

/-- Exact partial derivative `∂H/∂x` (`main_2.tex:1140–1143, 1154`). -/
theorem hasDerivAt_hamiltonian_x (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    HasDerivAt (fun x' ↦ hamiltonian p w s i x' u pv qv)
      (-p.μ * pv 0 + p.κ * pv 2 *
        ((1 - 2 * x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
            p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) +
          (2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * x * (1 - x)) +
        qv 2 * (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (1 - 2 * x))) x := by
  set aφ : ℝ := 2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)
  set bφ : ℝ := -p.ω * (1 - u) + i - p.δ + p.κ * p.σ₃ ^ 2
  set c₀ : ℝ := -w.α₁ * s - w.α₂ * i - (w.α₃ / 2) * u ^ 2 +
    pv 0 * (p.μ - p.β * s * i - p.μ * s) + pv 1 * (p.β * s * i - (p.μ + p.γ) * i) +
    qv 0 * (-p.σ₁ * s * i) + qv 1 * (p.σ₁ * s * i)
  have hx1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2) (1 - 2 * x) x := by
    have h : HasDerivAt (fun z : ℝ ↦ z - z ^ 2) (1 - ↑2 * x ^ (2 - 1)) x :=
      (hasDerivAt_id x).sub (hasDerivAt_pow 2 x)
    rwa [show (1 - ↑2 * x ^ (2 - 1) : ℝ) = 1 - 2 * x by norm_num] at h
  have hφ : HasDerivAt (fun z : ℝ ↦ aφ * z + bφ) aφ x := by
    have h : HasDerivAt (fun z : ℝ ↦ aφ * z + bφ) (aφ * 1) x :=
      ((hasDerivAt_id x).const_mul aφ).add_const bφ
    rwa [mul_one] at h
  have hd := (((hasDerivAt_id x).const_mul (-p.μ * pv 0)).add
    ((hx1.mul hφ).const_mul (pv 2 * p.κ))).add
    (hx1.const_mul (qv 2 * (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2)))) |>.add_const c₀
  rw [show -p.μ * pv 0 + p.κ * pv 2 * ((1 - 2 * x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
          p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) + aφ * x * (1 - x)) +
        qv 2 * (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (1 - 2 * x)) =
    -p.μ * pv 0 * 1 + pv 2 * p.κ * ((1 - 2 * x) * (aφ * x + bφ) + (x - x ^ 2) * aφ) +
      qv 2 * (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * (1 - 2 * x) by
    simp only [aφ, bφ]; ring]
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)
  dsimp only; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
  rw [hamiltonian_eq_expanded]; simp only [aφ, bφ, c₀]; ring

/-- General adjoint BSDE drift `-∂H/∂S` in terms of `(p, q)` (`main_2.tex:1154`). -/
theorem neg_deriv_hamiltonian_s (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    -deriv (fun s' ↦ hamiltonian p w s' i x u pv qv) s =
      w.α₁ + pv 0 * (p.β * i + p.μ) - pv 1 * (p.β * i) + (qv 0 - qv 1) * p.σ₁ * i := by
  rw [(hasDerivAt_hamiltonian_s p w s i x u pv qv).deriv]; ring

/-- General adjoint BSDE drift `-∂H/∂I` in terms of `(p, q)` (`main_2.tex:1154`). -/
theorem neg_deriv_hamiltonian_i (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    -deriv (fun i' ↦ hamiltonian p w s i' x u pv qv) i =
      w.α₂ + pv 0 * (p.β * s) - pv 1 * (p.β * s - (p.μ + p.γ)) -
        p.κ * pv 2 * x * (1 - x) + (qv 0 - qv 1) * p.σ₁ * s := by
  rw [(hasDerivAt_hamiltonian_i p w s i x u pv qv).deriv]; ring

/-- General adjoint BSDE drift `-∂H/∂x` in terms of `(p, q)` (`main_2.tex:1154`). -/
theorem neg_deriv_hamiltonian_x (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv qv : Fin 3 → ℝ) :
    -deriv (fun x' ↦ hamiltonian p w s i x' u pv qv) x =
      p.μ * pv 0 - p.κ * pv 2 *
        ((1 - 2 * x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
            p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) +
          (2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * x * (1 - x)) -
        qv 2 * (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (1 - 2 * x)) := by
  rw [(hasDerivAt_hamiltonian_x p w s i x u pv qv).deriv]; ring

/-- Diffusion-coefficient substitution `q_j = g_j(y) p_j` matching `main_2.tex:1166–1169`. -/
def paperAdjointVolatility (p : ModelParams) (s i x : ℝ) (pv : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -p.σ₁ * pv 0 * s * i | 1 => p.σ₁ * pv 1 * s * i
  | 2 => p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * pv 2 * x * (1 - x)

/-- First coordinate of `paperAdjointVolatility`. -/
@[simp, grind =] lemma paperAdjointVolatility_zero (p : ModelParams) (s i x : ℝ) (pv : Fin 3 → ℝ) :
    paperAdjointVolatility p s i x pv 0 = -p.σ₁ * pv 0 * s * i := by rfl

/-- Second coordinate of `paperAdjointVolatility`. -/
@[simp, grind =] lemma paperAdjointVolatility_one (p : ModelParams) (s i x : ℝ) (pv : Fin 3 → ℝ) :
    paperAdjointVolatility p s i x pv 1 = p.σ₁ * pv 1 * s * i := by rfl

/-- Third coordinate of `paperAdjointVolatility`. -/
@[simp, grind =] lemma paperAdjointVolatility_two (p : ModelParams) (s i x : ℝ) (pv : Fin 3 → ℝ) :
    paperAdjointVolatility p s i x pv 2 =
      p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * pv 2 * x * (1 - x) := by rfl

/-- Substituting `paperAdjointVolatility` into `-∂H/∂S` gives coefficient `1` on `σ₁² S I²`. -/
theorem neg_deriv_hamiltonian_s_sub (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv : Fin 3 → ℝ) :
    -deriv (fun s' ↦ hamiltonian p w s' i x u pv (paperAdjointVolatility p s i x pv)) s =
      w.α₁ + pv 0 * (p.β * i + p.μ - p.σ₁ ^ 2 * s * i ^ 2) -
        pv 1 * (p.β * i + p.σ₁ ^ 2 * s * i ^ 2) := by
  rw [neg_deriv_hamiltonian_s]; simp only [paperAdjointVolatility_zero, paperAdjointVolatility_one]
  ring

/-- Substituting `paperAdjointVolatility` into `-∂H/∂I` gives coefficient `1` on `σ₁² S² I`. -/
theorem neg_deriv_hamiltonian_i_sub (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv : Fin 3 → ℝ) :
    -deriv (fun i' ↦ hamiltonian p w s i' x u pv (paperAdjointVolatility p s i x pv)) i =
      w.α₂ + pv 0 * (p.β * s - p.σ₁ ^ 2 * s ^ 2 * i) -
        pv 1 * (p.β * s - (p.μ + p.γ) + p.σ₁ ^ 2 * s ^ 2 * i) - p.κ * pv 2 * x * (1 - x) := by
  rw [neg_deriv_hamiltonian_i]; simp only [paperAdjointVolatility_zero, paperAdjointVolatility_one]
  ring

/-- Substituting `paperAdjointVolatility` into `-∂H/∂x` gives coefficient `1` on
`κ (σ₂² + σ₃²) x (1 - x) (1 - 2 x)`. -/
theorem neg_deriv_hamiltonian_x_sub (p : ModelParams) (w : ControlWeights)
    (s i x u : ℝ) (pv : Fin 3 → ℝ) :
    -deriv (fun x' ↦ hamiltonian p w s i x' u pv (paperAdjointVolatility p s i x pv)) x =
      p.μ * pv 0 - p.κ * pv 2 *
        ((1 - 2 * x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
            p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) +
          (2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * x * (1 - x) +
          p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x * (1 - x) * (1 - 2 * x)) := by
  rw [neg_deriv_hamiltonian_x]; simp only [paperAdjointVolatility_two]
  have hsq : Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) ^ 2 = p.σ₂ ^ 2 + p.σ₃ ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination -(p.κ ^ 2 * pv 2 * x * (1 - x) * (1 - 2 * x)) * hsq

/-! ### 4. Non-Vacuous Witnesses and Erratum Verification -/

private def witnessParams : ModelParams :=
  { μ := 1, β := 4, γ := 1, κ := 2, ω := 1, δ := 1, σ₁ := 1, σ₂ := 1, σ₃ := 1,
    hμ := by norm_num, hβ := by norm_num, hγ := by norm_num, hκ := by norm_num,
    hσ₁ := by norm_num, hσ₂ := by norm_num, hσ₃ := by norm_num }

private def witnessWeights : ControlWeights :=
  { α₁ := 1, α₂ := 2, α₃ := 4, uMax := 4 / 5, Tf := 2,
    hα₁ := by norm_num, hα₂ := by norm_num, hα₃ := by norm_num,
    huMax_nonneg := by norm_num, huMax_lt_one := by norm_num, hTf := by norm_num }

private lemma isItoProcess_const_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c : ℝ) {b g : ℝ≥0 → Ω → ℝ} (hb : b = 0) (hg : g = 0) :
    IsItoProcess ℱ W P (fun _ _ ↦ c) b g := by
  rw [hb, hg]; exact IsItoProcess.const hW hc stronglyMeasurable_const

/-- Non-vacuous witness of a controlled SIR-replicator solution `(S, I, x, u)` on a nontrivial
probability space with interior control `u ∈ (0, u_max)`, `J(u) < 0`, and an interior
state/costate achieving a strictly interior unique optimal control `u*`. -/
theorem exists_controlledSIRSolution_and_optimalControl_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ) (p : ModelParams) (w : ControlWeights)
      (S I x u : ℝ≥0 → Ω → ℝ) (s i x₀ : ℝ) (pv qv : Fin 3 → ℝ),
      Nontrivial Ω ∧ IsControlledSIRSolution ℱ P W₁ W₂ p w S I x u ∧
      objectiveFunctional w P S I u < 0 ∧ (s, i, x₀) ∈ interiorSimplex ∧
      optimalControl p w x₀ (pv 2) ∈ Ioo 0 w.uMax ∧
      ∀ v ∈ Icc 0 w.uMax, v ≠ optimalControl p w x₀ (pv 2) →
        hamiltonian p w s i x₀ v pv qv <
          hamiltonian p w s i x₀ (optimalControl p w x₀ (pv 2)) pv qv := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hItoSq, _⟩ := exists_isItoProcess_brownian_sq
  let S : ℝ≥0 → Ω → ℝ := 0; let I : ℝ≥0 → Ω → ℝ := 0
  let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1; let u : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
  have hcW := hItoSq.ae_continuous_W
  have hsol : IsControlledSIRSolution ℱ P W W witnessParams witnessWeights S I x u :=
    { hW₁ := hW, hW₂ := hW, hW₁_cont := hcW, hW₂_cont := hcW,
      hu_adm := ⟨stronglyMeasurable_const,
        .of_forall fun _ _ _ ↦ ⟨by norm_num, by norm_num [witnessWeights]⟩⟩,
      hS_ito := isItoProcess_const_eq hW hcW 0
        (by ext t ω; simp [S, I, x, witnessParams, ModelParams.sirDriftS_def])
        (by ext t ω; simp [S, I, ModelParams.sirDiffS_def]),
      hI_ito := isItoProcess_const_eq hW hcW 0
        (by ext t ω; simp [S, I, witnessParams, ModelParams.sirDriftI_def])
        (by ext t ω; simp [S, I, ModelParams.sirDiffI_def]),
      hx_ito := isItoProcess_const_eq hW hcW 1
        (by ext t ω; simp [x]) (by ext t ω; simp [x, ModelParams.sirDiffX_def]),
      ae_in_simplex := .of_forall fun _ _ ↦ ⟨le_rfl, le_rfl, by norm_num, by norm_num, le_rfl⟩ }
  have hJ : objectiveFunctional witnessWeights P S I u < 0 := by
    rw [objectiveFunctional_apply]
    simp_rw [show ∀ (t : ℝ) (ω : Ω), runningCost witnessWeights
        (S t.toNNReal ω) (I t.toNNReal ω) (u t.toNNReal ω) = 1 / 2 from fun _ _ ↦ by
      simp only [runningCost_apply, S, I, u, Pi.zero_apply, witnessWeights]; norm_num]
    simp [witnessWeights]
  let pv : Fin 3 → ℝ := ![1, 1, 1]
  let qv := paperAdjointVolatility witnessParams (1 / 2) (1 / 4) (1 / 4) pv
  have hustar : optimalControl witnessParams witnessWeights (1 / 4) (pv 2) = 3 / 32 := by
    simp only [optimalControl_apply, pv, Matrix.cons_val_two, witnessParams, witnessWeights]
    norm_num
  refine ⟨Ω, mΩ, P, hP, ℱ, W, W, witnessParams, witnessWeights, S, I, x, u,
    1 / 2, 1 / 4, 1 / 4, pv, qv, hNontriv, hsol, hJ,
    by simp [mem_interiorSimplex_iff]; norm_num, by rw [hustar]; simp [witnessWeights]; norm_num,
    fun v hv hvne ↦ ?_⟩
  have hgap := hamiltonian_optimalControl_sub_ge witnessParams witnessWeights
    (by norm_num [witnessWeights]) (1 / 2) (1 / 4) (1 / 4) pv qv hv
  have hsq : 0 < (v - optimalControl witnessParams witnessWeights (1 / 4) (pv 2)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hvne)
  have hα : (0 : ℝ) < witnessWeights.α₃ := by norm_num [witnessWeights]
  nlinarith

/-- Concrete interior witness verifying the factor-of-two mismatch between `-∂H/∂S`, `-∂H/∂I`,
`-∂H/∂x` (under `paperAdjointVolatility`) and the formulas printed in `main_2.tex:1166–1169`. -/
theorem exists_paperAdjointBSDE_factor_two_mismatch :
    ∃ (p : ModelParams) (w : ControlWeights) (s i x u : ℝ) (pv : Fin 3 → ℝ),
      (s, i, x) ∈ interiorSimplex ∧ u ∈ Icc 0 w.uMax ∧
      -deriv (fun s' ↦ hamiltonian p w s' i x u pv (paperAdjointVolatility p s i x pv)) s ≠
        w.α₁ + pv 0 * (p.β * i + p.μ - 2 * p.σ₁ ^ 2 * s * i ^ 2) -
          pv 1 * (p.β * i + 2 * p.σ₁ ^ 2 * s * i ^ 2) ∧
      -deriv (fun i' ↦ hamiltonian p w s i' x u pv (paperAdjointVolatility p s i x pv)) i ≠
        w.α₂ + pv 0 * (p.β * s - 2 * p.σ₁ ^ 2 * s ^ 2 * i) -
          pv 1 * (p.β * s - (p.μ + p.γ) + 2 * p.σ₁ ^ 2 * s ^ 2 * i) -
          p.κ * pv 2 * x * (1 - x) ∧
      -deriv (fun x' ↦ hamiltonian p w s i x' u pv (paperAdjointVolatility p s i x pv)) x ≠
        p.μ * pv 0 - p.κ * pv 2 *
          ((1 - 2 * x) * (-p.ω * (1 - u) + i + p.δ * (2 * x - 1) +
              p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) +
            (2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * x * (1 - x) +
            2 * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x * (1 - x) * (1 - 2 * x)) := by
  let pv : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨witnessParams, witnessWeights, 1 / 2, 1 / 4, 1 / 4, 1 / 2, pv,
    by simp [mem_interiorSimplex_iff]; norm_num, ⟨by norm_num, by norm_num [witnessWeights]⟩,
    ?_, ?_, ?_⟩
  · rw [neg_deriv_hamiltonian_s_sub]
    simp only [pv, Matrix.cons_val_zero, Matrix.cons_val_one, witnessParams, witnessWeights]
    norm_num
  · rw [neg_deriv_hamiltonian_i_sub]
    simp only [pv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      witnessParams, witnessWeights]
    norm_num
  · rw [neg_deriv_hamiltonian_x_sub]
    simp only [pv, Matrix.cons_val_zero, Matrix.cons_val_two, witnessParams]; norm_num

end Papers.arxiv_2411_05369
