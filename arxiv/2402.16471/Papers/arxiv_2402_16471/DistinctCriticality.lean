module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16471.SymmetryAndTaylor
public import Papers.arxiv_2402_16471.PerturbationAndErrata

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Distinct Criticality on Open Parameter Sets and Out-of-Phase Trajectories

Formalizes the main distinct-criticality existence theorems of Ocampo-Espindola, Kiss, Bick,
and Wedgwood (`arXiv:2402.16471`, Section 2):
1. Supercritical/subcritical bifurcation predicates at $\psi \in \{0, \pi\}$ and their bridges
   to `Bifurcation.IsBifurcationPoint`, `Bifurcation.IsBifurcationPointAlong`,
   `pitchfork_at_zero_of_transverse`, and `pitchfork_at_pi_of_transverse`.
2. Exact $r = 0$ sign-exchange theorem around $\alpha = \pi / 2$ for small $s \neq 0$ and
   $\gamma_3 \in (1/4, 1)$.
3. Uniform persistence of transverse supercritical/subcritical pitchfork bifurcations on open
   parameter boxes in both $\mathbb{R}^4$ (`threeHarmonicAmps`, `threeHarmonicShifts`) and
   $(\mathbb{N} \to \mathbb{R})^2$, yielding open-set distinct criticality for Figure 1(d),
   for three harmonics, and for all harmonic truncation orders $n \ge 3$ with nonzero higher
   harmonics $m > 3$ under the normalization $a_1 = 1$, $\gamma_1 = 0$.
4. Lifting phase-difference equilibria (`phaseDiffField = 0`) and emerging pitchfork branches
   back to genuine out-of-phase phase-locked solutions of the Eq. (2) coupled phase system
   outside `inPhaseManifold`.

All results are proved under standard Lean axioms.

## Source correspondence

- `GoingStrong_FINAL.tex:271-280`: `isPhaseOscillatorSol_of_phaseDiffField_eq_zero`,
  `pitchfork_outOfPhase_solutions_zero`.
- `GoingStrong_FINAL.tex:329-341`: `HasSupercriticalInPhase`, `HasSubcriticalInPhase`,
  `HasSupercriticalAntiPhase`, `HasSubcriticalAntiPhase`, and pitchfork bridge theorems.
- `GoingStrong_FINAL.tex:394-403`: `exists_distinct_criticality_r_zero`,
  `exists_open_ball_criticality_persistence`, `fig1d_open_distinct_criticality`,
  `exists_open_distinct_criticality_three`, `exists_open_distinct_criticality`.

## Formalization Notes

None beyond those documented in `Papers/arxiv_2402_16471/PhaseModel.lean` and
`Papers/arxiv_2402_16471/PerturbationAndErrata.lean`; the distinct-criticality existence claims
of Section 2 (`GoingStrong_FINAL.tex:361, 394-403`) hold rigorously using the exact
coefficients `critD1Zero`, `critD3Zero`, `critD1Pi`, and `critD3Pi`.
-/

public section

namespace Papers.arxiv_2402_16471

/-! ### Supercritical/subcritical bifurcation predicates and pitchfork bridges -/

section CriticalityPredicates

/-- Transverse supercritical (continuous, stable emerging branch) bifurcation condition at the
in-phase equilibrium $\psi = 0$ for parameter $\alpha_0 \in (0, \pi)$. -/
def HasSupercriticalInPhase (n : ℕ) (a γ : ℕ → ℝ) (α₀ : ℝ) : Prop :=
  α₀ ∈ Set.Ioo 0 Real.pi ∧
    critD1Zero n a γ α₀ = 0 ∧
    deriv (critD1Zero n a γ) α₀ ≠ 0 ∧
    critD3Zero n a γ α₀ < 0

/-- Definitional unfolding of `HasSupercriticalInPhase`. -/
theorem hasSupercriticalInPhase_def (n : ℕ) (a γ : ℕ → ℝ) (α₀ : ℝ) :
    HasSupercriticalInPhase n a γ α₀ =
      (α₀ ∈ Set.Ioo 0 Real.pi ∧
        critD1Zero n a γ α₀ = 0 ∧
        deriv (critD1Zero n a γ) α₀ ≠ 0 ∧
        critD3Zero n a γ α₀ < 0) := by
  rfl

/-- Characterization of `HasSupercriticalInPhase`. -/
@[simp]
theorem hasSupercriticalInPhase_iff (n : ℕ) (a γ : ℕ → ℝ) (α₀ : ℝ) :
    HasSupercriticalInPhase n a γ α₀ ↔
      α₀ ∈ Set.Ioo 0 Real.pi ∧
        critD1Zero n a γ α₀ = 0 ∧
        deriv (critD1Zero n a γ) α₀ ≠ 0 ∧
        critD3Zero n a γ α₀ < 0 := by
  rfl

/-- Transverse subcritical (discontinuous, unstable emerging branch) bifurcation condition at the
in-phase equilibrium $\psi = 0$ for parameter $\alpha_0 \in (0, \pi)$. -/
def HasSubcriticalInPhase (n : ℕ) (a γ : ℕ → ℝ) (α₀ : ℝ) : Prop :=
  α₀ ∈ Set.Ioo 0 Real.pi ∧
    critD1Zero n a γ α₀ = 0 ∧
    deriv (critD1Zero n a γ) α₀ ≠ 0 ∧
    0 < critD3Zero n a γ α₀

/-- Definitional unfolding of `HasSubcriticalInPhase`. -/
theorem hasSubcriticalInPhase_def (n : ℕ) (a γ : ℕ → ℝ) (α₀ : ℝ) :
    HasSubcriticalInPhase n a γ α₀ =
      (α₀ ∈ Set.Ioo 0 Real.pi ∧
        critD1Zero n a γ α₀ = 0 ∧
        deriv (critD1Zero n a γ) α₀ ≠ 0 ∧
        0 < critD3Zero n a γ α₀) := by
  rfl

/-- Characterization of `HasSubcriticalInPhase`. -/
@[simp]
theorem hasSubcriticalInPhase_iff (n : ℕ) (a γ : ℕ → ℝ) (α₀ : ℝ) :
    HasSubcriticalInPhase n a γ α₀ ↔
      α₀ ∈ Set.Ioo 0 Real.pi ∧
        critD1Zero n a γ α₀ = 0 ∧
        deriv (critD1Zero n a γ) α₀ ≠ 0 ∧
        0 < critD3Zero n a γ α₀ := by
  rfl

/-- Transverse supercritical (continuous, stable emerging branch) bifurcation condition at the
anti-phase equilibrium $\psi = \pi$ for parameter $\alpha_\pi \in (0, \pi)$. -/
def HasSupercriticalAntiPhase (n : ℕ) (a γ : ℕ → ℝ) (απ : ℝ) : Prop :=
  απ ∈ Set.Ioo 0 Real.pi ∧
    critD1Pi n a γ απ = 0 ∧
    deriv (critD1Pi n a γ) απ ≠ 0 ∧
    critD3Pi n a γ απ < 0

/-- Definitional unfolding of `HasSupercriticalAntiPhase`. -/
theorem hasSupercriticalAntiPhase_def (n : ℕ) (a γ : ℕ → ℝ) (απ : ℝ) :
    HasSupercriticalAntiPhase n a γ απ =
      (απ ∈ Set.Ioo 0 Real.pi ∧
        critD1Pi n a γ απ = 0 ∧
        deriv (critD1Pi n a γ) απ ≠ 0 ∧
        critD3Pi n a γ απ < 0) := by
  rfl

/-- Characterization of `HasSupercriticalAntiPhase`. -/
@[simp]
theorem hasSupercriticalAntiPhase_iff (n : ℕ) (a γ : ℕ → ℝ) (απ : ℝ) :
    HasSupercriticalAntiPhase n a γ απ ↔
      απ ∈ Set.Ioo 0 Real.pi ∧
        critD1Pi n a γ απ = 0 ∧
        deriv (critD1Pi n a γ) απ ≠ 0 ∧
        critD3Pi n a γ απ < 0 := by
  rfl

/-- Transverse subcritical (discontinuous, unstable emerging branch) bifurcation condition at the
anti-phase equilibrium $\psi = \pi$ for parameter $\alpha_\pi \in (0, \pi)$. -/
def HasSubcriticalAntiPhase (n : ℕ) (a γ : ℕ → ℝ) (απ : ℝ) : Prop :=
  απ ∈ Set.Ioo 0 Real.pi ∧
    critD1Pi n a γ απ = 0 ∧
    deriv (critD1Pi n a γ) απ ≠ 0 ∧
    0 < critD3Pi n a γ απ

/-- Definitional unfolding of `HasSubcriticalAntiPhase`. -/
theorem hasSubcriticalAntiPhase_def (n : ℕ) (a γ : ℕ → ℝ) (απ : ℝ) :
    HasSubcriticalAntiPhase n a γ απ =
      (απ ∈ Set.Ioo 0 Real.pi ∧
        critD1Pi n a γ απ = 0 ∧
        deriv (critD1Pi n a γ) απ ≠ 0 ∧
        0 < critD3Pi n a γ απ) := by
  rfl

/-- Characterization of `HasSubcriticalAntiPhase`. -/
@[simp]
theorem hasSubcriticalAntiPhase_iff (n : ℕ) (a γ : ℕ → ℝ) (απ : ℝ) :
    HasSubcriticalAntiPhase n a γ απ ↔
      απ ∈ Set.Ioo 0 Real.pi ∧
        critD1Pi n a γ απ = 0 ∧
        deriv (critD1Pi n a γ) απ ≠ 0 ∧
        0 < critD3Pi n a γ απ := by
  rfl

/-- `HasSupercriticalInPhase` yields a pitchfork bifurcation at $\psi = 0$ with an emerging
branch of linearly stable equilibria. -/
theorem hasSupercriticalInPhase_pitchfork {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h : HasSupercriticalInPhase n a γ α₀) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) α₀ ∧
      Bifurcation.IsBifurcationPointAlong
        (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) (fun _ ↦ 0) α₀ ∧
      let d₁ := deriv (critD1Zero n a γ) α₀
      let c₃ := critD3Zero n a γ α₀
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧
        deriv αCurve 0 = 0 ∧ deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧
        deriv (deriv αCurve) 0 ≠ 0 ∧
        (∀ ψ ∈ Set.Ioo (-ε) ε, phaseDiffField n a γ (αCurve ψ) ψ = 0) ∧
        (∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ ψ ∈ Set.Ioo (-ε) ε,
          phaseDiffField n a γ α ψ = 0 ↔ ψ = 0 ∨ α = αCurve ψ) ∧
        (0 < -(2 * c₃) / d₁ →
          (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → α₀ < αCurve ψ) ∧
          (∀ α ∈ Set.Ioc (α₀ - η) α₀,
            {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
            ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
              {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂})) ∧
        (-(2 * c₃) / d₁ < 0 →
          (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → αCurve ψ < α₀) ∧
          (∀ α ∈ Set.Ico α₀ (α₀ + η),
            {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
            ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
              {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂})) ∧
        (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → deriv (phaseDiffField n a γ (αCurve ψ)) ψ < 0) := by
  rcases h with ⟨-, h0, hd, hc⟩
  have hbif := isBifurcationPoint_zero_of_transverse h0 hd
  obtain ⟨ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, hstab, -⟩ :=
    pitchfork_at_zero_of_transverse h0 hd hc.ne
  exact ⟨hbif, Bifurcation.isBifurcationPointAlong_zero_iff.mpr hbif,
    ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, hstab hc⟩

/-- `HasSubcriticalInPhase` yields a pitchfork bifurcation at $\psi = 0$ with an emerging
branch of linearly unstable equilibria. -/
theorem hasSubcriticalInPhase_pitchfork {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h : HasSubcriticalInPhase n a γ α₀) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) α₀ ∧
      Bifurcation.IsBifurcationPointAlong
        (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) (fun _ ↦ 0) α₀ ∧
      let d₁ := deriv (critD1Zero n a γ) α₀
      let c₃ := critD3Zero n a γ α₀
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧
        deriv αCurve 0 = 0 ∧ deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧
        deriv (deriv αCurve) 0 ≠ 0 ∧
        (∀ ψ ∈ Set.Ioo (-ε) ε, phaseDiffField n a γ (αCurve ψ) ψ = 0) ∧
        (∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ ψ ∈ Set.Ioo (-ε) ε,
          phaseDiffField n a γ α ψ = 0 ↔ ψ = 0 ∨ α = αCurve ψ) ∧
        (0 < -(2 * c₃) / d₁ →
          (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → α₀ < αCurve ψ) ∧
          (∀ α ∈ Set.Ioc (α₀ - η) α₀,
            {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
            ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
              {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂})) ∧
        (-(2 * c₃) / d₁ < 0 →
          (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → αCurve ψ < α₀) ∧
          (∀ α ∈ Set.Ico α₀ (α₀ + η),
            {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
            ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
              {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂})) ∧
        (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → 0 < deriv (phaseDiffField n a γ (αCurve ψ)) ψ) := by
  rcases h with ⟨-, h0, hd, hc⟩
  have hbif := isBifurcationPoint_zero_of_transverse h0 hd
  obtain ⟨ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, -, hinstab⟩ :=
    pitchfork_at_zero_of_transverse h0 hd hc.ne'
  exact ⟨hbif, Bifurcation.isBifurcationPointAlong_zero_iff.mpr hbif,
    ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, hinstab hc⟩

/-- `HasSupercriticalAntiPhase` yields a pitchfork bifurcation along $\psi = \pi$ with an
emerging branch of linearly stable equilibria. -/
theorem hasSupercriticalAntiPhase_pitchfork {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h : HasSupercriticalAntiPhase n a γ απ) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ phaseDiffFieldPi n a γ p.1 p.2) απ ∧
      Bifurcation.IsBifurcationPointAlong
        (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) (fun _ ↦ Real.pi) απ ∧
      let d₁ := deriv (critD1Pi n a γ) απ
      let c₃ := critD3Pi n a γ απ
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = απ ∧
        deriv αCurve 0 = 0 ∧ deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧
        deriv (deriv αCurve) 0 ≠ 0 ∧
        (∀ u ∈ Set.Ioo (-ε) ε, phaseDiffFieldPi n a γ (αCurve u) u = 0) ∧
        (∀ α ∈ Set.Ioo (απ - η) (απ + η), ∀ u ∈ Set.Ioo (-ε) ε,
          phaseDiffFieldPi n a γ α u = 0 ↔ u = 0 ∨ α = αCurve u) ∧
        (0 < -(2 * c₃) / d₁ →
          (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → απ < αCurve u) ∧
          (∀ α ∈ Set.Ioc (απ - η) απ,
            {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo απ (απ + η₀),
            ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
              {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂})) ∧
        (-(2 * c₃) / d₁ < 0 →
          (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < απ) ∧
          (∀ α ∈ Set.Ico απ (απ + η),
            {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (απ - η₀) απ,
            ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
              {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂})) ∧
        (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → deriv (phaseDiffFieldPi n a γ (αCurve u)) u < 0) := by
  rcases h with ⟨-, hπ, hd, hc⟩
  obtain ⟨ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, hstab, -⟩ :=
    pitchfork_at_pi_of_transverse hπ hd hc.ne
  exact ⟨isBifurcationPoint_pi_of_transverse hπ hd,
    isBifurcationPointAlong_pi_of_transverse hπ hd,
    ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, hstab hc⟩

/-- `HasSubcriticalAntiPhase` yields a pitchfork bifurcation along $\psi = \pi$ with an emerging
branch of linearly unstable equilibria. -/
theorem hasSubcriticalAntiPhase_pitchfork {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h : HasSubcriticalAntiPhase n a γ απ) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ phaseDiffFieldPi n a γ p.1 p.2) απ ∧
      Bifurcation.IsBifurcationPointAlong
        (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) (fun _ ↦ Real.pi) απ ∧
      let d₁ := deriv (critD1Pi n a γ) απ
      let c₃ := critD3Pi n a γ απ
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = απ ∧
        deriv αCurve 0 = 0 ∧ deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧
        deriv (deriv αCurve) 0 ≠ 0 ∧
        (∀ u ∈ Set.Ioo (-ε) ε, phaseDiffFieldPi n a γ (αCurve u) u = 0) ∧
        (∀ α ∈ Set.Ioo (απ - η) (απ + η), ∀ u ∈ Set.Ioo (-ε) ε,
          phaseDiffFieldPi n a γ α u = 0 ↔ u = 0 ∨ α = αCurve u) ∧
        (0 < -(2 * c₃) / d₁ →
          (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → απ < αCurve u) ∧
          (∀ α ∈ Set.Ioc (απ - η) απ,
            {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo απ (απ + η₀),
            ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
              {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂})) ∧
        (-(2 * c₃) / d₁ < 0 →
          (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < απ) ∧
          (∀ α ∈ Set.Ico απ (απ + η),
            {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (απ - η₀) απ,
            ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
              {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂})) ∧
        (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → 0 < deriv (phaseDiffFieldPi n a γ (αCurve u)) u) := by
  rcases h with ⟨-, hπ, hd, hc⟩
  obtain ⟨ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, -, hinstab⟩ :=
    pitchfork_at_pi_of_transverse hπ hd hc.ne'
  exact ⟨isBifurcationPoint_pi_of_transverse hπ hd,
    isBifurcationPointAlong_pi_of_transverse hπ hd,
    ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, hiff, hpos, hneg, hinstab hc⟩

end CriticalityPredicates

/-! ### Exact $r = 0$ sign-exchange theorem (`GoingStrong_FINAL.tex:394-403`) -/

section RZeroSignExchange

private lemma mem_Ioo_zero_pi_of_quarter {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 2 - 1 / 4) (Real.pi / 2 + 1 / 4)) :
    α ∈ Set.Ioo 0 Real.pi := by
  have hpi := Real.pi_gt_three
  exact ⟨by linarith [hα.1], by linarith [hα.2]⟩

private lemma abs_div_two_le_abs_sin {β : ℝ} (hβ : |β| ≤ 1) :
    |β| / 2 ≤ |Real.sin β| := by
  have hge := Real.sin_ge_sub_cube (abs_nonneg β)
  have hcube : |β| ^ 3 ≤ 3 * |β| := by nlinarith [abs_nonneg β, sq_nonneg |β|]
  have hsin : |Real.sin β| = Real.sin |β| := by
    rcases le_or_gt 0 β with h | h
    · have hle : β ≤ Real.pi := by linarith [abs_of_nonneg h, Real.pi_gt_three]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle)]
    · have hneg : 0 ≤ -β := by linarith
      have hle : -β ≤ Real.pi := by linarith [abs_of_neg h, Real.pi_gt_three]
      have hsin_neg : |Real.sin β| = Real.sin (-β) := by
        rw [← abs_neg, ← Real.sin_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg hle)]
      rw [hsin_neg, abs_of_neg h]
  rw [hsin]
  linarith

private lemma sum_Icc_three_eval (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 3, f m = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Exact $r = 0$ sign-exchange theorem (`GoingStrong_FINAL.tex:394-403`): for $g_3 \in (1/4, 1)$
and nonzero $s$ with $|s| \le 1/96$, the in-phase and anti-phase configurations share a common
transverse bifurcation point $\alpha \in (\pi/2 - 1/4, \pi/2 + 1/4) \subseteq (0, \pi)$ whose
cubic criticalities have opposite signs and exchange stability as $s$ crosses zero. -/
theorem exists_distinct_criticality_r_zero {g2 g3 s : ℝ}
    (hg3 : g3 ∈ Set.Ioo (1 / 4 : ℝ) 1) (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 96) :
    let a := threeHarmonicAmps 0 s
    let γ := threeHarmonicShifts g2 g3
    ∃ α ∈ Set.Ioo (Real.pi / 2 - 1 / 4) (Real.pi / 2 + 1 / 4),
      α ∈ Set.Ioo 0 Real.pi ∧
      critD1Zero 3 a γ α = 0 ∧
      critD1Pi 3 a γ α = 0 ∧
      0 < deriv (critD1Zero 3 a γ) α ∧
      deriv (critD1Pi 3 a γ) α < 0 ∧
      critD3Zero 3 a γ α * critD3Pi 3 a γ α < 0 ∧
      (0 < s → 0 < critD3Zero 3 a γ α ∧ critD3Pi 3 a γ α < 0) ∧
      (s < 0 → critD3Zero 3 a γ α < 0 ∧ 0 < critD3Pi 3 a γ α) := by
  intro a γ
  have hpi := Real.pi_gt_three
  have hleft : critD1Zero 3 a γ (Real.pi / 2 - 1 / 4) < 0 := by
    rw [critD1Zero_threeHarmonic_sub]
    have hsin1 : (1 / 4 : ℝ) - (1 / 4) ^ 3 / 6 ≤ Real.sin (1 / 4) :=
      Real.sin_ge_sub_cube (by norm_num)
    have hbd3 : |3 * s * Real.sin (g3 - 3 * (1 / 4))| ≤ 1 / 32 := by
      rw [abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      nlinarith [Real.abs_sin_le_one (g3 - 3 * (1 / 4)), abs_nonneg s]
    linarith [(abs_le.mp hbd3).1]
  have hright : 0 < critD1Zero 3 a γ (Real.pi / 2 + 1 / 4) := by
    rw [show Real.pi / 2 + (1 / 4 : ℝ) = Real.pi / 2 - (-(1 / 4)) by ring,
      critD1Zero_threeHarmonic_sub]
    have hsin1 : (1 / 4 : ℝ) - (1 / 4) ^ 3 / 6 ≤ -Real.sin (-(1 / 4)) := by
      rw [Real.sin_neg, neg_neg]
      exact Real.sin_ge_sub_cube (by norm_num)
    have hbd3 : |3 * s * Real.sin (g3 - 3 * (-(1 / 4)))| ≤ 1 / 32 := by
      rw [abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      nlinarith [Real.abs_sin_le_one (g3 - 3 * (-(1 / 4))), abs_nonneg s]
    linarith [(abs_le.mp hbd3).2]
  have hcont : ContinuousOn (critD1Zero 3 a γ)
      (Set.Icc (Real.pi / 2 - 1 / 4) (Real.pi / 2 + 1 / 4)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_critD1Zero 3 a γ x).continuousAt).continuousOn
  obtain ⟨α, hα, hzero⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hleft, hright⟩
  have hderiv_pos : 0 < deriv (critD1Zero 3 a γ) α := by
    rw [deriv_critD1Zero_eq, sum_Icc_three_eval]
    simp only [a, γ, threeHarmonicAmps_apply, threeHarmonicShifts_apply]
    norm_num
    have hβ : |Real.pi / 2 - α| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hcos : 1 - (1 / 4 : ℝ) ^ 2 / 2 ≤ Real.sin α := by
      have hsq : (Real.pi / 2 - α) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi / 2 - α)]
      rw [show α = Real.pi / 2 - (Real.pi / 2 - α) by ring, Real.sin_pi_div_two_sub]
      linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - α)]
    have hbd9 : |9 * s * Real.sin (3 * α + g3)| ≤ 3 / 32 := by
      rw [abs_mul, abs_mul, show |(9 : ℝ)| = 9 by norm_num]
      nlinarith [Real.abs_sin_le_one (3 * α + g3), abs_nonneg s]
    linarith [(abs_le.mp hbd9).1]
  have hpi_zero : critD1Pi 3 a γ α = 0 := by
    rw [critD1Pi_three_r_zero, hzero, neg_zero]
  have hpi_deriv : deriv (critD1Pi 3 a γ) α < 0 := by
    have hfun : critD1Pi 3 a γ = fun x ↦ -critD1Zero 3 a γ x :=
      funext (critD1Pi_three_r_zero s γ)
    rw [hfun, deriv.fun_neg]
    linarith
  set β : ℝ := Real.pi / 2 - α
  have hβ_quarter : |β| ≤ 1 / 4 := by
    dsimp only [β]
    exact abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hβ_eq : critD1Zero 3 a γ (Real.pi / 2 - β) = 0 := by
    simpa [β] using hzero
  rw [critD1Zero_threeHarmonic_sub] at hβ_eq
  have hsin_β : Real.sin β = -3 * s * Real.sin (g3 - 3 * β) := by linarith
  have hsin_bd : |Real.sin β| ≤ 1 / 32 := by
    rw [hsin_β, abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
    nlinarith [Real.abs_sin_le_one (g3 - 3 * β), abs_nonneg s]
  have hβ_small : |β| ≤ 1 / 16 := by
    linarith [abs_div_two_le_abs_sin (by linarith : |β| ≤ 1)]
  have hβ_bounds := abs_le.mp hβ_small
  have harg_pos : 0 < g3 - 3 * β := by linarith [hg3.1, hβ_bounds.2]
  have harg_lt : g3 - 3 * β < Real.pi := by linarith [hg3.2, hβ_bounds.1]
  have hcos3_pos : 0 < Real.cos (3 * α + γ 3) := by
    have hγ3 : γ 3 = g3 := by simp [γ, threeHarmonicShifts_apply]
    have harg : 3 * α + γ 3 = ((g3 - 3 * β) + Real.pi / 2) + Real.pi := by
      rw [hγ3]; dsimp only [β]; ring
    rw [harg, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hdistinct : critD3Zero 3 a γ α * critD3Pi 3 a γ α < 0 :=
    distinct_criticality_of_r_zero_root hzero (mul_ne_zero hs0 hcos3_pos.ne')
  obtain ⟨hc0, hcπ⟩ := critD3Zero_eq_of_r_zero_root hzero
  refine ⟨α, hα, mem_Ioo_zero_pi_of_quarter hα, hzero, hpi_zero, hderiv_pos, hpi_deriv,
    hdistinct, fun hs_pos ↦ ?_, fun hs_neg ↦ ?_⟩
  · dsimp only [a]
    rw [hc0, hcπ]
    exact ⟨mul_pos (mul_pos (by norm_num) hs_pos) hcos3_pos,
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hs_pos) hcos3_pos⟩
  · dsimp only [a]
    rw [hc0, hcπ]
    exact ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hs_neg) hcos3_pos,
      mul_pos (mul_pos_of_neg_of_neg (by norm_num) hs_neg) hcos3_pos⟩

end RZeroSignExchange

/-! ### Uniform persistence on open parameter sets -/

section UniformPersistence

private noncomputable def weightedD1 (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  -∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * α + γ m)

private noncomputable def weightedD1Deriv (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m)

private noncomputable def weightedD3 (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)

private lemma weightedD1_one (n : ℕ) (a γ : ℕ → ℝ) :
    weightedD1 n (fun _ ↦ 1) a γ = critD1Zero n a γ := by
  ext α; rw [weightedD1, critD1Zero_apply]; simp only [one_mul]

private lemma weightedD3_one (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    weightedD3 n (fun _ ↦ 1) a γ α = critD3Zero n a γ α := by
  rw [weightedD3, critD3Zero_apply]; simp only [one_mul]

private lemma weightedD1_alt (n : ℕ) (a γ : ℕ → ℝ) :
    weightedD1 n (fun m ↦ (-1 : ℝ) ^ m) a γ = critD1Pi n a γ := by
  ext α; rw [weightedD1, critD1Pi_apply]

private lemma weightedD3_alt (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    weightedD3 n (fun m ↦ (-1 : ℝ) ^ m) a γ α = critD3Pi n a γ α := by
  rw [weightedD3, critD3Pi_apply]

private lemma hasDerivAt_weightedD1 (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) :
    HasDerivAt (weightedD1 n s a γ) (weightedD1Deriv n s a γ α) α := by
  have hsum : HasDerivAt
      (fun x ↦ ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * x + γ m))
      (-weightedD1Deriv n s a γ α) α := by
    rw [weightedD1Deriv, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have harg : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x + γ m) (m : ℝ) α := by
      simpa using ((hasDerivAt_id α).const_mul (m : ℝ)).add_const (γ m)
    exact (harg.cos.const_mul (s m * (m : ℝ) * a m)).congr_deriv (by ring)
  exact hsum.fun_neg.congr_deriv (neg_neg _)

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y

private lemma abs_sum_weighted_sub_le (n : ℕ) (w a₀ γ₀ a γ : ℕ → ℝ) (f : ℝ → ℝ)
    (hf_bd : ∀ x, |f x| ≤ 1) (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|)
    (α₀ α δ : ℝ) (hδ : 0 ≤ δ)
    (hball : ∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| ≤ δ ∧ |γ m - γ₀ m| ≤ δ) :
    |∑ m ∈ Finset.Icc 1 n, w m * a m * f (m * α + γ m) -
        ∑ m ∈ Finset.Icc 1 n, w m * a₀ m * f (m * α₀ + γ₀ m)| ≤
      (∑ m ∈ Finset.Icc 1 n, |w m| * (1 + |a₀ m|)) * δ +
        (∑ m ∈ Finset.Icc 1 n, |w m| * |a₀ m| * (m : ℝ)) * |α - α₀| := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  obtain ⟨ha, hγ⟩ := hball m hm
  have hrew :
      w m * a m * f (m * α + γ m) - w m * a₀ m * f (m * α₀ + γ₀ m) =
        w m * ((a m - a₀ m) * f (m * α + γ m) +
          a₀ m * (f (m * α + γ m) - f (m * α₀ + γ₀ m))) := by
    ring
  have harg : |(m : ℝ) * α + γ m - ((m : ℝ) * α₀ + γ₀ m)| ≤ (m : ℝ) * |α - α₀| + δ := by
    calc
      |(m : ℝ) * α + γ m - ((m : ℝ) * α₀ + γ₀ m)|
          = |(m : ℝ) * (α - α₀) + (γ m - γ₀ m)| := by ring_nf
      _ ≤ |(m : ℝ) * (α - α₀)| + |γ m - γ₀ m| := abs_add_le _ _
      _ = (m : ℝ) * |α - α₀| + |γ m - γ₀ m| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      _ ≤ (m : ℝ) * |α - α₀| + δ := by linarith
  have hf1 : |(a m - a₀ m) * f (m * α + γ m)| ≤ δ := by
    rw [abs_mul]
    simpa using mul_le_mul ha (hf_bd _) (abs_nonneg _) hδ
  have hf2 : |a₀ m * (f (m * α + γ m) - f (m * α₀ + γ₀ m))| ≤
      |a₀ m| * ((m : ℝ) * |α - α₀| + δ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hf_lip _ _).trans harg) (abs_nonneg _)
  rw [hrew, abs_mul]
  calc
    |w m| * |(a m - a₀ m) * f (m * α + γ m) +
        a₀ m * (f (m * α + γ m) - f (m * α₀ + γ₀ m))|
        ≤ |w m| * (|(a m - a₀ m) * f (m * α + γ m)| +
            |a₀ m * (f (m * α + γ m) - f (m * α₀ + γ₀ m))|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |w m| * (δ + |a₀ m| * ((m : ℝ) * |α - α₀| + δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hf1 hf2) (abs_nonneg _)
    _ = |w m| * (1 + |a₀ m|) * δ + |w m| * |a₀ m| * (m : ℝ) * |α - α₀| := by ring

private lemma weighted_branch_radii {C₁ C₂δ C₂α C₃δ C₃α d₁ c₃ α₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂δ : 0 ≤ C₂δ) (hC₂α : 0 ≤ C₂α) (hC₃δ : 0 ≤ C₃δ) (hC₃α : 0 ≤ C₃α)
    (hd : 0 < |d₁|) (hc : 0 < |c₃|) (hα₀ : α₀ ∈ Set.Ioo 0 Real.pi) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ 0 < α₀ - η ∧ α₀ + η < Real.pi ∧
      C₂α * η ≤ |d₁| / 4 ∧ C₃α * η ≤ |c₃| / 4 ∧
      C₁ * δ ≤ |d₁| * η / 4 ∧ C₂δ * δ ≤ |d₁| / 4 ∧ C₃δ * δ ≤ |c₃| / 4 := by
  let K : ℝ := 1 + C₁ + C₂δ + C₂α + C₃δ + C₃α
  have hK : 0 < K := by dsimp only [K]; linarith
  let η : ℝ := min (min α₀ (Real.pi - α₀) / 2) (min (|d₁| / (4 * K)) (|c₃| / (4 * K)))
  have hη_pos : 0 < η := lt_min (half_pos (lt_min hα₀.1 (sub_pos.mpr hα₀.2)))
    (lt_min (div_pos hd (by linarith)) (div_pos hc (by linarith)))
  have hη_left : 0 < α₀ - η := by
    have h1' : η ≤ min α₀ (Real.pi - α₀) / 2 := min_le_left _ _
    have h2' : min α₀ (Real.pi - α₀) ≤ α₀ := min_le_left _ _
    linarith [hα₀.1]
  have hη_right : α₀ + η < Real.pi := by
    have h1' : η ≤ min α₀ (Real.pi - α₀) / 2 := min_le_left _ _
    have h2' : min α₀ (Real.pi - α₀) ≤ Real.pi - α₀ := min_le_right _ _
    linarith [hα₀.2]
  have hC₂α_η : C₂α * η ≤ |d₁| / 4 := by
    have hη_le : η ≤ |d₁| / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      C₂α * η ≤ K * (|d₁| / (4 * K)) := mul_le_mul (by linarith) hη_le hη_pos.le hK.le
      _ = |d₁| / 4 := by field_simp
  have hC₃α_η : C₃α * η ≤ |c₃| / 4 := by
    have hη_le : η ≤ |c₃| / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      C₃α * η ≤ K * (|c₃| / (4 * K)) := mul_le_mul (by linarith) hη_le hη_pos.le hK.le
      _ = |c₃| / 4 := by field_simp
  let δ : ℝ := min (|d₁| / (4 * K)) (min (|c₃| / (4 * K)) ((|d₁| * η) / (4 * K)))
  have hδ_pos : 0 < δ := lt_min (div_pos hd (by linarith))
    (lt_min (div_pos hc (by linarith)) (div_pos (mul_pos hd hη_pos) (by linarith)))
  have hC₁_δ : C₁ * δ ≤ |d₁| * η / 4 := by
    have hδ_le : δ ≤ (|d₁| * η) / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      C₁ * δ ≤ K * ((|d₁| * η) / (4 * K)) := mul_le_mul (by linarith) hδ_le hδ_pos.le hK.le
      _ = |d₁| * η / 4 := by field_simp
  have hC₂δ_δ : C₂δ * δ ≤ |d₁| / 4 := by
    have hδ_le : δ ≤ |d₁| / (4 * K) := min_le_left _ _
    calc
      C₂δ * δ ≤ K * (|d₁| / (4 * K)) := mul_le_mul (by linarith) hδ_le hδ_pos.le hK.le
      _ = |d₁| / 4 := by field_simp
  have hC₃δ_δ : C₃δ * δ ≤ |c₃| / 4 := by
    have hδ_le : δ ≤ |c₃| / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      C₃δ * δ ≤ K * (|c₃| / (4 * K)) := mul_le_mul (by linarith) hδ_le hδ_pos.le hK.le
      _ = |c₃| / 4 := by field_simp
  exact ⟨η, δ, hη_pos, hδ_pos, hη_left, hη_right, hC₂α_η, hC₃α_η, hC₁_δ, hC₂δ_δ, hC₃δ_δ⟩

private lemma weightedD1_iv_root {f₀ f₀' f : ℝ → ℝ} {α₀ η d₁ C₂α M : ℝ}
    (hη_pos : 0 < η) (hd : d₁ ≠ 0) (hC₂α : 0 ≤ C₂α)
    (hC₂α_η : C₂α * η ≤ |d₁| / 4) (hM : M ≤ |d₁| * η / 4)
    (hf0_0 : f₀ α₀ = 0) (hf0'_0 : f₀' α₀ = d₁)
    (hderiv : ∀ x, HasDerivAt f₀ (f₀' x) x)
    (hcont : ContinuousOn f (Set.Icc (α₀ - η) (α₀ + η)))
    (hf0'_lip : ∀ α ∈ Set.Icc (α₀ - η) (α₀ + η), |f₀' α - f₀' α₀| ≤ C₂α * |α - α₀|)
    (hf_close : ∀ α, |f α - f₀ α| ≤ M) :
    ∃ α' ∈ Set.Ioo (α₀ - η) (α₀ + η), f α' = 0 := by
  have hd_diff0 : ∀ α ∈ Set.Icc (α₀ - η) (α₀ + η), |f₀' α - d₁| ≤ |d₁| / 4 := by
    intro α hα
    have hα_abs : |α - α₀| ≤ η := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    calc
      |f₀' α - d₁| = |f₀' α - f₀' α₀| := by rw [hf0'_0]
      _ ≤ C₂α * |α - α₀| := hf0'_lip α hα
      _ ≤ C₂α * η := mul_le_mul_of_nonneg_left hα_abs hC₂α
      _ ≤ |d₁| / 4 := hC₂α_η
  have hcont0 : Continuous f₀ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  obtain ⟨ξL, hξL_Ioo, hξL_eq⟩ := exists_hasDerivAt_eq_slope f₀ f₀'
    (by linarith : α₀ - η < α₀) hcont0.continuousOn (fun x _ ↦ hderiv x)
  obtain ⟨ξR, hξR_Ioo, hξR_eq⟩ := exists_hasDerivAt_eq_slope f₀ f₀'
    (by linarith : α₀ < α₀ + η) hcont0.continuousOn (fun x _ ↦ hderiv x)
  have hξL_bd := hd_diff0 ξL ⟨hξL_Ioo.1.le, hξL_Ioo.2.le.trans (by linarith)⟩
  have hξR_bd := hd_diff0 ξR ⟨(by linarith : α₀ - η ≤ α₀).trans hξR_Ioo.1.le, hξR_Ioo.2.le⟩
  have hvalL : f₀ (α₀ - η) = -η * f₀' ξL := by
    have h1' := (eq_div_iff (by linarith : α₀ - (α₀ - η) ≠ 0)).mp hξL_eq
    rw [hf0_0] at h1'
    linarith
  have hvalR : f₀ (α₀ + η) = η * f₀' ξR := by
    have h1' := (eq_div_iff (by linarith : (α₀ + η) - α₀ ≠ 0)).mp hξR_eq
    rw [hf0_0] at h1'
    linarith
  have hL_bd := abs_le.mp ((hf_close (α₀ - η)).trans hM)
  have hR_bd := abs_le.mp ((hf_close (α₀ + η)).trans hM)
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hd_abs_eq : |d₁| = -d₁ := abs_of_neg hd_neg
    have hξL_le : f₀' ξL ≤ 3 * d₁ / 4 := by linarith [(abs_le.mp hξL_bd).2]
    have hξR_le : f₀' ξR ≤ 3 * d₁ / 4 := by linarith [(abs_le.mp hξR_bd).2]
    have h0L : |d₁| * η / 2 < f₀ (α₀ - η) := by rw [hvalL, hd_abs_eq]; nlinarith
    have h0R : f₀ (α₀ + η) < -(|d₁| * η / 2) := by rw [hvalR, hd_abs_eq]; nlinarith
    exact intermediate_value_Ioo' (by linarith) hcont ⟨by linarith, by linarith⟩
  · have hd_abs_eq : |d₁| = d₁ := abs_of_pos hd_pos
    have hξL_ge : 3 * d₁ / 4 ≤ f₀' ξL := by linarith [(abs_le.mp hξL_bd).1]
    have hξR_ge : 3 * d₁ / 4 ≤ f₀' ξR := by linarith [(abs_le.mp hξR_bd).1]
    have h0L : f₀ (α₀ - η) < -(|d₁| * η / 2) := by rw [hvalL, hd_abs_eq]; nlinarith
    have h0R : |d₁| * η / 2 < f₀ (α₀ + η) := by rw [hvalR, hd_abs_eq]; nlinarith
    exact intermediate_value_Ioo (by linarith) hcont ⟨by linarith, by linarith⟩

private lemma weighted_branch_persistence {n : ℕ} {s a₀ γ₀ : ℕ → ℝ} {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 Real.pi)
    (h1 : weightedD1 n s a₀ γ₀ α₀ = 0)
    (hd : deriv (weightedD1 n s a₀ γ₀) α₀ ≠ 0)
    (hc : weightedD3 n s a₀ γ₀ α₀ ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ a γ : ℕ → ℝ,
      (∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δ ∧ |γ m - γ₀ m| < δ) →
      ∃ α' ∈ Set.Ioo 0 Real.pi,
        weightedD1 n s a γ α' = 0 ∧
        deriv (weightedD1 n s a γ) α' ≠ 0 ∧
        (weightedD3 n s a₀ γ₀ α₀ < 0 → weightedD3 n s a γ α' < 0) ∧
        (0 < weightedD3 n s a₀ γ₀ α₀ → 0 < weightedD3 n s a γ α') := by
  let C₁ : ℝ := ∑ m ∈ Finset.Icc 1 n, |s m * (m : ℝ)| * (1 + |a₀ m|)
  let C₂δ : ℝ := ∑ m ∈ Finset.Icc 1 n, |s m * (m : ℝ) ^ 2| * (1 + |a₀ m|)
  let C₂α : ℝ := ∑ m ∈ Finset.Icc 1 n, |s m * (m : ℝ) ^ 2| * |a₀ m| * (m : ℝ)
  let C₃δ : ℝ := ∑ m ∈ Finset.Icc 1 n, |s m * (m : ℝ) ^ 3| * (1 + |a₀ m|)
  let C₃α : ℝ := ∑ m ∈ Finset.Icc 1 n, |s m * (m : ℝ) ^ 3| * |a₀ m| * (m : ℝ)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₂δ : 0 ≤ C₂δ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₂α : 0 ≤ C₂α := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₃δ : 0 ≤ C₃δ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₃α : 0 ≤ C₃α := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hd_eq : deriv (weightedD1 n s a₀ γ₀) α₀ = weightedD1Deriv n s a₀ γ₀ α₀ :=
    (hasDerivAt_weightedD1 n s a₀ γ₀ α₀).deriv
  have hd' : weightedD1Deriv n s a₀ γ₀ α₀ ≠ 0 := by rwa [← hd_eq]
  have hd_abs : 0 < |weightedD1Deriv n s a₀ γ₀ α₀| := abs_pos.mpr hd'
  have hc_abs : 0 < |weightedD3 n s a₀ γ₀ α₀| := abs_pos.mpr hc
  obtain ⟨η, δ, hη_pos, hδ_pos, hη_left, hη_right, hC₂α_η, hC₃α_η, hC₁_δ, hC₂δ_δ, hC₃δ_δ⟩ :=
    weighted_branch_radii hC₁ hC₂δ hC₂α hC₃δ hC₃α hd_abs hc_abs hα₀
  refine ⟨δ, hδ_pos, fun a γ hball ↦ ?_⟩
  have hball_le : ∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| ≤ δ ∧ |γ m - γ₀ m| ≤ δ := fun m hm ↦
    ⟨(hball m hm).1.le, (hball m hm).2.le⟩
  have hD1_close : ∀ α : ℝ, |weightedD1 n s a γ α - weightedD1 n s a₀ γ₀ α| ≤ C₁ * δ := by
    intro α
    have hbd := abs_sum_weighted_sub_le n (fun m ↦ s m * (m : ℝ)) a₀ γ₀ a γ
      Real.cos Real.abs_cos_le_one abs_cos_sub_cos_le α α δ hδ_pos.le hball_le
    rw [sub_self, abs_zero, mul_zero, add_zero] at hbd
    rw [weightedD1, weightedD1, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
    exact hbd
  have hderiv_lip : ∀ α ∈ Set.Icc (α₀ - η) (α₀ + η),
      |weightedD1Deriv n s a₀ γ₀ α - weightedD1Deriv n s a₀ γ₀ α₀| ≤ C₂α * |α - α₀| := by
    intro α _
    have hbd := abs_sum_weighted_sub_le n (fun m ↦ s m * (m : ℝ) ^ 2) a₀ γ₀ a₀ γ₀
      Real.sin Real.abs_sin_le_one abs_sin_sub_sin_le α₀ α 0 le_rfl
      (fun _ _ ↦ ⟨by simp, by simp⟩)
    rw [mul_zero, zero_add] at hbd
    exact hbd
  have hcont : ContinuousOn (weightedD1 n s a γ) (Set.Icc (α₀ - η) (α₀ + η)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_weightedD1 n s a γ x).continuousAt).continuousOn
  obtain ⟨α', hα'_Ioo, hα'_zero⟩ := weightedD1_iv_root hη_pos hd' hC₂α hC₂α_η hC₁_δ
    h1 rfl (hasDerivAt_weightedD1 n s a₀ γ₀) hcont hderiv_lip hD1_close
  have hα'_abs : |α' - α₀| ≤ η := abs_le.mpr ⟨by linarith [hα'_Ioo.1], by linarith [hα'_Ioo.2]⟩
  have hd'_close : |deriv (weightedD1 n s a γ) α' - weightedD1Deriv n s a₀ γ₀ α₀| ≤
      |weightedD1Deriv n s a₀ γ₀ α₀| / 2 := by
    rw [(hasDerivAt_weightedD1 n s a γ α').deriv]
    have hbd := abs_sum_weighted_sub_le n (fun m ↦ s m * (m : ℝ) ^ 2) a₀ γ₀ a γ
      Real.sin Real.abs_sin_le_one abs_sin_sub_sin_le α₀ α' δ hδ_pos.le hball_le
    calc
      |weightedD1Deriv n s a γ α' - weightedD1Deriv n s a₀ γ₀ α₀|
          ≤ C₂δ * δ + C₂α * |α' - α₀| := hbd
      _ ≤ C₂δ * δ + C₂α * η := add_le_add le_rfl (mul_le_mul_of_nonneg_left hα'_abs hC₂α)
      _ ≤ |weightedD1Deriv n s a₀ γ₀ α₀| / 4 + |weightedD1Deriv n s a₀ γ₀ α₀| / 4 :=
            add_le_add hC₂δ_δ hC₂α_η
      _ = |weightedD1Deriv n s a₀ γ₀ α₀| / 2 := by ring
  have hd'_ne : deriv (weightedD1 n s a γ) α' ≠ 0 := by
    intro hz
    rw [hz, zero_sub, abs_neg] at hd'_close
    linarith
  have hc'_close : |weightedD3 n s a γ α' - weightedD3 n s a₀ γ₀ α₀| ≤
      |weightedD3 n s a₀ γ₀ α₀| / 2 := by
    have hbd := abs_sum_weighted_sub_le n (fun m ↦ s m * (m : ℝ) ^ 3) a₀ γ₀ a γ
      Real.cos Real.abs_cos_le_one abs_cos_sub_cos_le α₀ α' δ hδ_pos.le hball_le
    have hdiff : weightedD3 n s a γ α' - weightedD3 n s a₀ γ₀ α₀ =
        (1 / 6 : ℝ) *
          (∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a m * Real.cos (m * α' + γ m) -
            ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a₀ m * Real.cos (m * α₀ + γ₀ m)) := by
      rw [weightedD3, weightedD3, ← mul_sub]
    rw [hdiff, abs_mul, show |(1 / 6 : ℝ)| = 1 / 6 by norm_num]
    calc
      (1 / 6 : ℝ) *
          |∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a m * Real.cos (m * α' + γ m) -
            ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a₀ m * Real.cos (m * α₀ + γ₀ m)|
          ≤ 1 * (C₃δ * δ + C₃α * |α' - α₀|) :=
            mul_le_mul (by norm_num) hbd (abs_nonneg _) (by norm_num)
      _ ≤ C₃δ * δ + C₃α * η := by
            rw [one_mul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hα'_abs hC₃α)
      _ ≤ |weightedD3 n s a₀ γ₀ α₀| / 4 + |weightedD3 n s a₀ γ₀ α₀| / 4 :=
            add_le_add hC₃δ_δ hC₃α_η
      _ = |weightedD3 n s a₀ γ₀ α₀| / 2 := by ring
  refine ⟨α', ⟨by linarith [hα'_Ioo.1], by linarith [hα'_Ioo.2]⟩, hα'_zero, hd'_ne,
    fun hc_neg ↦ ?_, fun hc_pos ↦ ?_⟩
  · have hle := (abs_le.mp hc'_close).2
    rw [abs_of_neg hc_neg] at hle
    linarith
  · have hge := (abs_le.mp hc'_close).1
    rw [abs_of_pos hc_pos] at hge
    linarith

/-- Uniform persistence of transverse in-phase and anti-phase bifurcations and their cubic
criticality signs on an open parameter box around `(a₀, γ₀)`. -/
theorem exists_open_ball_criticality_persistence (n : ℕ) (a₀ γ₀ : ℕ → ℝ) (α₀ απ : ℝ)
    (hα₀ : α₀ ∈ Set.Ioo 0 Real.pi)
    (h0 : critD1Zero n a₀ γ₀ α₀ = 0) (hd0 : deriv (critD1Zero n a₀ γ₀) α₀ ≠ 0)
    (hc0 : critD3Zero n a₀ γ₀ α₀ ≠ 0)
    (hαπ : απ ∈ Set.Ioo 0 Real.pi)
    (hπ : critD1Pi n a₀ γ₀ απ = 0) (hdπ : deriv (critD1Pi n a₀ γ₀) απ ≠ 0)
    (hcπ : critD3Pi n a₀ γ₀ απ ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ a γ : ℕ → ℝ,
      (∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δ ∧ |γ m - γ₀ m| < δ) →
      (∃ α₀' ∈ Set.Ioo 0 Real.pi,
        critD1Zero n a γ α₀' = 0 ∧
        deriv (critD1Zero n a γ) α₀' ≠ 0 ∧
        (critD3Zero n a₀ γ₀ α₀ < 0 → critD3Zero n a γ α₀' < 0) ∧
        (0 < critD3Zero n a₀ γ₀ α₀ → 0 < critD3Zero n a γ α₀')) ∧
      (∃ απ' ∈ Set.Ioo 0 Real.pi,
        critD1Pi n a γ απ' = 0 ∧
        deriv (critD1Pi n a γ) απ' ≠ 0 ∧
        (critD3Pi n a₀ γ₀ απ < 0 → critD3Pi n a γ απ' < 0) ∧
        (0 < critD3Pi n a₀ γ₀ απ → 0 < critD3Pi n a γ απ')) := by
  obtain ⟨δ₀, hδ₀, hpersist0⟩ := weighted_branch_persistence (s := fun _ ↦ 1) hα₀
    (by simpa [weightedD1_one] using h0) (by simpa [weightedD1_one] using hd0)
    (by simpa [weightedD3_one] using hc0)
  obtain ⟨δπ, hδπ, hpersistπ⟩ := weighted_branch_persistence (s := fun m ↦ (-1 : ℝ) ^ m) hαπ
    (by simpa [weightedD1_alt] using hπ) (by simpa [weightedD1_alt] using hdπ)
    (by simpa [weightedD3_alt] using hcπ)
  refine ⟨min δ₀ δπ, lt_min hδ₀ hδπ, fun a γ hball ↦ ?_⟩
  have hball0 : ∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δ₀ ∧ |γ m - γ₀ m| < δ₀ := fun m hm ↦
    ⟨lt_of_lt_of_le (hball m hm).1 (min_le_left _ _),
      lt_of_lt_of_le (hball m hm).2 (min_le_left _ _)⟩
  have hballπ : ∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δπ ∧ |γ m - γ₀ m| < δπ := fun m hm ↦
    ⟨lt_of_lt_of_le (hball m hm).1 (min_le_right _ _),
      lt_of_lt_of_le (hball m hm).2 (min_le_right _ _)⟩
  obtain ⟨α₀', hα₀', hz0, hdz0, hneg0, hpos0⟩ := hpersist0 a γ hball0
  obtain ⟨απ', hαπ', hzπ, hdzπ, hnegπ, hposπ⟩ := hpersistπ a γ hballπ
  simp only [weightedD1_one, weightedD3_one] at hz0 hdz0 hneg0 hpos0
  simp only [weightedD1_alt, weightedD3_alt] at hzπ hdzπ hnegπ hposπ
  exact ⟨⟨α₀', hα₀', hz0, hdz0, hneg0, hpos0⟩, ⟨απ', hαπ', hzπ, hdzπ, hnegπ, hposπ⟩⟩

/-- Finite-coordinate open box in the product sequence space $(\mathbb{N} \to \mathbb{R})^2$. -/
theorem isOpen_pi_box (n : ℕ) (a₀ γ₀ : ℕ → ℝ) (δ : ℝ) :
    IsOpen {p : (ℕ → ℝ) × (ℕ → ℝ) |
      ∀ m ∈ Finset.Icc 1 n, |p.1 m - a₀ m| < δ ∧ |p.2 m - γ₀ m| < δ} := by
  have heq :
      {p : (ℕ → ℝ) × (ℕ → ℝ) |
        ∀ m ∈ Finset.Icc 1 n, |p.1 m - a₀ m| < δ ∧ |p.2 m - γ₀ m| < δ} =
      ⋂ m ∈ Finset.Icc 1 n,
        ({p : (ℕ → ℝ) × (ℕ → ℝ) | |p.1 m - a₀ m| < δ} ∩
          {p : (ℕ → ℝ) × (ℕ → ℝ) | |p.2 m - γ₀ m| < δ}) := by
    ext p; simp
  rw [heq]
  refine Finset.finite_toSet (Finset.Icc 1 n) |>.isOpen_biInter fun m _ ↦ IsOpen.inter ?_ ?_
  · exact isOpen_lt
      ((((continuous_apply m).comp continuous_fst).sub continuous_const).abs) continuous_const
  · exact isOpen_lt
      ((((continuous_apply m).comp continuous_snd).sub continuous_const).abs) continuous_const

/-- Preimage of a finite-coordinate open box in $(\mathbb{N} \to \mathbb{R})^2$ under the
three-harmonic parameterization `(r, s, g2, g3) ↦ (threeHarmonicAmps r s, threeHarmonicShifts g2
g3)` is open in $\mathbb{R}^4$. -/
theorem isOpen_threeHarmonic_pi_box (n : ℕ) (a₀ γ₀ : ℕ → ℝ) (δ : ℝ) :
    IsOpen {q : ℝ × ℝ × ℝ × ℝ |
      ∀ m ∈ Finset.Icc 1 n,
        |threeHarmonicAmps q.1 q.2.1 m - a₀ m| < δ ∧
          |threeHarmonicShifts q.2.2.1 q.2.2.2 m - γ₀ m| < δ} := by
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦
      (threeHarmonicAmps q.1 q.2.1, threeHarmonicShifts q.2.2.1 q.2.2.2)) := by
    refine Continuous.prodMk (continuous_pi fun m ↦ ?_) (continuous_pi fun m ↦ ?_)
    · simp_rw [threeHarmonicAmps_apply]
      split_ifs <;> fun_prop
    · simp_rw [threeHarmonicShifts_apply]
      split_ifs <;> fun_prop
  exact (isOpen_pi_box n a₀ γ₀ δ).preimage hcont

end UniformPersistence

/-! ### Open-set existence theorems (`GoingStrong_FINAL.tex:361, 400-403`) -/

section OpenDistinctCriticality

/-- Open neighborhood of the Figure 1(d) parameters `(3/25, -3/25, 1/5, 1/2)` in
$\mathbb{R}^4$ on which the in-phase bifurcation is supercritical and the anti-phase bifurcation
is subcritical. -/
theorem fig1d_open_distinct_criticality :
    ∃ U : Set (ℝ × ℝ × ℝ × ℝ),
      IsOpen U ∧
      (3 / 25, -3 / 25, 1 / 5, 1 / 2) ∈ U ∧
      ∀ p ∈ U,
        ∃ α₀ ∈ Set.Ioo 0 Real.pi, ∃ απ ∈ Set.Ioo 0 Real.pi,
          HasSupercriticalInPhase 3
            (threeHarmonicAmps p.1 p.2.1) (threeHarmonicShifts p.2.2.1 p.2.2.2) α₀ ∧
          HasSubcriticalAntiPhase 3
            (threeHarmonicAmps p.1 p.2.1) (threeHarmonicShifts p.2.2.1 p.2.2.2) απ := by
  obtain ⟨α₀, hα₀, απ, hαπ, h0, hd0, hc0, hp, hdp, hcp⟩ := fig1d_distinct_criticality
  have hpi := Real.pi_gt_three
  have hα₀_pi : α₀ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hα₀.1], by linarith [hα₀.2]⟩
  have hαπ_pi : απ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hαπ.1], by linarith [hαπ.2]⟩
  obtain ⟨δ, hδ, hpersist⟩ := exists_open_ball_criticality_persistence 3 fig1dAmps fig1dShifts
    α₀ απ hα₀_pi h0 hd0.ne' hc0.ne hαπ_pi hp hdp.ne hcp.ne'
  refine ⟨{q : ℝ × ℝ × ℝ × ℝ | ∀ m ∈ Finset.Icc 1 3,
      |threeHarmonicAmps q.1 q.2.1 m - fig1dAmps m| < δ ∧
        |threeHarmonicShifts q.2.2.1 q.2.2.2 m - fig1dShifts m| < δ},
    isOpen_threeHarmonic_pi_box 3 fig1dAmps fig1dShifts δ, ?_, fun p hpU ↦ ?_⟩
  · intro m _
    simp only [fig1dAmps_def, fig1dShifts_def, sub_self, abs_zero]
    exact ⟨hδ, hδ⟩
  · obtain ⟨⟨α₀', hα₀', hz0, hdz0, hneg0, -⟩, ⟨απ', hαπ', hzπ, hdzπ, -, hposπ⟩⟩ :=
      hpersist _ _ hpU
    exact ⟨α₀', hα₀', απ', hαπ', ⟨hα₀', hz0, hdz0, hneg0 hc0⟩, ⟨hαπ', hzπ, hdzπ, hposπ hcp⟩⟩

private lemma open_sup_sub_of_point {n : ℕ} {a₀ γ₀ : ℕ → ℝ} {α₀ απ : ℝ}
    (hsup : HasSupercriticalInPhase n a₀ γ₀ α₀)
    (hsub : HasSubcriticalAntiPhase n a₀ γ₀ απ) :
    ∃ δ > (0 : ℝ), ∀ a γ : ℕ → ℝ,
      (∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δ ∧ |γ m - γ₀ m| < δ) →
      ∃ α₀' απ' : ℝ,
        HasSupercriticalInPhase n a γ α₀' ∧
        HasSubcriticalAntiPhase n a γ απ' ∧
        Bifurcation.IsBifurcationPoint (fun q : ℝ × ℝ ↦ phaseDiffField n a γ q.1 q.2) α₀' ∧
        Bifurcation.IsBifurcationPointAlong
          (fun q : ℝ × ℝ ↦ phaseDiffField n a γ q.1 q.2) (fun _ ↦ Real.pi) απ' ∧
        (∃ ε₀ > (0 : ℝ), ∃ αC₀ : ℝ → ℝ, αC₀ 0 = α₀' ∧
          (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, phaseDiffField n a γ (αC₀ ψ) ψ = 0) ∧
          (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, ψ ≠ 0 → deriv (phaseDiffField n a γ (αC₀ ψ)) ψ < 0)) ∧
        (∃ επ > (0 : ℝ), ∃ αCπ : ℝ → ℝ, αCπ 0 = απ' ∧
          (∀ u ∈ Set.Ioo (-επ) επ, phaseDiffFieldPi n a γ (αCπ u) u = 0) ∧
          (∀ u ∈ Set.Ioo (-επ) επ, u ≠ 0 → 0 < deriv (phaseDiffFieldPi n a γ (αCπ u)) u)) := by
  obtain ⟨δ, hδ, hpersist⟩ := exists_open_ball_criticality_persistence n a₀ γ₀ α₀ απ
    hsup.1 hsup.2.1 hsup.2.2.1 hsup.2.2.2.ne hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2.ne'
  refine ⟨δ, hδ, fun a γ hball ↦ ?_⟩
  obtain ⟨⟨α₀', hα₀', hz0, hdz0, hneg0, -⟩, ⟨απ', hαπ', hzπ, hdzπ, -, hposπ⟩⟩ :=
    hpersist a γ hball
  have hsup' : HasSupercriticalInPhase n a γ α₀' := ⟨hα₀', hz0, hdz0, hneg0 hsup.2.2.2⟩
  have hsub' : HasSubcriticalAntiPhase n a γ απ' := ⟨hαπ', hzπ, hdzπ, hposπ hsub.2.2.2⟩
  obtain ⟨hbif0, -, ε₀, hε₀, -, -, αC₀, -, hαC₀0, -, -, -, hsol0, -, -, -, hstab0⟩ :=
    hasSupercriticalInPhase_pitchfork hsup'
  obtain ⟨-, hbifπ, επ, hεπ, -, -, αCπ, -, hαCπ0, -, -, -, hsolπ, -, -, -, hinstabπ⟩ :=
    hasSubcriticalAntiPhase_pitchfork hsub'
  exact ⟨α₀', απ', hsup', hsub', hbif0, hbifπ, ⟨ε₀, hε₀, αC₀, hαC₀0, hsol0, hstab0⟩,
    ⟨επ, hεπ, αCπ, hαCπ0, hsolπ, hinstabπ⟩⟩

private lemma open_sub_sup_of_point {n : ℕ} {a₀ γ₀ : ℕ → ℝ} {α₀ απ : ℝ}
    (hsub : HasSubcriticalInPhase n a₀ γ₀ α₀)
    (hsup : HasSupercriticalAntiPhase n a₀ γ₀ απ) :
    ∃ δ > (0 : ℝ), ∀ a γ : ℕ → ℝ,
      (∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δ ∧ |γ m - γ₀ m| < δ) →
      ∃ α₀' απ' : ℝ,
        HasSubcriticalInPhase n a γ α₀' ∧
        HasSupercriticalAntiPhase n a γ απ' ∧
        Bifurcation.IsBifurcationPoint (fun q : ℝ × ℝ ↦ phaseDiffField n a γ q.1 q.2) α₀' ∧
        Bifurcation.IsBifurcationPointAlong
          (fun q : ℝ × ℝ ↦ phaseDiffField n a γ q.1 q.2) (fun _ ↦ Real.pi) απ' ∧
        (∃ ε₀ > (0 : ℝ), ∃ αC₀ : ℝ → ℝ, αC₀ 0 = α₀' ∧
          (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, phaseDiffField n a γ (αC₀ ψ) ψ = 0) ∧
          (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, ψ ≠ 0 → 0 < deriv (phaseDiffField n a γ (αC₀ ψ)) ψ)) ∧
        (∃ επ > (0 : ℝ), ∃ αCπ : ℝ → ℝ, αCπ 0 = απ' ∧
          (∀ u ∈ Set.Ioo (-επ) επ, phaseDiffFieldPi n a γ (αCπ u) u = 0) ∧
          (∀ u ∈ Set.Ioo (-επ) επ, u ≠ 0 → deriv (phaseDiffFieldPi n a γ (αCπ u)) u < 0)) := by
  obtain ⟨δ, hδ, hpersist⟩ := exists_open_ball_criticality_persistence n a₀ γ₀ α₀ απ
    hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2.ne' hsup.1 hsup.2.1 hsup.2.2.1 hsup.2.2.2.ne
  refine ⟨δ, hδ, fun a γ hball ↦ ?_⟩
  obtain ⟨⟨α₀', hα₀', hz0, hdz0, -, hpos0⟩, ⟨απ', hαπ', hzπ, hdzπ, hnegπ, -⟩⟩ :=
    hpersist a γ hball
  have hsub' : HasSubcriticalInPhase n a γ α₀' := ⟨hα₀', hz0, hdz0, hpos0 hsub.2.2.2⟩
  have hsup' : HasSupercriticalAntiPhase n a γ απ' := ⟨hαπ', hzπ, hdzπ, hnegπ hsup.2.2.2⟩
  obtain ⟨hbif0, -, ε₀, hε₀, -, -, αC₀, -, hαC₀0, -, -, -, hsol0, -, -, -, hinstab0⟩ :=
    hasSubcriticalInPhase_pitchfork hsub'
  obtain ⟨-, hbifπ, επ, hεπ, -, -, αCπ, -, hαCπ0, -, -, -, hsolπ, -, -, -, hstabπ⟩ :=
    hasSupercriticalAntiPhase_pitchfork hsup'
  exact ⟨α₀', απ', hsub', hsup', hbif0, hbifπ, ⟨ε₀, hε₀, αC₀, hαC₀0, hsol0, hinstab0⟩,
    ⟨επ, hεπ, αCπ, hαCπ0, hsolπ, hstabπ⟩⟩

/-- Existence of nonempty open parameter regions in $\mathbb{R}^4$ for both distinct-criticality
regimes in the three-harmonic model (`GoingStrong_FINAL.tex:400-402`): `U_sup_sub` (containing
both `(0, -1/100, 0, 1/2)` and the Figure 1(d) parameters `(3/25, -3/25, 1/5, 1/2)`) yields
supercritical $\psi = 0$ and subcritical $\psi = \pi$ transitions, while `U_sub_sup` (containing
`(0, 1/100, 0, 1/2)`) yields subcritical $\psi = 0$ and supercritical $\psi = \pi$ transitions. -/
theorem exists_open_distinct_criticality_three :
    ∃ U_sup_sub U_sub_sup : Set (ℝ × ℝ × ℝ × ℝ),
      IsOpen U_sup_sub ∧ IsOpen U_sub_sup ∧
      (0, -1 / 100, 0, 1 / 2) ∈ U_sup_sub ∧
      (3 / 25, -3 / 25, 1 / 5, 1 / 2) ∈ U_sup_sub ∧
      (0, 1 / 100, 0, 1 / 2) ∈ U_sub_sup ∧
      (∀ p ∈ U_sup_sub,
        let a := threeHarmonicAmps p.1 p.2.1
        let γ := threeHarmonicShifts p.2.2.1 p.2.2.2
        ∃ α₀ απ : ℝ,
          HasSupercriticalInPhase 3 a γ α₀ ∧
          HasSubcriticalAntiPhase 3 a γ απ ∧
          Bifurcation.IsBifurcationPoint (fun q : ℝ × ℝ ↦ phaseDiffField 3 a γ q.1 q.2) α₀ ∧
          Bifurcation.IsBifurcationPointAlong
            (fun q : ℝ × ℝ ↦ phaseDiffField 3 a γ q.1 q.2) (fun _ ↦ Real.pi) απ ∧
          (∃ ε₀ > (0 : ℝ), ∃ αC₀ : ℝ → ℝ, αC₀ 0 = α₀ ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, phaseDiffField 3 a γ (αC₀ ψ) ψ = 0) ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, ψ ≠ 0 → deriv (phaseDiffField 3 a γ (αC₀ ψ)) ψ < 0)) ∧
          (∃ επ > (0 : ℝ), ∃ αCπ : ℝ → ℝ, αCπ 0 = απ ∧
            (∀ u ∈ Set.Ioo (-επ) επ, phaseDiffFieldPi 3 a γ (αCπ u) u = 0) ∧
            (∀ u ∈ Set.Ioo (-επ) επ, u ≠ 0 →
              0 < deriv (phaseDiffFieldPi 3 a γ (αCπ u)) u))) ∧
      (∀ p ∈ U_sub_sup,
        let a := threeHarmonicAmps p.1 p.2.1
        let γ := threeHarmonicShifts p.2.2.1 p.2.2.2
        ∃ α₀ απ : ℝ,
          HasSubcriticalInPhase 3 a γ α₀ ∧
          HasSupercriticalAntiPhase 3 a γ απ ∧
          Bifurcation.IsBifurcationPoint (fun q : ℝ × ℝ ↦ phaseDiffField 3 a γ q.1 q.2) α₀ ∧
          Bifurcation.IsBifurcationPointAlong
            (fun q : ℝ × ℝ ↦ phaseDiffField 3 a γ q.1 q.2) (fun _ ↦ Real.pi) απ ∧
          (∃ ε₀ > (0 : ℝ), ∃ αC₀ : ℝ → ℝ, αC₀ 0 = α₀ ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, phaseDiffField 3 a γ (αC₀ ψ) ψ = 0) ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, ψ ≠ 0 → 0 < deriv (phaseDiffField 3 a γ (αC₀ ψ)) ψ)) ∧
          (∃ επ > (0 : ℝ), ∃ αCπ : ℝ → ℝ, αCπ 0 = απ ∧
            (∀ u ∈ Set.Ioo (-επ) επ, phaseDiffFieldPi 3 a γ (αCπ u) u = 0) ∧
            (∀ u ∈ Set.Ioo (-επ) επ, u ≠ 0 →
              deriv (phaseDiffFieldPi 3 a γ (αCπ u)) u < 0))) := by
  obtain ⟨αₙ, -, hαₙ_pi, hz0_n, hzp_n, hd0_n, hdp_n, -, -, hsn⟩ :=
    exists_distinct_criticality_r_zero (g2 := 0) (g3 := 1 / 2) (s := -1 / 100)
      (⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  obtain ⟨hc0_n, hcp_n⟩ := hsn (by norm_num)
  obtain ⟨δₙ, hδₙ, hpersₙ⟩ := open_sup_sub_of_point
    (a₀ := threeHarmonicAmps 0 (-1 / 100)) (γ₀ := threeHarmonicShifts 0 (1 / 2))
    ⟨hαₙ_pi, hz0_n, hd0_n.ne', hc0_n⟩ ⟨hαₙ_pi, hzp_n, hdp_n.ne, hcp_n⟩
  obtain ⟨αf0, hαf0, αfp, hαfp, hzf0, hdf0, hcf0, hzfp, hdfp, hcfp⟩ := fig1d_distinct_criticality
  have hpi := Real.pi_gt_three
  have hαf0_pi : αf0 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hαf0.1], by linarith [hαf0.2]⟩
  have hαfp_pi : αfp ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hαfp.1], by linarith [hαfp.2]⟩
  obtain ⟨δf, hδf, hpersf⟩ := open_sup_sub_of_point (a₀ := fig1dAmps) (γ₀ := fig1dShifts)
    ⟨hαf0_pi, hzf0, hdf0.ne', hcf0⟩ ⟨hαfp_pi, hzfp, hdfp.ne, hcfp⟩
  obtain ⟨αₚ, -, hαₚ_pi, hz0_p, hzp_p, hd0_p, hdp_p, -, hsp, -⟩ :=
    exists_distinct_criticality_r_zero (g2 := 0) (g3 := 1 / 2) (s := 1 / 100)
      (⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  obtain ⟨hc0_p, hcp_p⟩ := hsp (by norm_num)
  obtain ⟨δₚ, hδₚ, hpersₚ⟩ := open_sub_sup_of_point
    (a₀ := threeHarmonicAmps 0 (1 / 100)) (γ₀ := threeHarmonicShifts 0 (1 / 2))
    ⟨hαₚ_pi, hz0_p, hd0_p.ne', hc0_p⟩ ⟨hαₚ_pi, hzp_p, hdp_p.ne, hcp_p⟩
  let Bₙ : Set (ℝ × ℝ × ℝ × ℝ) := {q | ∀ m ∈ Finset.Icc 1 3,
    |threeHarmonicAmps q.1 q.2.1 m - threeHarmonicAmps 0 (-1 / 100) m| < δₙ ∧
      |threeHarmonicShifts q.2.2.1 q.2.2.2 m - threeHarmonicShifts 0 (1 / 2) m| < δₙ}
  let Bf : Set (ℝ × ℝ × ℝ × ℝ) := {q | ∀ m ∈ Finset.Icc 1 3,
    |threeHarmonicAmps q.1 q.2.1 m - fig1dAmps m| < δf ∧
      |threeHarmonicShifts q.2.2.1 q.2.2.2 m - fig1dShifts m| < δf}
  let Bₚ : Set (ℝ × ℝ × ℝ × ℝ) := {q | ∀ m ∈ Finset.Icc 1 3,
    |threeHarmonicAmps q.1 q.2.1 m - threeHarmonicAmps 0 (1 / 100) m| < δₚ ∧
      |threeHarmonicShifts q.2.2.1 q.2.2.2 m - threeHarmonicShifts 0 (1 / 2) m| < δₚ}
  refine ⟨Bₙ ∪ Bf, Bₚ,
    (isOpen_threeHarmonic_pi_box 3 _ _ _).union (isOpen_threeHarmonic_pi_box 3 _ _ _),
    isOpen_threeHarmonic_pi_box 3 _ _ _,
    Or.inl (fun _ _ ↦ by simp only [sub_self, abs_zero]; exact ⟨hδₙ, hδₙ⟩),
    Or.inr (fun _ _ ↦ by
      simp only [fig1dAmps_def, fig1dShifts_def, sub_self, abs_zero]; exact ⟨hδf, hδf⟩),
    fun _ _ ↦ by simp only [sub_self, abs_zero]; exact ⟨hδₚ, hδₚ⟩,
    fun p hp ↦ ?_, fun p hp ↦ hpersₚ _ _ hp⟩
  rcases hp with h | h
  · exact hpersₙ _ _ h
  · exact hpersf _ _ h

private lemma sum_Icc_eq_three {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℝ)
    (hf : ∀ m, 3 < m → f m = 0) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ m ∈ Finset.Icc 1 3, f m := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun m hm hn3 ↦ ?_).symm
  rw [Finset.mem_Icc] at hm hn3
  exact hf m (by omega)

private lemma crit_threeHarmonic_of_three_le {n : ℕ} (hn : 3 ≤ n) (r s : ℝ) (γ : ℕ → ℝ) :
    critD1Zero n (threeHarmonicAmps r s) γ = critD1Zero 3 (threeHarmonicAmps r s) γ ∧
    critD3Zero n (threeHarmonicAmps r s) γ = critD3Zero 3 (threeHarmonicAmps r s) γ ∧
    critD1Pi n (threeHarmonicAmps r s) γ = critD1Pi 3 (threeHarmonicAmps r s) γ ∧
    critD3Pi n (threeHarmonicAmps r s) γ = critD3Pi 3 (threeHarmonicAmps r s) γ := by
  have hzero : ∀ m, 3 < m → threeHarmonicAmps r s m = 0 := fun m hm ↦ by
    rw [threeHarmonicAmps_apply]
    split_ifs <;> first | rfl | omega
  refine ⟨funext fun α ↦ ?_, funext fun α ↦ ?_, funext fun α ↦ ?_, funext fun α ↦ ?_⟩
  · simp only [critD1Zero_apply]
    congr 1; exact sum_Icc_eq_three hn _ fun m hm ↦ by simp only [hzero m hm, mul_zero, zero_mul]
  · simp only [critD3Zero_apply]
    congr 1; exact sum_Icc_eq_three hn _ fun m hm ↦ by simp only [hzero m hm, mul_zero, zero_mul]
  · simp only [critD1Pi_apply]
    congr 1; exact sum_Icc_eq_three hn _ fun m hm ↦ by simp only [hzero m hm, mul_zero, zero_mul]
  · simp only [critD3Pi_apply]
    congr 1; exact sum_Icc_eq_three hn _ fun m hm ↦ by simp only [hzero m hm, mul_zero, zero_mul]

private lemma exists_nonzero_harmonics_in_box {n : ℕ} {a₀ γ₀ : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha1 : a₀ 1 = 1) (hγ1 : γ₀ 1 = 0) :
    ∃ a γ : ℕ → ℝ,
      (∀ m ∈ Finset.Icc 1 n, |a m - a₀ m| < δ ∧ |γ m - γ₀ m| < δ) ∧
      a 1 = 1 ∧ γ 1 = 0 ∧ ∀ m ∈ Finset.Icc 2 n, a m ≠ 0 := by
  let a : ℕ → ℝ := fun m ↦ if m = 1 then 1 else if a₀ m = 0 then δ / 2 else a₀ m
  refine ⟨a, γ₀, fun m _ ↦ ⟨?_, by simpa using hδ⟩, by simp [a], hγ1, fun m hm ↦ ?_⟩
  · dsimp only [a]
    split_ifs with h1 h0
    · simp [h1, ha1, hδ]
    · simp [h0, abs_of_pos (half_pos hδ), half_lt_self hδ]
    · simpa using hδ
  · have hm1 : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
    dsimp only [a]
    split_ifs with h1 h0
    · exact (hm1 h1).elim
    · exact (half_pos hδ).ne'
    · exact h0

/-- Existence of nonempty open parameter sets in $(\mathbb{N} \to \mathbb{R})^2$ for all
harmonic truncation orders $n \ge 3$ (`GoingStrong_FINAL.tex:402-403`): both `U_sup_sub` and
`U_sub_sup` contain normalized coupling profiles ($a_1 = 1$, $\gamma_1 = 0$) with **all** higher
harmonics $a_m$ ($2 \le m \le n$) strictly nonzero, and every profile in each open set
undergoes pitchfork bifurcations of opposite criticality and opposite emerging-branch stability
at $\psi = 0$ and $\psi = \pi$. -/
theorem exists_open_distinct_criticality {n : ℕ} (hn : 3 ≤ n) :
    ∃ U_sup_sub U_sub_sup : Set ((ℕ → ℝ) × (ℕ → ℝ)),
      IsOpen U_sup_sub ∧ IsOpen U_sub_sup ∧
      (∃ a γ : ℕ → ℝ, (a, γ) ∈ U_sup_sub ∧
        a 1 = 1 ∧ γ 1 = 0 ∧ ∀ m ∈ Finset.Icc 2 n, a m ≠ 0) ∧
      (∃ a γ : ℕ → ℝ, (a, γ) ∈ U_sub_sup ∧
        a 1 = 1 ∧ γ 1 = 0 ∧ ∀ m ∈ Finset.Icc 2 n, a m ≠ 0) ∧
      (∀ p ∈ U_sup_sub,
        ∃ α₀ απ : ℝ,
          HasSupercriticalInPhase n p.1 p.2 α₀ ∧
          HasSubcriticalAntiPhase n p.1 p.2 απ ∧
          Bifurcation.IsBifurcationPoint
            (fun q : ℝ × ℝ ↦ phaseDiffField n p.1 p.2 q.1 q.2) α₀ ∧
          Bifurcation.IsBifurcationPointAlong
            (fun q : ℝ × ℝ ↦ phaseDiffField n p.1 p.2 q.1 q.2) (fun _ ↦ Real.pi) απ ∧
          (∃ ε₀ > (0 : ℝ), ∃ αC₀ : ℝ → ℝ, αC₀ 0 = α₀ ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, phaseDiffField n p.1 p.2 (αC₀ ψ) ψ = 0) ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, ψ ≠ 0 →
              deriv (phaseDiffField n p.1 p.2 (αC₀ ψ)) ψ < 0)) ∧
          (∃ επ > (0 : ℝ), ∃ αCπ : ℝ → ℝ, αCπ 0 = απ ∧
            (∀ u ∈ Set.Ioo (-επ) επ, phaseDiffFieldPi n p.1 p.2 (αCπ u) u = 0) ∧
            (∀ u ∈ Set.Ioo (-επ) επ, u ≠ 0 →
              0 < deriv (phaseDiffFieldPi n p.1 p.2 (αCπ u)) u))) ∧
      (∀ p ∈ U_sub_sup,
        ∃ α₀ απ : ℝ,
          HasSubcriticalInPhase n p.1 p.2 α₀ ∧
          HasSupercriticalAntiPhase n p.1 p.2 απ ∧
          Bifurcation.IsBifurcationPoint
            (fun q : ℝ × ℝ ↦ phaseDiffField n p.1 p.2 q.1 q.2) α₀ ∧
          Bifurcation.IsBifurcationPointAlong
            (fun q : ℝ × ℝ ↦ phaseDiffField n p.1 p.2 q.1 q.2) (fun _ ↦ Real.pi) απ ∧
          (∃ ε₀ > (0 : ℝ), ∃ αC₀ : ℝ → ℝ, αC₀ 0 = α₀ ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, phaseDiffField n p.1 p.2 (αC₀ ψ) ψ = 0) ∧
            (∀ ψ ∈ Set.Ioo (-ε₀) ε₀, ψ ≠ 0 →
              0 < deriv (phaseDiffField n p.1 p.2 (αC₀ ψ)) ψ)) ∧
          (∃ επ > (0 : ℝ), ∃ αCπ : ℝ → ℝ, αCπ 0 = απ ∧
            (∀ u ∈ Set.Ioo (-επ) επ, phaseDiffFieldPi n p.1 p.2 (αCπ u) u = 0) ∧
            (∀ u ∈ Set.Ioo (-επ) επ, u ≠ 0 →
              deriv (phaseDiffFieldPi n p.1 p.2 (αCπ u)) u < 0))) := by
  let aₙ := threeHarmonicAmps 0 (-1 / 100)
  let aₚ := threeHarmonicAmps 0 (1 / 100)
  let γ₀ := threeHarmonicShifts 0 (1 / 2)
  obtain ⟨e1n, e3n, ep1n, ep3n⟩ := crit_threeHarmonic_of_three_le hn 0 (-1 / 100) γ₀
  obtain ⟨e1p, e3p, ep1p, ep3p⟩ := crit_threeHarmonic_of_three_le hn 0 (1 / 100) γ₀
  obtain ⟨αₙ, -, hαₙ_pi, hz0_n, hzp_n, hd0_n, hdp_n, -, -, hsn⟩ :=
    exists_distinct_criticality_r_zero (g2 := 0) (g3 := 1 / 2) (s := -1 / 100)
      (⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  obtain ⟨hc0_n, hcp_n⟩ := hsn (by norm_num)
  obtain ⟨δₙ, hδₙ, hpersₙ⟩ := open_sup_sub_of_point (n := n) (a₀ := aₙ) (γ₀ := γ₀)
    ⟨hαₙ_pi, by rw [e1n]; exact hz0_n, by rw [e1n]; exact hd0_n.ne', by rw [e3n]; exact hc0_n⟩
    ⟨hαₙ_pi, by rw [ep1n]; exact hzp_n, by rw [ep1n]; exact hdp_n.ne, by rw [ep3n]; exact hcp_n⟩
  obtain ⟨αₚ, -, hαₚ_pi, hz0_p, hzp_p, hd0_p, hdp_p, -, hsp, -⟩ :=
    exists_distinct_criticality_r_zero (g2 := 0) (g3 := 1 / 2) (s := 1 / 100)
      (⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  obtain ⟨hc0_p, hcp_p⟩ := hsp (by norm_num)
  obtain ⟨δₚ, hδₚ, hpersₚ⟩ := open_sub_sup_of_point (n := n) (a₀ := aₚ) (γ₀ := γ₀)
    ⟨hαₚ_pi, by rw [e1p]; exact hz0_p, by rw [e1p]; exact hd0_p.ne', by rw [e3p]; exact hc0_p⟩
    ⟨hαₚ_pi, by rw [ep1p]; exact hzp_p, by rw [ep1p]; exact hdp_p.ne, by rw [ep3p]; exact hcp_p⟩
  obtain ⟨an, γn, hmem_n, han1, hγn1, hanz⟩ :=
    exists_nonzero_harmonics_in_box (n := n) (a₀ := aₙ) (γ₀ := γ₀) hδₙ
      (by change threeHarmonicAmps 0 (-1 / 100) 1 = 1; simp)
      (by change threeHarmonicShifts 0 (1 / 2) 1 = 0; simp)
  obtain ⟨ap, γp, hmem_p, hap1, hγp1, hapz⟩ :=
    exists_nonzero_harmonics_in_box (n := n) (a₀ := aₚ) (γ₀ := γ₀) hδₚ
      (by change threeHarmonicAmps 0 (1 / 100) 1 = 1; simp)
      (by change threeHarmonicShifts 0 (1 / 2) 1 = 0; simp)
  refine ⟨{p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ m ∈ Finset.Icc 1 n, |p.1 m - aₙ m| < δₙ ∧ |p.2 m - γ₀ m| < δₙ},
    {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ m ∈ Finset.Icc 1 n, |p.1 m - aₚ m| < δₚ ∧ |p.2 m - γ₀ m| < δₚ},
    isOpen_pi_box n aₙ γ₀ δₙ, isOpen_pi_box n aₚ γ₀ δₚ,
    ⟨an, γn, hmem_n, han1, hγn1, hanz⟩, ⟨ap, γp, hmem_p, hap1, hγp1, hapz⟩,
    fun p hp ↦ hpersₙ p.1 p.2 hp, fun p hp ↦ hpersₚ p.1 p.2 hp⟩

end OpenDistinctCriticality

/-! ### Phase-oscillator (Eq. (2)) phase-locked trajectories (`GoingStrong_FINAL.tex:271-280`) -/

section PhaseOscillatorBridge

private lemma hasDerivAt_const_add_mul (θ₀ Ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ θ₀ + Ω * s) Ω t := by
  simpa using ((hasDerivAt_id t).const_mul Ω).const_add θ₀

private lemma notMem_inPhaseManifold_of_abs_pos_lt {ψstar θ₀ Ω : ℝ}
    (hpos : 0 < |ψstar|) (hlt : |ψstar| < 2 * Real.pi) (t : ℝ) :
    (((θ₀ + Ω * t : ℝ) : AddCircle (2 * Real.pi)),
      (((θ₀ + ψstar) + Ω * t : ℝ) : AddCircle (2 * Real.pi))) ∉ inPhaseManifold := by
  rw [mem_inPhaseManifold_iff]
  intro heq
  dsimp only at heq
  have hsub : ((ψstar : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    have h0 : (((θ₀ + ψstar) + Ω * t - (θ₀ + Ω * t) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, ← heq, sub_self]
    simpa [show (θ₀ + ψstar) + Ω * t - (θ₀ + Ω * t) = ψstar by ring] using h0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hsub
  have hk_eq : (k : ℝ) * (2 * Real.pi) = ψstar := by simpa [zsmul_eq_mul] using hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Int.cast_zero, zero_mul] at hk_eq
    rw [← hk_eq, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hmul : 2 * Real.pi ≤ |ψstar| := by
      rw [← hk_eq, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    linarith

/-- Lifting any root `phaseDiffField n a γ α ψstar = 0` of Eq. (4) to a phase-locked trajectory
$(\theta_1, \theta_2)$ of the coupled phase system Eq. (2) with constant phase difference
$\theta_2(t) - \theta_1(t) = \psi^*$. When $0 < |\psi^*| < 2\pi$, the trajectory lies strictly
outside `inPhaseManifold` for all time $t \in \mathbb{R}$. -/
theorem isPhaseOscillatorSol_of_phaseDiffField_eq_zero {n : ℕ} {a γ : ℕ → ℝ} {α ψstar : ℝ}
    (hψ : phaseDiffField n a γ α ψstar = 0) (ω θ₀ : ℝ) :
    ∃ θ₁ θ₂ : ℝ → ℝ,
      θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψstar ∧
      IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
      (∀ t : ℝ, θ₂ t - θ₁ t = ψstar) ∧
      (0 < |ψstar| → |ψstar| < 2 * Real.pi →
        ∀ t : ℝ,
          ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
            inPhaseManifold) := by
  have hg_eq : couplingFn n a γ (-ψstar + α) = couplingFn n a γ (ψstar + α) := by
    rw [phaseDiffField_apply] at hψ
    linarith
  let Ω : ℝ := ω + couplingFn n a γ (ψstar + α)
  refine ⟨fun t ↦ θ₀ + Ω * t, fun t ↦ (θ₀ + ψstar) + Ω * t, by ring, by ring,
    (isPhaseOscillatorSol_iff _ _ _ _ _ _ _).mpr fun t ↦ ?_,
    fun t ↦ by ring, fun hpos hlt t ↦
      notMem_inPhaseManifold_of_abs_pos_lt hpos hlt t⟩
  have hd1 := hasDerivAt_const_add_mul θ₀ Ω t
  have hd2 := hasDerivAt_const_add_mul (θ₀ + ψstar) Ω t
  have h12 : (θ₀ + ψstar) + Ω * t - (θ₀ + Ω * t) + α = ψstar + α := by ring
  have h21 : (θ₀ + Ω * t) - ((θ₀ + ψstar) + Ω * t) + α = -ψstar + α := by ring
  rw [h12, h21, hg_eq]
  exact ⟨hd1, hd2⟩

/-- Combining `HasSupercriticalInPhase` / `HasSubcriticalInPhase` with
`pitchfork_at_zero_of_transverse` and `isPhaseOscillatorSol_of_phaseDiffField_eq_zero` produces
emerging nontrivial out-of-phase phase-locked trajectories of Eq. (2) outside
`inPhaseManifold`, along both the secondary curve $\alpha(\psi)$ and the bifurcating parameter
side near $\alpha_0$. -/
theorem pitchfork_outOfPhase_solutions_zero {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h : HasSupercriticalInPhase n a γ α₀ ∨ HasSubcriticalInPhase n a γ α₀) :
    let d₁ := deriv (critD1Zero n a γ) α₀
    let c₃ := critD3Zero n a γ α₀
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧
      αCurve 0 = α₀ ∧ deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧ deriv (deriv αCurve) 0 ≠ 0 ∧
      (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → ∀ ω θ₀ : ℝ,
        ∃ θ₁ θ₂ : ℝ → ℝ,
          θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ ∧
          IsPhaseOscillatorSol n a γ ω (αCurve ψ) θ₁ θ₂ ∧
          (∀ t : ℝ, θ₂ t - θ₁ t = ψ) ∧
          ∀ t : ℝ,
            ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
              inPhaseManifold) ∧
      (HasSupercriticalInPhase n a γ α₀ →
        ∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → deriv (phaseDiffField n a γ (αCurve ψ)) ψ < 0) ∧
      (HasSubcriticalInPhase n a γ α₀ →
        ∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → 0 < deriv (phaseDiffField n a γ (αCurve ψ)) ψ) ∧
      (0 < -(2 * c₃) / d₁ →
        ∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
          ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
            ∀ ω θ₀ : ℝ,
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ₁ ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧ (∀ t : ℝ, θ₂ t - θ₁ t = ψ₁) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold) ∧
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ₂ ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧ (∀ t : ℝ, θ₂ t - θ₁ t = ψ₂) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold)) ∧
      (-(2 * c₃) / d₁ < 0 →
        ∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
          ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
            ∀ ω θ₀ : ℝ,
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ₁ ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧ (∀ t : ℝ, θ₂ t - θ₁ t = ψ₁) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold) ∧
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ₂ ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧ (∀ t : ℝ, θ₂ t - θ₁ t = ψ₂) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold)) := by
  have h1 : critD1Zero n a γ α₀ = 0 := h.elim (fun hs ↦ hs.2.1) (fun hs ↦ hs.2.1)
  have hd : deriv (critD1Zero n a γ) α₀ ≠ 0 := h.elim (fun hs ↦ hs.2.2.1) (fun hs ↦ hs.2.2.1)
  have h3 : critD3Zero n a γ α₀ ≠ 0 := h.elim (fun hs ↦ hs.2.2.2.ne) (fun hs ↦ hs.2.2.2.ne')
  obtain ⟨ε₀, hε₀, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, -, hpos, hneg, hstab,
      hinstab⟩ :=
    pitchfork_at_zero_of_transverse h1 hd h3
  let ε : ℝ := min (ε₀ / 2) Real.pi
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) Real.pi_pos
  have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_le_pi : ε ≤ Real.pi := min_le_right _ _
  have hsub_Icc : Set.Icc (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ :=
    Set.Icc_subset_Ioo (neg_lt_neg hε_lt₀) hε_lt₀
  have hsub_Ioo : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ :=
    Set.Ioo_subset_Ioo (neg_le_neg hε_lt₀.le) hε_lt₀.le
  have hcontL : ContinuousOn αCurve (Set.Icc (-ε) 0) :=
    hαC.continuousOn.mono ((Set.Icc_subset_Icc_right hε_pos.le).trans hsub_Icc)
  have hcontR : ContinuousOn αCurve (Set.Icc 0 ε) :=
    hαC.continuousOn.mono ((Set.Icc_subset_Icc_left (by linarith)).trans hsub_Icc)
  have htraj : ∀ {α ψ : ℝ}, ψ ∈ Set.Ioo (-ε) ε → ψ ≠ 0 → phaseDiffField n a γ α ψ = 0 →
      ∀ ω θ₀ : ℝ, ∃ θ₁ θ₂ : ℝ → ℝ,
        θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ ∧ IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
        (∀ t : ℝ, θ₂ t - θ₁ t = ψ) ∧
        ∀ t : ℝ,
          ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
            inPhaseManifold := by
    intro α ψ hψ hψ_ne hzero ω θ₀
    obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, hout⟩ :=
      isPhaseOscillatorSol_of_phaseDiffField_eq_zero hzero ω θ₀
    have hlt_2pi : |ψ| < 2 * Real.pi := by
      have habs : |ψ| < ε := abs_lt.mpr hψ
      linarith
    exact ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, hout (abs_pos.mpr hψ_ne) hlt_2pi⟩
  refine ⟨ε, hε_pos, η, hη, αCurve, hαC.mono hsub_Ioo, hαC0, hd1, hd2, hd2_ne,
    fun ψ hψ hψ_ne ω θ₀ ↦ htraj hψ hψ_ne (hsol ψ (hsub_Ioo hψ)) ω θ₀,
    fun hsup ψ hψ hψ_ne ↦ hstab hsup.2.2.2 ψ (hsub_Ioo hψ) hψ_ne,
    fun hsub ψ hψ hψ_ne ↦ hinstab hsub.2.2.2 ψ (hsub_Ioo hψ) hψ_ne,
    fun hpitch ↦ ?_, fun hpitch ↦ ?_⟩
  · obtain ⟨hgt, -, -⟩ := hpos hpitch
    have hL_gt : α₀ < αCurve (-ε) :=
      hgt (-ε) (hsub_Icc ⟨le_rfl, by linarith⟩) (neg_ne_zero.mpr hε_pos.ne')
    have hR_gt : α₀ < αCurve ε :=
      hgt ε (hsub_Icc ⟨by linarith, le_rfl⟩) hε_pos.ne'
    let η₀ : ℝ := min (η / 2) (min (αCurve (-ε) - α₀) (αCurve ε - α₀))
    have hη₀_pos : 0 < η₀ :=
      lt_min (half_pos hη) (lt_min (sub_pos.mpr hL_gt) (sub_pos.mpr hR_gt))
    refine ⟨η₀, ⟨hη₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)⟩, fun α hα ↦ ?_⟩
    have hη_L : η₀ ≤ αCurve (-ε) - α₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hη_R : η₀ ≤ αCurve ε - α₀ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨ψ₁, hψ₁_Icc, hψ₁_eq⟩ := intermediate_value_Icc' (by linarith : -ε ≤ 0) hcontL
      ⟨hαC0 ▸ hα.1.le, by linarith [hα.2, hη_L]⟩
    obtain ⟨ψ₂, hψ₂_Icc, hψ₂_eq⟩ := intermediate_value_Icc hε_pos.le hcontR
      ⟨hαC0 ▸ hα.1.le, by linarith [hα.2, hη_R]⟩
    have hψ₁_Ioo : ψ₁ ∈ Set.Ioo (-ε) 0 :=
      ⟨lt_of_le_of_ne hψ₁_Icc.1 fun h ↦ by linarith [h ▸ hψ₁_eq, hα.2, hη_L],
        lt_of_le_of_ne hψ₁_Icc.2 fun h ↦ by linarith [hαC0 ▸ h ▸ hψ₁_eq, hα.1]⟩
    have hψ₂_Ioo : ψ₂ ∈ Set.Ioo 0 ε :=
      ⟨lt_of_le_of_ne hψ₂_Icc.1 fun h ↦ by linarith [hαC0 ▸ h.symm ▸ hψ₂_eq, hα.1],
        lt_of_le_of_ne hψ₂_Icc.2 fun h ↦ by linarith [h ▸ hψ₂_eq, hα.2, hη_R]⟩
    have hψ₁_mem : ψ₁ ∈ Set.Ioo (-ε) ε := ⟨hψ₁_Ioo.1, hψ₁_Ioo.2.trans hε_pos⟩
    have hψ₂_mem : ψ₂ ∈ Set.Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε_pos).trans hψ₂_Ioo.1, hψ₂_Ioo.2⟩
    have hz₁ : phaseDiffField n a γ α ψ₁ = 0 := by
      rw [← hψ₁_eq]; exact hsol ψ₁ (hsub_Ioo hψ₁_mem)
    have hz₂ : phaseDiffField n a γ α ψ₂ = 0 := by
      rw [← hψ₂_eq]; exact hsol ψ₂ (hsub_Ioo hψ₂_mem)
    exact ⟨ψ₁, hψ₁_Ioo, ψ₂, hψ₂_Ioo, fun ω θ₀ ↦
      ⟨htraj hψ₁_mem hψ₁_Ioo.2.ne hz₁ ω θ₀, htraj hψ₂_mem hψ₂_Ioo.1.ne' hz₂ ω θ₀⟩⟩
  · obtain ⟨hlt, -, -⟩ := hneg hpitch
    have hL_lt : αCurve (-ε) < α₀ :=
      hlt (-ε) (hsub_Icc ⟨le_rfl, by linarith⟩) (neg_ne_zero.mpr hε_pos.ne')
    have hR_lt : αCurve ε < α₀ :=
      hlt ε (hsub_Icc ⟨by linarith, le_rfl⟩) hε_pos.ne'
    let η₀ : ℝ := min (η / 2) (min (α₀ - αCurve (-ε)) (α₀ - αCurve ε))
    have hη₀_pos : 0 < η₀ :=
      lt_min (half_pos hη) (lt_min (sub_pos.mpr hL_lt) (sub_pos.mpr hR_lt))
    refine ⟨η₀, ⟨hη₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)⟩, fun α hα ↦ ?_⟩
    have hη_L : η₀ ≤ α₀ - αCurve (-ε) := (min_le_right _ _).trans (min_le_left _ _)
    have hη_R : η₀ ≤ α₀ - αCurve ε := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨ψ₁, hψ₁_Icc, hψ₁_eq⟩ := intermediate_value_Icc (by linarith : -ε ≤ 0) hcontL
      ⟨by linarith [hα.1, hη_L], hαC0 ▸ hα.2.le⟩
    obtain ⟨ψ₂, hψ₂_Icc, hψ₂_eq⟩ := intermediate_value_Icc' hε_pos.le hcontR
      ⟨by linarith [hα.1, hη_R], hαC0 ▸ hα.2.le⟩
    have hψ₁_Ioo : ψ₁ ∈ Set.Ioo (-ε) 0 :=
      ⟨lt_of_le_of_ne hψ₁_Icc.1 fun h ↦ by linarith [h ▸ hψ₁_eq, hα.1, hη_L],
        lt_of_le_of_ne hψ₁_Icc.2 fun h ↦ by linarith [hαC0 ▸ h ▸ hψ₁_eq, hα.2]⟩
    have hψ₂_Ioo : ψ₂ ∈ Set.Ioo 0 ε :=
      ⟨lt_of_le_of_ne hψ₂_Icc.1 fun h ↦ by linarith [hαC0 ▸ h.symm ▸ hψ₂_eq, hα.2],
        lt_of_le_of_ne hψ₂_Icc.2 fun h ↦ by linarith [h ▸ hψ₂_eq, hα.1, hη_R]⟩
    have hψ₁_mem : ψ₁ ∈ Set.Ioo (-ε) ε := ⟨hψ₁_Ioo.1, hψ₁_Ioo.2.trans hε_pos⟩
    have hψ₂_mem : ψ₂ ∈ Set.Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε_pos).trans hψ₂_Ioo.1, hψ₂_Ioo.2⟩
    have hz₁ : phaseDiffField n a γ α ψ₁ = 0 := by
      rw [← hψ₁_eq]; exact hsol ψ₁ (hsub_Ioo hψ₁_mem)
    have hz₂ : phaseDiffField n a γ α ψ₂ = 0 := by
      rw [← hψ₂_eq]; exact hsol ψ₂ (hsub_Ioo hψ₂_mem)
    exact ⟨ψ₁, hψ₁_Ioo, ψ₂, hψ₂_Ioo, fun ω θ₀ ↦
      ⟨htraj hψ₁_mem hψ₁_Ioo.2.ne hz₁ ω θ₀, htraj hψ₂_mem hψ₂_Ioo.1.ne' hz₂ ω θ₀⟩⟩

end PhaseOscillatorBridge

end Papers.arxiv_2402_16471
