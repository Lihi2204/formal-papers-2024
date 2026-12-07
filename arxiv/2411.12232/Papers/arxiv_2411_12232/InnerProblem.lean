module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v2), https://arxiv.org/abs/2411.12232v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12232.Model
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Large-Death-Rate Inner Problem, Sign Discrepancy, and Canonical Far-Field Prefactor `A_I`

This module formalizes under standard Lean axioms the rescaled inner region ODE system
(`\eqref{eq:innerProblem}`), its linearization at the resident equilibrium `(0, V_∞, 0)`, the
rigorous counterexample to the sign convention in `\eqref{eq:innerProblemIC}` of
`arXiv:2411.12232v2`, and the complete unconditional construction of the repaired fast-decay inner
trajectory and its positive far-field prefactor `A_I(V_∞)` (`\eqref{eq:UIAsymptoticBehaviour}`) for
every `V_∞ ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2411_12232.innerODEField`,
  `Papers.arxiv_2411_12232.IsInnerODESolutionOn`,
  `Papers.arxiv_2411_12232.IsInnerODESolution`: rescaled inner ODE vector field, convergence of
  the rescaled full traveling-wave vector field as `γ → +∞` and `c → 2`, and local/global solution
  predicates.
* `Papers.arxiv_2411_12232.innerFastEigenvalue`,
  `Papers.arxiv_2411_12232.innerSlowEigenvalue`,
  `Papers.arxiv_2411_12232.innerFastEigenvector`,
  `Papers.arxiv_2411_12232.innerResidentJacobian`: eigenvalues and eigenvectors of the Fréchet
  derivative of `innerODEField` at `(0, V_∞, 0)` and convergence of `λ₃'` as `c → 2`.
* `Papers.arxiv_2411_12232.not_exists_global_innerSolution_positive_sign_branch`: rigorous
  impossibility theorem showing that no global inner solution with `V < 1` can follow the `+1` sign
  convention written in `\eqref{eq:innerProblemIC}` (any such branch has `U_hat < 0` at `+∞` and
  hits the singular barrier `V = 1` in finite backward `z`).
* `Papers.arxiv_2411_12232.innerFastSolutionU`,
  `Papers.arxiv_2411_12232.innerFastSolutionV`,
  `Papers.arxiv_2411_12232.innerFastSolutionW`: the canonical globally defined (`ℝ`) inner
  solution for `V_∞ ∈ (0, 1)` along the repaired `r₃ = -1` fast-decay mode, constructed via Banach
  contraction at `+∞` and exact divergence-form backward continuation to `-∞`, with uniqueness on
  `ℝ`.
* `Papers.arxiv_2411_12232.innerPrefactorAI`,
  `Papers.arxiv_2411_12232.innerShiftZI`,
  `Papers.arxiv_2411_12232.innerEll`: canonical strictly positive inner prefactor `A_I(V_∞) > 0`,
  translation invariance across all `r₃ < 0` fast-decay branches, exact `o(e^{-z})` asymptotic
  `\eqref{eq:UIAsymptoticBehaviour}`, and limit formula `lim_{z → -∞} innerEll = log A_I`.

## Source correspondence

* Section 4.2 (`article.tex`, lines 408--458):
  - `\eqref{eq:innerProblem}` (`article.tex:410--414`): `innerODEField`,
    `tendsto_rescaled_invasionODEField`, `IsInnerODESolutionOn`, `IsInnerODESolution`.
  - `\eqref{eq:innerProblemIC}` (`article.tex:416--430`): `innerFastEigenvalue`,
    `innerFastEigenvector`, `hasFDerivAt_innerODEField_residentEquilibrium`,
    `tendsto_outerC_fastEigenvalue_nhds_two`.
  - `\eqref{eq:UIAsymptoticBehaviour}` (`article.tex:432--446`): `innerFastSolutionU`,
    `innerFastSolutionV`, `innerFastSolutionW`, `innerPrefactorAI`, `innerPrefactorAI_pos`,
    `innerFastSolution_asymptotic_atBot`, `innerEll`, `tendsto_innerEll_atBot`.

## Formalization Notes

* In `arXiv:2411.12232v2` (`article.tex`, lines 416--425, `\eqref{eq:innerProblemIC}`), the
  asymptotic boundary condition is written with a `+1` sign in front of `[Λ, V_∞ / 2, Λ²]^T e^{Λ z}`
  as `z → +∞`. Because `Λ < -1 < 0` and `V_∞ / 2 > 0`, the `+1` sign forces `U_hat(z) < 0` and
  `V(z) > V_∞` for large `z`, and backward integration hits `V = 1` in finite `z`, so no global
  solution on `ℝ` with `V < 1` exists (`not_exists_global_innerSolution_positive_sign_branch`).
  With the repaired `-1` sign (`r₃ = -1`), a unique global solution exists on `ℝ` with `U_hat > 0`,
  `0 < V < V_∞`, `W_hat < -U_hat < 0`, and `U_hat(z) = -A_I (z - z_I) e^{-(z - z_I)} + o(e^{-z})`
  as `z → -∞` with `A_I > 0` (`innerPrefactorAI_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Filter Matrix MeasureTheory Set Topology
open scoped Asymptotics Matrix NNReal

/-! ### 1. Rescaled Inner ODE Vector Field and Asymptotic Reduction -/

/-- Rescaled large-`γ` inner ODE vector field `\eqref{eq:innerProblem}` on `Fin 3 → ℝ` in
coordinates `p = ![U_hat, V, W_hat]`:
`U_hat' = W_hat`, `V' = (1 / 2) * U_hat * V`,
`W_hat' = (1 / (1 - V)) * ((1 / 2) * U_hat * V * W_hat - 2 * W_hat - U_hat * (1 - V))`. -/
def innerODEField (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 2,
    (1 / 2) * p 0 * p 1,
    (1 / (1 - p 1)) * ((1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1))]

theorem innerODEField_def (p : Fin 3 → ℝ) :
    innerODEField p =
      ![p 2,
        (1 / 2) * p 0 * p 1,
        (1 / (1 - p 1)) * ((1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1))] := by rfl

@[simp, grind =]
theorem innerODEField_apply_zero (p : Fin 3 → ℝ) : innerODEField p 0 = p 2 := by rfl

@[simp, grind =]
theorem innerODEField_apply_one (p : Fin 3 → ℝ) :
    innerODEField p 1 = (1 / 2) * p 0 * p 1 := by rfl

@[simp, grind =]
theorem innerODEField_apply_two (p : Fin 3 → ℝ) :
    innerODEField p 2 =
      (1 / (1 - p 1)) * ((1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1)) := by rfl

/-- Smooth (`C^n`) regularity of `innerODEField` on `{p | p 1 ≠ 1}`. -/
theorem contDiffAt_innerODEField (n : WithTop ℕ∞) {p : Fin 3 → ℝ} (hp : p 1 ≠ 1) :
    ContDiffAt ℝ n innerODEField p := by
  rw [contDiffAt_pi]
  intro i
  have hp0 := contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) (n := n) 0 p
  have hp1 := contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) (n := n) 1 p
  have hp2 := contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) (n := n) 2 p
  fin_cases i
  · exact hp2
  · exact (contDiffAt_const.mul hp0).mul hp1
  · exact (contDiffAt_const.div (contDiffAt_const.sub hp1) (sub_ne_zero.mpr hp.symm)).mul
      (((((contDiffAt_const.mul hp0).mul hp1).mul hp2).sub (contDiffAt_const.mul hp2)).sub
        (hp0.mul (contDiffAt_const.sub hp1)))

/-- **Exact rescaling convergence (`article.tex:410--414`)**: under `U = γ⁻¹ U_hat`,
`W = γ⁻¹ W_hat`, and `c = 2 - δ`, the diagonally rescaled full traveling-wave vector field
`![γ * F₀, F₁, γ * F₂]` at `![γ⁻¹ U_hat, V, γ⁻¹ W_hat]` converges to
`innerODEField ![U_hat, V, W_hat]` as `γ → +∞` and `δ → 0` whenever `V ≠ 1`. -/
theorem tendsto_rescaled_invasionODEField {U_hat V W_hat : ℝ} (_hV : V ≠ 1) :
    Tendsto
      (fun q : ℝ × ℝ ↦
        let γ := q.1
        let δ := q.2
        let f := invasionODEField γ (2 - δ) ![γ⁻¹ * U_hat, V, γ⁻¹ * W_hat]
        ![γ * f 0, f 1, γ * f 2])
      (atTop ×ˢ 𝓝 0) (𝓝 (innerODEField ![U_hat, V, W_hat])) := by
  have hden_lim : Tendsto (fun q : ℝ × ℝ ↦ (2 - q.2)⁻¹) (atTop ×ˢ 𝓝 0) (𝓝 (2⁻¹ : ℝ)) := by
    have hsub : Tendsto (fun q : ℝ × ℝ ↦ (2 : ℝ) - q.2) (atTop ×ˢ 𝓝 0) (𝓝 (2 - 0)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_snd
    rw [sub_zero] at hsub
    exact hsub.inv₀ two_ne_zero
  have h1_lim : Tendsto (fun q : ℝ × ℝ ↦ (2 - q.2)⁻¹ * U_hat * V) (atTop ×ˢ 𝓝 0)
      (𝓝 ((1 / 2) * U_hat * V)) := by
    simpa [one_div] using (hden_lim.mul_const U_hat).mul_const V
  have hinv_lim : Tendsto (fun q : ℝ × ℝ ↦ q.1⁻¹) (atTop ×ˢ 𝓝 0) (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_fst
  have h2_lim : Tendsto
      (fun q : ℝ × ℝ ↦
        (1 / (1 - V)) *
          ((2 - q.2)⁻¹ * U_hat * V * W_hat - (2 - q.2) * W_hat -
            U_hat * (1 - q.1⁻¹ * U_hat - V)))
      (atTop ×ˢ 𝓝 0)
      (𝓝 ((1 / (1 - V)) * ((1 / 2) * U_hat * V * W_hat - 2 * W_hat - U_hat * (1 - V)))) := by
    have hc_lim : Tendsto (fun q : ℝ × ℝ ↦ (2 : ℝ) - q.2) (atTop ×ˢ 𝓝 0) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        (tendsto_snd (f := atTop (α := ℝ)) (g := 𝓝 (0 : ℝ)))
    have hnum_lim : Tendsto
        (fun q : ℝ × ℝ ↦
          (2 - q.2)⁻¹ * U_hat * V * W_hat - (2 - q.2) * W_hat -
            U_hat * (1 - q.1⁻¹ * U_hat - V))
        (atTop ×ˢ 𝓝 0)
        (𝓝 ((1 / 2) * U_hat * V * W_hat - 2 * W_hat - U_hat * (1 - 0 * U_hat - V))) :=
      ((h1_lim.mul_const W_hat).sub (hc_lim.mul_const W_hat)).sub
        (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hinv_lim.mul_const U_hat)).sub
          tendsto_const_nhds))
    simpa [zero_mul, sub_zero] using hnum_lim.const_mul (1 / (1 - V))
  rw [tendsto_pi_nhds]
  intro i; fin_cases i
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_fst.eventually (eventually_ne_atTop 0))] with q hγ
    simp [invasionODEField_apply_zero, hγ]
  · refine h1_lim.congr' ?_
    filter_upwards [(tendsto_fst.eventually (eventually_ne_atTop 0))] with q hγ
    simp only [invasionODEField_apply_one, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      div_eq_mul_inv]
    field_simp [hγ]
  · refine h2_lim.congr' ?_
    filter_upwards [(tendsto_fst.eventually (eventually_ne_atTop 0))] with q hγ
    simp only [invasionODEField_apply_two, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hmul : q.1 * (q.1⁻¹ * U_hat) = U_hat := mul_inv_cancel_left₀ hγ U_hat
    have hmul' : q.1 * (q.1⁻¹ * W_hat) = W_hat := mul_inv_cancel_left₀ hγ W_hat
    have heq : q.1 * ((q.1 / (2 - q.2)) * (q.1⁻¹ * U_hat) * V * (q.1⁻¹ * W_hat) -
        (2 - q.2) * (q.1⁻¹ * W_hat) - q.1⁻¹ * U_hat * (1 - q.1⁻¹ * U_hat - V)) =
        (2 - q.2)⁻¹ * U_hat * V * W_hat - (2 - q.2) * W_hat -
          U_hat * (1 - q.1⁻¹ * U_hat - V) := by
      calc q.1 * ((q.1 / (2 - q.2)) * (q.1⁻¹ * U_hat) * V * (q.1⁻¹ * W_hat) -
            (2 - q.2) * (q.1⁻¹ * W_hat) - q.1⁻¹ * U_hat * (1 - q.1⁻¹ * U_hat - V))
          = ((q.1 * (q.1⁻¹ * U_hat)) / (2 - q.2)) * V * (q.1 * (q.1⁻¹ * W_hat)) -
              (2 - q.2) * (q.1 * (q.1⁻¹ * W_hat)) -
              (q.1 * (q.1⁻¹ * U_hat)) * (1 - q.1⁻¹ * U_hat - V) := by ring
        _ = (2 - q.2)⁻¹ * U_hat * V * W_hat - (2 - q.2) * W_hat -
              U_hat * (1 - q.1⁻¹ * U_hat - V) := by
            rw [hmul, hmul', div_eq_mul_inv]; ring
    rw [mul_left_comm q.1 (1 / (1 - V)), heq]

/-- Solution predicate for the inner ODE system `\eqref{eq:innerProblem}` on an interval
`I : Set ℝ`, requiring non-degeneracy `V z < 1` everywhere on `I`. -/
def IsInnerODESolutionOn (I : Set ℝ) (U_hat V W_hat : ℝ → ℝ) : Prop :=
  (∀ z ∈ I, V z < 1) ∧
    ∀ z ∈ I, HasDerivWithinAt (fun s ↦ ![U_hat s, V s, W_hat s])
      (innerODEField ![U_hat z, V z, W_hat z]) I z

theorem isInnerODESolutionOn_def (I : Set ℝ) (U_hat V W_hat : ℝ → ℝ) :
    IsInnerODESolutionOn I U_hat V W_hat =
      ((∀ z ∈ I, V z < 1) ∧
        ∀ z ∈ I, HasDerivWithinAt (fun s ↦ ![U_hat s, V s, W_hat s])
          (innerODEField ![U_hat z, V z, W_hat z]) I z) := by rfl

/-- Global solution predicate for the inner ODE system `\eqref{eq:innerProblem}` on `ℝ`, requiring
non-degenerate diffusivity `V z < 1` for all `z : ℝ`. -/
def IsInnerODESolution (U_hat V W_hat : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, V z < 1) ∧
    ∀ z : ℝ, HasDerivAt (fun s ↦ ![U_hat s, V s, W_hat s])
      (innerODEField ![U_hat z, V z, W_hat z]) z

theorem isInnerODESolution_def (U_hat V W_hat : ℝ → ℝ) :
    IsInnerODESolution U_hat V W_hat =
      ((∀ z : ℝ, V z < 1) ∧
        ∀ z : ℝ, HasDerivAt (fun s ↦ ![U_hat s, V s, W_hat s])
          (innerODEField ![U_hat z, V z, W_hat z]) z) := by rfl

theorem isInnerODESolution_iff_components (U_hat V W_hat : ℝ → ℝ) :
    IsInnerODESolution U_hat V W_hat ↔
      (∀ z : ℝ, V z < 1) ∧
        (∀ z : ℝ, HasDerivAt U_hat (W_hat z) z) ∧
        (∀ z : ℝ, HasDerivAt V ((1 / 2) * U_hat z * V z) z) ∧
        (∀ z : ℝ, HasDerivAt W_hat
          ((1 / (1 - V z)) *
            ((1 / 2) * U_hat z * V z * W_hat z - 2 * W_hat z - U_hat z * (1 - V z))) z) := by
  constructor
  · rintro ⟨hV, hvec⟩
    have hcomp : ∀ (i : Fin 3) (z : ℝ),
        HasDerivAt (fun s ↦ ![U_hat s, V s, W_hat s] i)
          (innerODEField ![U_hat z, V z, W_hat z] i) z := fun i z ↦ by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3)
          (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp z (hvec z).hasFDerivAt).hasDerivAt
    refine ⟨hV, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · simpa using hcomp 0 z
    · simpa using hcomp 1 z
    · simpa using hcomp 2 z
  · rintro ⟨hV, hdU, hdV, hdW⟩
    refine ⟨hV, fun z ↦ hasDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_pi.mpr fun i : Fin 3 ↦
      hasDerivAt_iff_hasFDerivAt.mp
        (?_ : HasDerivAt (fun s ↦ ![U_hat s, V s, W_hat s] i)
          (innerODEField ![U_hat z, V z, W_hat z] i) z)).congr_fderiv (by ext s; simp))⟩
    fin_cases i
    · simpa using hdU z
    · simpa using hdV z
    · simpa using hdW z

theorem IsInnerODESolution.to_on {U_hat V W_hat : ℝ → ℝ}
    (h : IsInnerODESolution U_hat V W_hat) (I : Set ℝ) :
    IsInnerODESolutionOn I U_hat V W_hat :=
  ⟨fun z _ ↦ h.1 z, fun z _ ↦ (h.2 z).hasDerivWithinAt⟩

theorem IsInnerODESolution.shift {U_hat V W_hat : ℝ → ℝ}
    (h : IsInnerODESolution U_hat V W_hat) (τ : ℝ) :
    IsInnerODESolution (fun z ↦ U_hat (z + τ)) (fun z ↦ V (z + τ)) (fun z ↦ W_hat (z + τ)) := by
  refine ⟨fun z ↦ h.1 (z + τ), fun z ↦ ?_⟩
  have hcomp := (h.2 (z + τ)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id' z).add_const τ)
  simpa [Function.comp_def, one_smul] using hcomp

/-- Exact divergence-form identity along any inner ODE solution:
`((1 - V) * W_hat)' = -2 * W_hat - (1 - V) * U_hat`. -/
theorem IsInnerODESolutionOn.hasDerivWithinAt_one_sub_mul_W {I : Set ℝ}
    {U_hat V W_hat : ℝ → ℝ} (h : IsInnerODESolutionOn I U_hat V W_hat) {z : ℝ} (hz : z ∈ I) :
    HasDerivWithinAt (fun s ↦ (1 - V s) * W_hat s) (-2 * W_hat z - (1 - V z) * U_hat z) I z := by
  have hdV : HasDerivWithinAt V ((1 / 2) * U_hat z * V z) I z := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3)
        (φ := fun _ ↦ ℝ) 1).hasFDerivWithinAt.comp z
        (h.2 z hz).hasFDerivWithinAt (mapsTo_univ _ _)).hasDerivWithinAt
  have hdW : HasDerivWithinAt W_hat
      ((1 / (1 - V z)) *
        ((1 / 2) * U_hat z * V z * W_hat z - 2 * W_hat z - U_hat z * (1 - V z))) I z := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3)
        (φ := fun _ ↦ ℝ) 2).hasFDerivWithinAt.comp z
        (h.2 z hz).hasFDerivWithinAt (mapsTo_univ _ _)).hasDerivWithinAt
  have h1V_ne : 1 - V z ≠ 0 := sub_ne_zero.mpr (h.1 z hz).ne'
  refine (hdV.const_sub 1 |>.mul hdW).congr_deriv ?_
  field_simp [h1V_ne]; ring

/-! ### 2. Linearization, Fast Eigenvalue `Λ`, and Eigenbasis at `(0, V_∞, 0)` -/

/-- Fast negative eigenvalue `Λ = -(1 / (1 - V_∞)) * (1 + √(1 - (1 - V_∞)²))` (`article.tex:428`).
-/
def innerFastEigenvalue (V_inf : ℝ) : ℝ :=
  -(1 / (1 - V_inf)) * (1 + Real.sqrt (1 - (1 - V_inf) ^ 2))

theorem innerFastEigenvalue_def (V_inf : ℝ) :
    innerFastEigenvalue V_inf = -(1 / (1 - V_inf)) * (1 + Real.sqrt (1 - (1 - V_inf) ^ 2)) := by
  rfl

/-- Slow negative eigenvalue `λ₂' = -(1 / (1 - V_∞)) * (1 - √(1 - (1 - V_∞)²))` at `c = 2`. -/
def innerSlowEigenvalue (V_inf : ℝ) : ℝ :=
  -(1 / (1 - V_inf)) * (1 - Real.sqrt (1 - (1 - V_inf) ^ 2))

theorem innerSlowEigenvalue_def (V_inf : ℝ) :
    innerSlowEigenvalue V_inf = -(1 / (1 - V_inf)) * (1 - Real.sqrt (1 - (1 - V_inf) ^ 2)) := by
  rfl

/-- Fast eigenvector `E₃' = [Λ, V_∞ / 2, Λ²]^T` (`article.tex:423`). -/
def innerFastEigenvector (V_inf : ℝ) : Fin 3 → ℝ :=
  ![innerFastEigenvalue V_inf, V_inf / 2, innerFastEigenvalue V_inf ^ 2]

theorem innerFastEigenvector_def (V_inf : ℝ) :
    innerFastEigenvector V_inf =
      ![innerFastEigenvalue V_inf, V_inf / 2, innerFastEigenvalue V_inf ^ 2] := by rfl

/-- Slow eigenvector `[λ₂', V_∞ / 2, (λ₂')²]^T` at `c = 2`. -/
def innerSlowEigenvector (V_inf : ℝ) : Fin 3 → ℝ :=
  ![innerSlowEigenvalue V_inf, V_inf / 2, innerSlowEigenvalue V_inf ^ 2]

/-- Center eigenvector `[0, 1, 0]^T` along the `V`-axis. -/
def innerCenterEigenvector : Fin 3 → ℝ := ![0, 1, 0]

/-- Jacobian matrix of `innerODEField` at `residentEquilibrium V_inf = ![0, V_inf, 0]`. -/
def innerResidentJacobian (V_inf : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![(1 / 2) * V_inf, 0, 0], ![-1, 0, -2 / (1 - V_inf)]]

theorem innerFastEigenvalue_add_innerSlowEigenvalue {V_inf : ℝ} :
    innerFastEigenvalue V_inf + innerSlowEigenvalue V_inf = -2 / (1 - V_inf) := by
  rw [innerFastEigenvalue_def, innerSlowEigenvalue_def]; ring

theorem innerFastEigenvalue_mul_innerSlowEigenvalue {V_inf : ℝ} (hV0 : 0 < V_inf)
    (hV1 : V_inf < 1) :
    innerFastEigenvalue V_inf * innerSlowEigenvalue V_inf = 1 := by
  have h1V : 0 < 1 - V_inf := sub_pos.mpr hV1
  have hrad : 0 ≤ 1 - (1 - V_inf) ^ 2 := by nlinarith
  rw [innerFastEigenvalue_def, innerSlowEigenvalue_def]
  have hsq : Real.sqrt (1 - (1 - V_inf) ^ 2) ^ 2 = 1 - (1 - V_inf) ^ 2 := Real.sq_sqrt hrad
  calc (-(1 / (1 - V_inf)) * (1 + Real.sqrt (1 - (1 - V_inf) ^ 2))) *
        (-(1 / (1 - V_inf)) * (1 - Real.sqrt (1 - (1 - V_inf) ^ 2)))
      = (1 / (1 - V_inf)) ^ 2 * (1 - Real.sqrt (1 - (1 - V_inf) ^ 2) ^ 2) := by ring
    _ = (1 / (1 - V_inf)) ^ 2 * (1 - V_inf) ^ 2 := by rw [hsq]; ring
    _ = 1 := by field_simp [h1V.ne']

theorem innerFastEigenvalue_sq {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    innerFastEigenvalue V_inf ^ 2 + (2 / (1 - V_inf)) * innerFastEigenvalue V_inf + 1 = 0 := by
  have h1 := congrArg (fun x ↦ innerFastEigenvalue V_inf * x)
    (innerFastEigenvalue_add_innerSlowEigenvalue (V_inf := V_inf))
  have h2 := innerFastEigenvalue_mul_innerSlowEigenvalue hV0 hV1
  linear_combination h1 - h2

theorem innerSlowEigenvalue_sq {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    innerSlowEigenvalue V_inf ^ 2 + (2 / (1 - V_inf)) * innerSlowEigenvalue V_inf + 1 = 0 := by
  have h1 := congrArg (fun x ↦ innerSlowEigenvalue V_inf * x)
    (innerFastEigenvalue_add_innerSlowEigenvalue (V_inf := V_inf))
  have h2 := innerFastEigenvalue_mul_innerSlowEigenvalue hV0 hV1
  linear_combination h1 - h2

/-- For `V_∞ ∈ (0, 1)`, `innerFastEigenvalue V_∞ < -1`. -/
theorem innerFastEigenvalue_lt_neg_one {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    innerFastEigenvalue V_inf < -1 := by
  have h1V : 0 < 1 - V_inf := sub_pos.mpr hV1
  have hrad_pos : 0 < 1 - (1 - V_inf) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (1 - V_inf) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  rw [innerFastEigenvalue_def]
  have hlt : 1 - V_inf < 1 + Real.sqrt (1 - (1 - V_inf) ^ 2) := by linarith
  have hdiv : 1 < (1 / (1 - V_inf)) * (1 + Real.sqrt (1 - (1 - V_inf) ^ 2)) := by
    rw [one_div_mul_eq_div, one_lt_div h1V]; exact hlt
  linarith

/-- For `V_∞ ∈ (0, 1)`, `-1 < innerSlowEigenvalue V_∞ < 0`. -/
theorem innerSlowEigenvalue_mem_Ioo {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    innerSlowEigenvalue V_inf ∈ Ioo (-1) 0 := by
  have hfast := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hmul := innerFastEigenvalue_mul_innerSlowEigenvalue hV0 hV1
  refine ⟨?_, ?_⟩ <;> nlinarith

theorem innerFastEigenvalue_lt_innerSlowEigenvalue {V_inf : ℝ} (hV0 : 0 < V_inf)
    (hV1 : V_inf < 1) :
    innerFastEigenvalue V_inf < innerSlowEigenvalue V_inf :=
  (innerFastEigenvalue_lt_neg_one hV0 hV1).trans (innerSlowEigenvalue_mem_Ioo hV0 hV1).1

/-- **Leading-order `c → 2` limit (`article.tex:430`)**: `λ₃'(c, V_∞) → Λ(V_∞)` as `c → 2` for
every `V_∞ ∈ (0, 1)`. -/
theorem tendsto_outerC_fastEigenvalue_nhds_two {V_inf : ℝ} (_hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    Tendsto
      (fun c : ℝ ↦ -c / (2 * (1 - V_inf)) - Real.sqrt ((c / (2 * (1 - V_inf))) ^ 2 - 1))
      (𝓝 2) (𝓝 (innerFastEigenvalue V_inf)) := by
  have h1V : 0 < 1 - V_inf := sub_pos.mpr hV1
  have hc_cont : ContinuousAt
      (fun c : ℝ ↦ -c / (2 * (1 - V_inf)) - Real.sqrt ((c / (2 * (1 - V_inf))) ^ 2 - 1)) 2 := by
    have hlin : ContinuousAt (fun c : ℝ ↦ c / (2 * (1 - V_inf))) 2 :=
      continuousAt_id.div_const _
    exact (continuousAt_id.neg.div_const _).sub
      (Real.continuous_sqrt.continuousAt.comp ((hlin.pow 2).sub continuousAt_const))
  have hval : -2 / (2 * (1 - V_inf)) - Real.sqrt ((2 / (2 * (1 - V_inf))) ^ 2 - 1) =
      innerFastEigenvalue V_inf := by
    have hsqrt : Real.sqrt ((2 / (2 * (1 - V_inf))) ^ 2 - 1) =
        (1 / (1 - V_inf)) * Real.sqrt (1 - (1 - V_inf) ^ 2) := by
      have hid : (2 / (2 * (1 - V_inf))) ^ 2 - 1 =
          (1 / (1 - V_inf)) ^ 2 * (1 - (1 - V_inf) ^ 2) := by
        field_simp [h1V.ne']
      rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsqrt, innerFastEigenvalue_def]; field_simp [h1V.ne']; ring
  simpa [hval] using hc_cont.tendsto

/-- Exact Fréchet derivative of `innerODEField` at `residentEquilibrium V_inf` (`V_∞ ≠ 1`). -/
theorem hasFDerivAt_innerODEField_residentEquilibrium {V_inf : ℝ} (hV : V_inf ≠ 1) :
    HasFDerivAt innerODEField (Matrix.toLin' (innerResidentJacobian V_inf)).toContinuousLinearMap
      (residentEquilibrium V_inf) := by
  have h1V : 1 - V_inf ≠ 0 := sub_ne_zero.mpr hV.symm
  let L₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
  let L₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
  let L₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
  have h0 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 0) L₀ (residentEquilibrium V_inf) := L₀.hasFDerivAt
  have h1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 1) L₁ (residentEquilibrium V_inf) := L₁.hasFDerivAt
  have h2 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 2) L₂ (residentEquilibrium V_inf) := L₂.hasFDerivAt
  let D₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ((1 / 2 : ℝ) * V_inf) • L₀
  have hD₁ : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (1 / 2) * p 0 * p 1) D₁
      (residentEquilibrium V_inf) := by
    refine ((h0.const_mul (1 / 2 : ℝ)).mul h1).congr_fderiv ?_
    ext v; simp [D₁, L₀, L₁, smul_eq_mul]; ring
  have hden : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (1 - p 1)⁻¹)
      (-((1 - V_inf) ^ 2)⁻¹ • (-L₁)) (residentEquilibrium V_inf) := by
    have hcomp := (hasDerivAt_inv (by simpa [residentEquilibrium_one] using h1V)).comp_hasFDerivAt
      (residentEquilibrium V_inf) (h1.const_sub (1 : ℝ))
    simpa [Function.comp_def, residentEquilibrium_one] using hcomp
  have hnum : HasFDerivAt
      (fun p : Fin 3 → ℝ ↦ (1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1))
      ((-2 : ℝ) • L₂ - (1 - V_inf) • L₀) (residentEquilibrium V_inf) := by
    refine (((((h0.const_mul (1 / 2 : ℝ)).mul h1).mul h2).sub (h2.const_mul (2 : ℝ))).sub
      (h0.mul (h1.const_sub (1 : ℝ)))).congr_fderiv ?_
    ext v; simp [L₀, L₁, L₂, smul_eq_mul]
  let D₂ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (1 - V_inf)⁻¹ • ((-2 : ℝ) • L₂ - (1 - V_inf) • L₀) +
      0 • (-((1 - V_inf) ^ 2)⁻¹ • (-L₁))
  have hD₂ : HasFDerivAt
      (fun p : Fin 3 → ℝ ↦
        (1 / (1 - p 1)) * ((1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1)))
      D₂ (residentEquilibrium V_inf) := by
    rw [show (fun p : Fin 3 → ℝ ↦
          (1 / (1 - p 1)) * ((1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1))) =
        (fun p : Fin 3 → ℝ ↦ (1 - p 1)⁻¹) *
          (fun p : Fin 3 → ℝ ↦ (1 / 2) * p 0 * p 1 * p 2 - 2 * p 2 - p 0 * (1 - p 1)) from
      funext fun p ↦ by simp [one_div]]
    refine (hden.mul hnum).congr_fderiv ?_
    ext v; simp [D₂]
  have hpi : HasFDerivAt (fun p i ↦ innerODEField p i)
      (ContinuousLinearMap.pi ![L₂, D₁, D₂]) (residentEquilibrium V_inf) := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa [innerODEField_apply_zero] using h2
    · simpa [innerODEField_apply_one] using hD₁
    · simpa [innerODEField_apply_two] using hD₂
  have hLeq : ContinuousLinearMap.pi ![L₂, D₁, D₂] =
      (Matrix.toLin' (innerResidentJacobian V_inf)).toContinuousLinearMap := by
    ext v i; fin_cases i
    · simp [L₂, innerResidentJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · simp [D₁, L₀, innerResidentJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, smul_eq_mul]
    · simp [D₂, L₀, L₁, L₂, innerResidentJacobian, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, smul_eq_mul]
      field_simp [h1V]; ring
  rwa [hLeq] at hpi

/-- `innerFastEigenvector V_∞` is an exact eigenvector of the Fréchet derivative of `innerODEField`
at `residentEquilibrium V_∞` with eigenvalue `innerFastEigenvalue V_∞`. -/
theorem innerResidentJacobian_mulVec_fast {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    innerResidentJacobian V_inf *ᵥ innerFastEigenvector V_inf =
      innerFastEigenvalue V_inf • innerFastEigenvector V_inf := by
  have hsq := innerFastEigenvalue_sq hV0 hV1
  rw [div_eq_mul_inv] at hsq
  ext i; fin_cases i
  · simp [innerResidentJacobian, innerFastEigenvector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [innerResidentJacobian, innerFastEigenvector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · suffices -innerFastEigenvalue V_inf +
        -(2 * (1 - V_inf)⁻¹ * innerFastEigenvalue V_inf ^ 2) =
        innerFastEigenvalue V_inf * innerFastEigenvalue V_inf ^ 2 by
      simpa [innerResidentJacobian, innerFastEigenvector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, div_eq_mul_inv]
    calc -innerFastEigenvalue V_inf +
          -(2 * (1 - V_inf)⁻¹ * innerFastEigenvalue V_inf ^ 2)
        = innerFastEigenvalue V_inf * innerFastEigenvalue V_inf ^ 2 -
            innerFastEigenvalue V_inf *
              (innerFastEigenvalue V_inf ^ 2 +
                2 * (1 - V_inf)⁻¹ * innerFastEigenvalue V_inf + 1) := by ring
      _ = innerFastEigenvalue V_inf * innerFastEigenvalue V_inf ^ 2 := by rw [hsq]; ring

theorem innerResidentJacobian_mulVec_slow {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    innerResidentJacobian V_inf *ᵥ innerSlowEigenvector V_inf =
      innerSlowEigenvalue V_inf • innerSlowEigenvector V_inf := by
  have hsq := innerSlowEigenvalue_sq hV0 hV1
  rw [div_eq_mul_inv] at hsq
  ext i; fin_cases i
  · simp [innerResidentJacobian, innerSlowEigenvector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [innerResidentJacobian, innerSlowEigenvector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · suffices -innerSlowEigenvalue V_inf +
        -(2 * (1 - V_inf)⁻¹ * innerSlowEigenvalue V_inf ^ 2) =
        innerSlowEigenvalue V_inf * innerSlowEigenvalue V_inf ^ 2 by
      simpa [innerResidentJacobian, innerSlowEigenvector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, div_eq_mul_inv]
    calc -innerSlowEigenvalue V_inf +
          -(2 * (1 - V_inf)⁻¹ * innerSlowEigenvalue V_inf ^ 2)
        = innerSlowEigenvalue V_inf * innerSlowEigenvalue V_inf ^ 2 -
            innerSlowEigenvalue V_inf *
              (innerSlowEigenvalue V_inf ^ 2 +
                2 * (1 - V_inf)⁻¹ * innerSlowEigenvalue V_inf + 1) := by ring
      _ = innerSlowEigenvalue V_inf * innerSlowEigenvalue V_inf ^ 2 := by rw [hsq]; ring

theorem innerResidentJacobian_mulVec_center (V_inf : ℝ) :
    innerResidentJacobian V_inf *ᵥ innerCenterEigenvector = 0 := by
  ext i; fin_cases i <;>
    simp [innerResidentJacobian, innerCenterEigenvector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-! ### 3. Impossibility of the Positive-Sign Inner Branch in `\eqref{eq:innerProblemIC}` -/

private lemma hasDerivAt_neg_sign_back {U_hat V W_hat : ℝ → ℝ}
    (hsol : IsInnerODESolution U_hat V W_hat) (z₁ t : ℝ) :
    let u := fun s ↦ -U_hat (z₁ - s)
    let v := fun s ↦ V (z₁ - s)
    let w := fun s ↦ W_hat (z₁ - s)
    HasDerivAt u (w t) t ∧
      HasDerivAt v ((1 / 2) * u t * v t) t ∧
      HasDerivAt (fun s ↦ w s - u s)
        ((1 / (1 - v t)) *
          ((1 / 2) * u t * v t * w t + (1 + v t) * (w t - u t) + 2 * v t * u t)) t := by
  obtain ⟨hV, hdU, hdV, hdW⟩ := (isInnerODESolution_iff_components U_hat V W_hat).mp hsol
  have hz_sub : HasDerivAt (fun s : ℝ ↦ z₁ - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub z₁
  have hu : HasDerivAt (fun s ↦ -U_hat (z₁ - s)) (W_hat (z₁ - t)) t := by
    change HasDerivAt (-fun s ↦ U_hat (z₁ - s)) (W_hat (z₁ - t)) t
    simpa [Function.comp_def] using ((hdU (z₁ - t)).comp t hz_sub).neg
  have hv : HasDerivAt (fun s ↦ V (z₁ - s))
      ((1 / 2) * (-U_hat (z₁ - t)) * V (z₁ - t)) t := by
    refine ((hdV (z₁ - t)).comp t hz_sub).congr_deriv ?_; ring
  have hw : HasDerivAt (fun s ↦ W_hat (z₁ - s))
      (-((1 / (1 - V (z₁ - t))) *
        ((1 / 2) * U_hat (z₁ - t) * V (z₁ - t) * W_hat (z₁ - t) - 2 * W_hat (z₁ - t) -
          U_hat (z₁ - t) * (1 - V (z₁ - t))))) t := by
    simpa [Function.comp_def] using (hdW (z₁ - t)).comp t hz_sub
  refine ⟨hu, hv, (hw.sub hu).congr_deriv ?_⟩
  have h1V : 1 - V (z₁ - t) ≠ 0 := sub_ne_zero.mpr (hV (z₁ - t)).ne'
  field_simp [h1V]; ring

private lemma strictly_pos_back_of_pos_init {u v w : ℝ → ℝ}
    (hv_lt : ∀ t : ℝ, v t < 1)
    (hdu : ∀ t : ℝ, HasDerivAt u (w t) t)
    (hdv : ∀ t : ℝ, HasDerivAt v ((1 / 2) * u t * v t) t)
    (hdwu : ∀ t : ℝ, HasDerivAt (fun s ↦ w s - u s)
      ((1 / (1 - v t)) *
        ((1 / 2) * u t * v t * w t + (1 + v t) * (w t - u t) + 2 * v t * u t)) t)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0) (hwu0 : 0 < w 0 - u 0) :
    ∀ t ≥ 0, 0 < u t ∧ 0 < v t ∧ 0 < w t - u t := by
  have hv_all_pos : ∀ t : ℝ, 0 < v t := by
    have heq : ∀ t, v t = v 0 * Real.exp (∫ s in (0 : ℝ)..t, (1 / 2) * u s) := fun t ↦ by
      let I := fun r ↦ ∫ s in (0 : ℝ)..r, (1 / 2) * u s
      let H := fun r ↦ v r * Real.exp (-I r)
      have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hdu s).continuousAt
      have hI : ∀ r, HasDerivAt I ((1 / 2) * u r) r := fun r ↦
        intervalIntegral.integral_hasDerivAt_right
          ((continuous_const.mul hu_cont).intervalIntegrable 0 r)
          (continuous_const.mul hu_cont).aestronglyMeasurable.stronglyMeasurableAtFilter
          (continuous_const.mul hu_cont).continuousAt
      have hH : ∀ r, HasDerivAt H 0 r := fun r ↦
        ((hdv r).mul (hI r).neg.exp).congr_deriv (by ring)
      have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hH r).differentiableAt)
        (fun r ↦ (hH r).deriv) t 0
      dsimp only [H, I] at hconst
      rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
      calc
        v t = (v t * Real.exp (-∫ s in (0 : ℝ)..t, (1 / 2) * u s)) *
            Real.exp (∫ s in (0 : ℝ)..t, (1 / 2) * u s) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = v 0 * Real.exp (∫ s in (0 : ℝ)..t, (1 / 2) * u s) := by rw [hconst]
    exact fun t ↦ (heq t).symm ▸ mul_pos hv0 (Real.exp_pos _)
  let g : ℝ → ℝ := fun t ↦ min (u t) (w t - u t)
  have hg_cont : Continuous g :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hdu t).continuousAt).min
      (continuous_iff_continuousAt.mpr fun t ↦ (hdwu t).continuousAt)
  have hg_pos : ∀ t ≥ 0, 0 < g t := by
    intro t ht
    by_contra hle
    push Not at hle
    let S := {s ∈ Icc 0 t | g s ≤ 0}
    have hS_cl : IsClosed S := hg_cont.continuousOn.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
    let tstar := sInf S
    have hmem : tstar ∈ S := hS_cl.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hle⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne hmem.1.1 fun h ↦ by
        have hm := hmem.2
        rw [← h] at hm
        linarith [hm, lt_min hu0 hwu0]
    have hpos_on : ∀ s ∈ Ico 0 tstar, 0 < u s ∧ 0 < w s - u s := fun s hs ↦ by
      by_contra hnot
      have hgs : g s ≤ 0 := by
        dsimp only [g]
        rcases le_or_gt (u s) 0 with hus | hus
        · exact (min_le_left _ _).trans hus
        · exact (min_le_right _ _).trans (by linarith [not_and.mp hnot hus])
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hgs⟩)
    have hu_mono : MonotoneOn u (Icc 0 tstar) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
        (fun s _ ↦ (hdu s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hdu s).hasDerivWithinAt) fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_mem : s ∈ Ico 0 tstar := ⟨hs.1.le, hs.2⟩
          linarith [(hpos_on s hs_mem).1, (hpos_on s hs_mem).2]
    have hwu_mono : MonotoneOn (fun s ↦ w s - u s) (Icc 0 tstar) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
        (fun s _ ↦ (hdwu s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hdwu s).hasDerivWithinAt) fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_mem : s ∈ Ico 0 tstar := ⟨hs.1.le, hs.2⟩
          obtain ⟨hus, hwus⟩ := hpos_on s hs_mem
          have hvs := hv_all_pos s
          have h1vs : 0 < 1 - v s := sub_pos.mpr (hv_lt s)
          have hws : 0 < w s := by linarith
          positivity
    have hu_t : u 0 ≤ u tstar :=
      hu_mono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
    have hwu_t : w 0 - u 0 ≤ w tstar - u tstar :=
      hwu_mono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
    have hg_gt : 0 < g tstar := lt_min (hu0.trans_le hu_t) (hwu0.trans_le hwu_t)
    linarith [hmem.2]
  exact fun t ht ↦ ⟨(hg_pos t ht).trans_le (min_le_left _ _), hv_all_pos t,
    (hg_pos t ht).trans_le (min_le_right _ _)⟩

/-- **Sign discrepancy part 1 (`article.tex:416--425`)**: any solution `(U_hat, V, W_hat)` on
`[z₀, ∞)` satisfying the `+1`-signed asymptotic `\eqref{eq:innerProblemIC}` must satisfy
`U_hat(z) < 0` and `V(z) > V_∞` for all sufficiently large `z`. -/
theorem eventually_neg_U_and_gt_V_of_positive_sign_branch {V_inf z₀ : ℝ}
    (hV0 : 0 < V_inf) (hV1 : V_inf < 1) {U_hat V W_hat : ℝ → ℝ}
    (_hsol : IsInnerODESolutionOn (Ici z₀) U_hat V W_hat)
    (hasymp : (fun z ↦ ![U_hat z, V z, W_hat z] -
        (residentEquilibrium V_inf +
          Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
      fun z ↦ Real.exp (innerFastEigenvalue V_inf * z)) :
    (∀ᶠ z in atTop, U_hat z < 0) ∧ (∀ᶠ z in atTop, V_inf < V z) ∧
      (∀ᶠ z in atTop, 0 < W_hat z + U_hat z) := by
  set lam := innerFastEigenvalue V_inf
  have hlam : lam < -1 := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hcomp : ∀ i : Fin 3,
      Tendsto (fun z ↦ (![U_hat z, V z, W_hat z] i -
        (residentEquilibrium V_inf i +
          Real.exp (lam * z) * innerFastEigenvector V_inf i)) / Real.exp (lam * z))
        atTop (𝓝 0) := by
    intro i
    have hasymp' : (fun z ↦ ![U_hat z, V z, W_hat z] -
        (residentEquilibrium V_inf + Real.exp (lam * z) • innerFastEigenvector V_inf)) =o[atTop]
        fun z ↦ Real.exp (lam * z) := hasymp
    have hnorm : Tendsto (fun z ↦ ‖![U_hat z, V z, W_hat z] -
        (residentEquilibrium V_inf + Real.exp (lam * z) • innerFastEigenvector V_inf)‖ /
        Real.exp (lam * z)) atTop (𝓝 0) :=
      (Asymptotics.isLittleO_iff_tendsto'
        (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero (lam * z)))).mp
        hasymp'.norm_left
    refine squeeze_zero_norm ?_ hnorm
    intro z
    have hle : ‖(![U_hat z, V z, W_hat z] -
        (residentEquilibrium V_inf + Real.exp (lam * z) • innerFastEigenvector V_inf)) i‖ ≤
        ‖![U_hat z, V z, W_hat z] -
          (residentEquilibrium V_inf + Real.exp (lam * z) • innerFastEigenvector V_inf)‖ :=
      norm_le_pi_norm _ i
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_right (by simpa using hle) (Real.exp_pos _).le
  have hU_lim : Tendsto (fun z ↦ U_hat z / Real.exp (lam * z)) atTop (𝓝 lam) := by
    have h0 := (hcomp 0).add (tendsto_const_nhds (x := lam))
    simp only [zero_add] at h0
    refine h0.congr' (Eventually.of_forall fun z ↦ ?_)
    simp [innerFastEigenvector]
    field_simp [(Real.exp_pos (lam * z)).ne']; ring
  have hV_lim : Tendsto (fun z ↦ (V z - V_inf) / Real.exp (lam * z)) atTop (𝓝 (V_inf / 2)) := by
    have h1 := (hcomp 1).add (tendsto_const_nhds (x := V_inf / 2))
    simp only [zero_add] at h1
    refine h1.congr' (Eventually.of_forall fun z ↦ ?_)
    simp [innerFastEigenvector]
    field_simp [(Real.exp_pos (lam * z)).ne']; ring
  have hW_lim : Tendsto (fun z ↦ W_hat z / Real.exp (lam * z)) atTop (𝓝 (lam ^ 2)) := by
    have h2 := (hcomp 2).add (tendsto_const_nhds (x := lam ^ 2))
    simp only [zero_add] at h2
    refine h2.congr' (Eventually.of_forall fun z ↦ ?_)
    simp [innerFastEigenvector]
    field_simp [(Real.exp_pos (lam * z)).ne']; ring
  have hU_neg : ∀ᶠ z in atTop, U_hat z < 0 := by
    filter_upwards [hU_lim.eventually (gt_mem_nhds (by linarith : lam < 0))] with z hz
    have hmul := mul_neg_of_neg_of_pos hz (Real.exp_pos (lam * z))
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
  have hV_gt : ∀ᶠ z in atTop, V_inf < V z := by
    filter_upwards [hV_lim.eventually (lt_mem_nhds (by positivity : 0 < V_inf / 2))] with z hz
    have hmul := mul_pos hz (Real.exp_pos (lam * z))
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul; linarith
  have hWU_lim : Tendsto (fun z ↦ (W_hat z + U_hat z) / Real.exp (lam * z)) atTop
      (𝓝 (lam ^ 2 + lam)) := by
    simpa only [add_div] using hW_lim.add hU_lim
  have hWU_pos : ∀ᶠ z in atTop, 0 < W_hat z + U_hat z := by
    have hpos_lim : 0 < lam ^ 2 + lam := by nlinarith
    filter_upwards [hWU_lim.eventually (lt_mem_nhds hpos_lim)] with z hz
    have hmul := mul_pos hz (Real.exp_pos (lam * z))
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
  exact ⟨hU_neg, hV_gt, hWU_pos⟩

/-- **Sign discrepancy counterexample (`\eqref{eq:innerProblemIC}` of `arXiv:2411.12232v2`)**:
for any `V_∞ ∈ (0, 1)`, no global solution `(U_hat, V, W_hat)` of `\eqref{eq:innerProblem}` on `ℝ`
with `V z < 1` everywhere can satisfy the `+1`-signed fast-mode asymptotic condition
`![U_hat z, V z, W_hat z] = ![0, V_∞, 0] + e^{Λ z} [Λ, V_∞ / 2, Λ²]^T + o(e^{Λ z})` as `z → +∞`
(backward integration forces `u(t) ≥ u(0) e^t` and `v(t) ≥ v(0) exp((u(0)/2)(e^t - 1)) ≥ 1`). -/
theorem not_exists_global_innerSolution_positive_sign_branch {V_inf : ℝ}
    (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    ¬ ∃ U_hat V W_hat : ℝ → ℝ,
      IsInnerODESolution U_hat V W_hat ∧
        (fun z ↦ ![U_hat z, V z, W_hat z] -
          (residentEquilibrium V_inf +
            Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
          fun z ↦ Real.exp (innerFastEigenvalue V_inf * z) := by
  rintro ⟨U_hat, V, W_hat, hsol, hasymp⟩
  obtain ⟨hU_neg, hV_gt, hWU_pos⟩ :=
    eventually_neg_U_and_gt_V_of_positive_sign_branch hV0 hV1 (hsol.to_on (Ici 0)) hasymp
  obtain ⟨z₁, ⟨hz₁_U, hz₁_V⟩, hz₁_WU⟩ := ((hU_neg.and hV_gt).and hWU_pos).exists
  let u : ℝ → ℝ := fun t ↦ -U_hat (z₁ - t)
  let v : ℝ → ℝ := fun t ↦ V (z₁ - t)
  let w : ℝ → ℝ := fun t ↦ W_hat (z₁ - t)
  have hderiv : ∀ t : ℝ, HasDerivAt u (w t) t ∧ HasDerivAt v ((1 / 2) * u t * v t) t ∧
      HasDerivAt (fun s ↦ w s - u s)
        ((1 / (1 - v t)) *
          ((1 / 2) * u t * v t * w t + (1 + v t) * (w t - u t) + 2 * v t * u t)) t :=
    fun t ↦ hasDerivAt_neg_sign_back hsol z₁ t
  have hpos : ∀ t ≥ 0, 0 < u t ∧ 0 < v t ∧ 0 < w t - u t :=
    strictly_pos_back_of_pos_init (fun t ↦ hsol.1 (z₁ - t)) (fun t ↦ (hderiv t).1)
      (fun t ↦ (hderiv t).2.1) (fun t ↦ (hderiv t).2.2)
      (by dsimp [u]; rw [sub_zero]; linarith)
      (by dsimp [v]; rw [sub_zero]; linarith)
      (by dsimp [u, w]; rw [sub_zero]; linarith)
  have hu_exp_ge : ∀ t ≥ 0, u 0 * Real.exp t ≤ u t := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ Real.exp (-s) * u s
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (Real.exp (-s) * (w s - u s)) s := fun s ↦
      ((hasDerivAt_neg s).exp.mul (hderiv s).1).congr_deriv (by ring)
    have hf_mono : MonotoneOn f (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hf_deriv s).hasDerivWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          exact mul_nonneg (Real.exp_pos _).le (hpos s hs.1.le).2.2.le
    have h0t : f 0 ≤ f t := hf_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [f] at h0t; rw [neg_zero, Real.exp_zero, one_mul] at h0t
    have := mul_le_mul_of_nonneg_left h0t (Real.exp_pos t).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm (Real.exp t)]
      at this
  have hv_ge : ∀ t ≥ 0, v 0 * Real.exp ((u 0 / 2) * (Real.exp t - 1)) ≤ v t := by
    intro t ht
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (1 / 2) * u s
    let H : ℝ → ℝ := fun r ↦ v r * Real.exp (-I r)
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).1.continuousAt
    have hI : ∀ r, HasDerivAt I ((1 / 2) * u r) r := fun r ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_const.mul hu_cont).intervalIntegrable 0 r)
        (continuous_const.mul hu_cont).aestronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_const.mul hu_cont).continuousAt
    have hH : ∀ r, HasDerivAt H 0 r := fun r ↦
      ((hderiv r).2.1.mul (hI r).neg.exp).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hH r).differentiableAt)
      (fun r ↦ (hH r).deriv) t 0
    dsimp only [H, I] at hconst
    rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
    have hv_eq : v t = v 0 * Real.exp (∫ s in (0 : ℝ)..t, (1 / 2) * u s) := by
      calc
        v t = (v t * Real.exp (-∫ s in (0 : ℝ)..t, (1 / 2) * u s)) *
            Real.exp (∫ s in (0 : ℝ)..t, (1 / 2) * u s) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = v 0 * Real.exp (∫ s in (0 : ℝ)..t, (1 / 2) * u s) := by rw [hconst]
    have hint_ge : (u 0 / 2) * (Real.exp t - 1) ≤ ∫ s in (0 : ℝ)..t, (1 / 2) * u s := by
      have h1 : IntervalIntegrable (fun s ↦ (u 0 / 2) * Real.exp s) volume 0 t :=
        (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 t
      have h2 : IntervalIntegrable (fun s ↦ (1 / 2) * u s) volume 0 t :=
        (continuous_const.mul hu_cont).intervalIntegrable 0 t
      have hmono := intervalIntegral.integral_mono_on ht h1 h2 fun s hs ↦ by
        linarith [hu_exp_ge s hs.1]
      rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero] at hmono
      exact hmono
    rw [hv_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_ge) (hpos 0 le_rfl).2.1.le
  have hu0_pos : 0 < u 0 := (hpos 0 le_rfl).1
  have hv0_pos : 0 < v 0 := (hpos 0 le_rfl).2.1
  have hlim : Tendsto (fun t : ℝ ↦ v 0 * Real.exp ((u 0 / 2) * (Real.exp t - 1)))
      atTop atTop := by
    refine Tendsto.const_mul_atTop hv0_pos ?_
    refine Real.tendsto_exp_atTop.comp ?_
    exact Tendsto.const_mul_atTop (half_pos hu0_pos)
      (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨T, hT_ge, hT_nn⟩ :=
    ((hlim.eventually (eventually_ge_atTop 1)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hvT_ge := hT_ge.trans (hv_ge T hT_nn)
  exact absurd (hsol.1 (z₁ - T)) (not_lt.mpr hvT_ge)

/-! ### 4. Construction of the Repaired Fast-Decay Branch at `+∞` via Banach Contraction -/

section ContractionAtInfinity

/-- Linearization `D F_inner(0, V_∞, 0)` as a continuous linear map on `ℝ³`. -/
noncomputable def innerLinearMap (V_inf : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (innerResidentJacobian V_inf)).toContinuousLinearMap

theorem innerLinearMap_apply (V_inf : ℝ) (w : Fin 3 → ℝ) :
    innerLinearMap V_inf w = innerResidentJacobian V_inf *ᵥ w := by rfl

/-- Nonlinear remainder `N(w) = F_inner((0, V_∞, 0) + w) - D F_inner(0, V_∞, 0) w` around the
resident equilibrium `(0, V_∞, 0)`. -/
noncomputable def innerNonlin (V_inf : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  innerODEField (residentEquilibrium V_inf + w) - innerLinearMap V_inf w

theorem innerNonlin_def (V_inf : ℝ) (w : Fin 3 → ℝ) :
    innerNonlin V_inf w =
      innerODEField (residentEquilibrium V_inf + w) - innerLinearMap V_inf w := by
  rfl

theorem innerNonlin_zero (V_inf : ℝ) : innerNonlin V_inf 0 = 0 := by
  ext i; fin_cases i <;>
    simp [innerNonlin, innerLinearMap, innerODEField, innerResidentJacobian]

private lemma hasFDerivAt_innerNonlin {V_inf : ℝ} (_hV1 : V_inf < 1) {w : Fin 3 → ℝ}
    (hw1 : V_inf + w 1 ≠ 1) :
    HasFDerivAt (innerNonlin V_inf)
      (fderiv ℝ innerODEField (residentEquilibrium V_inf + w) - innerLinearMap V_inf) w := by
  have hdiff : DifferentiableAt ℝ innerODEField (residentEquilibrium V_inf + w) :=
    (contDiffAt_innerODEField 1 (by simpa using hw1)).differentiableAt one_ne_zero
  have hshift : HasFDerivAt (fun x : Fin 3 → ℝ ↦ innerODEField (residentEquilibrium V_inf + x))
      (fderiv ℝ innerODEField (residentEquilibrium V_inf + w)) w := by
    simpa [one_smul] using hdiff.hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_add (residentEquilibrium V_inf))
  exact hshift.sub (innerLinearMap V_inf).hasFDerivAt

/-- Quadratic Lipschitz bound on the nonlinear remainder `innerNonlin V_∞` on the closed ball
`‖w‖ ≤ (1 - V_∞) / 2`. -/
theorem innerNonlin_lipschitz_const {V_inf : ℝ} (_hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    ∃ L > 0, ∀ w₁ w₂ : Fin 3 → ℝ,
      ‖w₁‖ ≤ (1 - V_inf) / 2 → ‖w₂‖ ≤ (1 - V_inf) / 2 →
        ‖innerNonlin V_inf w₁ - innerNonlin V_inf w₂‖ ≤
          L * max ‖w₁‖ ‖w₂‖ * ‖w₁ - w₂‖ := by
  let δ : ℝ := (1 - V_inf) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hV1)
  let N := innerNonlin V_inf
  let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun w ↦ fderiv ℝ N w
  have hD_lip : ∃ K : ℝ≥0, LipschitzOnWith K D (Metric.closedBall 0 δ) := by
    let r_open : ℝ := (1 - V_inf) * (3 / 4)
    have hr_open : δ < r_open := by dsimp [δ, r_open]; linarith
    have hsub : Metric.closedBall (0 : Fin 3 → ℝ) δ ⊆ Metric.ball 0 r_open :=
      Metric.closedBall_subset_ball hr_open
    have hN_open : ContDiffOn ℝ 2 N (Metric.ball (0 : Fin 3 → ℝ) r_open) := by
      intro w hw
      have hw1 : |w 1| ≤ r_open :=
        (norm_le_pi_norm w 1).trans (le_of_lt (mem_ball_zero_iff.mp hw))
      have hne : (residentEquilibrium V_inf + w) 1 ≠ 1 := by
        simp only [Pi.add_apply, residentEquilibrium_one]
        have : V_inf + w 1 ≤ V_inf + r_open := by linarith [(abs_le.mp hw1).2]
        dsimp [r_open] at this; linarith
      have hc := (contDiffAt_innerODEField 2 hne).comp w (contDiffAt_const.add contDiffAt_id)
      exact (hc.sub (innerLinearMap V_inf).contDiff.contDiffAt).contDiffWithinAt
    have hD_open : ContDiffOn ℝ 1 D (Metric.ball (0 : Fin 3 → ℝ) r_open) :=
      hN_open.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hDf_cont : ContinuousOn (fderiv ℝ D) (Metric.closedBall (0 : Fin 3 → ℝ) δ) :=
      (hD_open.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hsub
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) δ).exists_bound_of_continuousOn hDf_cont
    let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
    refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun w hw ↦ ?_)
      (fun w hw ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC w hw).trans (le_max_left C 0))
      (convex_closedBall (0 : Fin 3 → ℝ) δ)⟩
    have hdiff : DifferentiableAt ℝ D w :=
      (hD_open.differentiableOn one_ne_zero w (hsub hw)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hsub hw))
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨K, hD_lip⟩ := hD_lip
  have hD0 : D 0 = 0 := by
    have h0 := hasFDerivAt_innerNonlin hV1 (w := 0) (by simpa using hV1.ne)
    rw [add_zero] at h0
    have hlin := hasFDerivAt_innerODEField_residentEquilibrium hV1.ne
    have hlin' : fderiv ℝ innerODEField (residentEquilibrium V_inf) = innerLinearMap V_inf :=
      hlin.fderiv
    dsimp [D]; rw [h0.fderiv, hlin', sub_self]
  let L : ℝ := max (K : ℝ) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨L, hL_pos, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  let m : ℝ := max ‖w₁‖ ‖w₂‖
  have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg w₁) (le_max_left _ _)
  have hm_le : m ≤ δ := max_le hw₁ hw₂
  have hw₁_m : w₁ ∈ Metric.closedBall (0 : Fin 3 → ℝ) m :=
    mem_closedBall_zero_iff.mpr (le_max_left _ _)
  have hw₂_m : w₂ ∈ Metric.closedBall (0 : Fin 3 → ℝ) m :=
    mem_closedBall_zero_iff.mpr (le_max_right _ _)
  have hbound_D : ∀ w ∈ Metric.closedBall (0 : Fin 3 → ℝ) m, ‖D w‖ ≤ L * m := by
    intro w hw
    have hw_δ : w ∈ Metric.closedBall (0 : Fin 3 → ℝ) δ :=
      Metric.closedBall_subset_closedBall hm_le hw
    have h0_δ : (0 : Fin 3 → ℝ) ∈ Metric.closedBall 0 δ := Metric.mem_closedBall_self hδ.le
    have hlip := hD_lip.norm_sub_le hw_δ h0_δ
    rw [hD0, sub_zero, sub_zero] at hlip
    calc ‖D w‖ ≤ (K : ℝ) * ‖w‖ := hlip
      _ ≤ L * m := mul_le_mul (le_max_left _ _) (mem_closedBall_zero_iff.mp hw)
          (norm_nonneg w) hL_pos.le
  have hN_m : ∀ w ∈ Metric.closedBall (0 : Fin 3 → ℝ) m,
      HasFDerivWithinAt N (D w) (Metric.closedBall 0 m) w := by
    intro w hw
    have hw_δ : w ∈ Metric.closedBall (0 : Fin 3 → ℝ) δ :=
      Metric.closedBall_subset_closedBall hm_le hw
    have hw1 : |w 1| ≤ δ := (norm_le_pi_norm w 1).trans (mem_closedBall_zero_iff.mp hw_δ)
    have hne : V_inf + w 1 ≠ 1 := by
      have hw1_le : w 1 ≤ (1 - V_inf) / 2 := (abs_le.mp hw1).2
      linarith
    have hfd := hasFDerivAt_innerNonlin hV1 hne
    dsimp only [N, D]
    rw [hfd.fderiv]
    exact hfd.hasFDerivWithinAt
  exact (convex_closedBall (0 : Fin 3 → ℝ) m).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hN_m hbound_D hw₂_m hw₁_m

/-- Backward-time semigroup bound `‖exp(t A) x‖ ≤ K e^{Λ t} ‖x‖` for `t ≤ 0`, dominated by the
fastest negative eigenvalue `Λ < λ₂ < 0`. -/
theorem norm_exp_innerLinearMap_le {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    ∃ K > 0, ∀ t : ℝ, t ≤ 0 → ∀ x : Fin 3 → ℝ,
      ‖NormedSpace.exp (t • innerLinearMap V_inf) x‖ ≤
        K * Real.exp (innerFastEigenvalue V_inf * t) * ‖x‖ := by
  let A := innerLinearMap V_inf
  let lam := innerFastEigenvalue V_inf
  let lam2 := innerSlowEigenvalue V_inf
  have hlam_lt : lam < -1 := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hlam_neg : lam < 0 := by linarith
  have hlam2_neg : lam2 < 0 := (innerSlowEigenvalue_mem_Ioo hV0 hV1).2
  have hdiff_ne : lam2 - lam ≠ 0 :=
    sub_ne_zero.mpr (innerFastEigenvalue_lt_innerSlowEigenvalue hV0 hV1).ne'
  have hlam_ne : lam ≠ 0 := hlam_neg.ne
  have hlam2_ne : lam2 ≠ 0 := hlam2_neg.ne
  let c2 : (Fin 3 → ℝ) → ℝ := fun x ↦ (x 2 - lam * x 0) / (lam2 * (lam2 - lam))
  let c3 : (Fin 3 → ℝ) → ℝ := fun x ↦ (lam2 * x 0 - x 2) / (lam * (lam2 - lam))
  let c1 : (Fin 3 → ℝ) → ℝ := fun x ↦ x 1 - (V_inf / 2) * (c2 x + c3 x)
  have hdecomp : ∀ x : Fin 3 → ℝ,
      x = c1 x • innerCenterEigenvector + c2 x • innerSlowEigenvector V_inf +
        c3 x • innerFastEigenvector V_inf := by
    intro x
    ext i; fin_cases i
    · simp only [c1, c2, c3, innerCenterEigenvector, innerSlowEigenvector, innerFastEigenvector,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, mul_zero,
        zero_add]
      field_simp [hlam_ne, hlam2_ne, hdiff_ne]; ring
    · simp [c1, innerCenterEigenvector, innerSlowEigenvector, innerFastEigenvector]; ring
    · simp [c1, c2, c3, innerCenterEigenvector, innerSlowEigenvector, innerFastEigenvector]
      field_simp [hlam_ne, hlam2_ne, hdiff_ne]; ring
  have heig1 : ∀ t : ℝ, (t • A) innerCenterEigenvector = (0 : ℝ) • innerCenterEigenvector := by
    intro t
    ext i
    simp [A, innerLinearMap, innerResidentJacobian_mulVec_center]
  have heig2 : ∀ t : ℝ,
      (t • A) (innerSlowEigenvector V_inf) = (t * lam2) • innerSlowEigenvector V_inf := by
    intro t
    ext i
    simp [A, innerLinearMap, innerResidentJacobian_mulVec_slow hV0 hV1]; ring
  have heig3 : ∀ t : ℝ,
      (t • A) (innerFastEigenvector V_inf) = (t * lam) • innerFastEigenvector V_inf := by
    intro t
    ext i
    simp [A, innerLinearMap, innerResidentJacobian_mulVec_fast hV0 hV1]; ring
  let M2 : ℝ := (1 + |lam|) / |lam2 * (lam2 - lam)|
  let M3 : ℝ := (|lam2| + 1) / |lam * (lam2 - lam)|
  let M1 : ℝ := 1 + (V_inf / 2) * (M2 + M3)
  let K : ℝ := max (M1 * ‖innerCenterEigenvector‖ + M2 * ‖innerSlowEigenvector V_inf‖ +
    M3 * ‖innerFastEigenvector V_inf‖) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K, hK_pos, fun t ht x ↦ ?_⟩
  have h1_le : (1 : ℝ) ≤ Real.exp (lam * t) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hlam_neg.le ht)
  have h2_le : Real.exp (lam2 * t) ≤ Real.exp (lam * t) :=
    Real.exp_le_exp.mpr (by nlinarith [innerFastEigenvalue_lt_innerSlowEigenvalue hV0 hV1])
  have hc2 : |c2 x| ≤ M2 * ‖x‖ := by
    dsimp [c2, M2]
    rw [abs_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hx0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    have hx2 : |x 2| ≤ ‖x‖ := norm_le_pi_norm x 2
    calc |x 2 - lam * x 0| ≤ |x 2| + |lam| * |x 0| := by
          simpa [abs_mul] using abs_sub_le (x 2) 0 (lam * x 0)
      _ ≤ (1 + |lam|) * ‖x‖ := by nlinarith [abs_nonneg lam]
  have hc3 : |c3 x| ≤ M3 * ‖x‖ := by
    dsimp [c3, M3]
    rw [abs_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hx0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    have hx2 : |x 2| ≤ ‖x‖ := norm_le_pi_norm x 2
    calc |lam2 * x 0 - x 2| ≤ |lam2| * |x 0| + |x 2| := by
          simpa [abs_mul] using abs_sub_le (lam2 * x 0) 0 (x 2)
      _ ≤ (|lam2| + 1) * ‖x‖ := by nlinarith [abs_nonneg lam2]
  have hc1 : |c1 x| ≤ M1 * ‖x‖ := by
    dsimp [c1, M1]
    have hx1 : |x 1| ≤ ‖x‖ := norm_le_pi_norm x 1
    have habs : |x 1 - (V_inf / 2) * (c2 x + c3 x)| ≤ |x 1| + (V_inf / 2) * |c2 x + c3 x| := by
      simpa [abs_mul, abs_of_pos (half_pos hV0)] using
        abs_sub_le (x 1) 0 ((V_inf / 2) * (c2 x + c3 x))
    calc |x 1 - (V_inf / 2) * (c2 x + c3 x)|
        ≤ |x 1| + (V_inf / 2) * (|c2 x| + |c3 x|) := by
          nlinarith [abs_add_le (c2 x) (c3 x), half_pos hV0]
      _ ≤ (1 + (V_inf / 2) * (M2 + M3)) * ‖x‖ := by nlinarith [half_pos hV0]
  have hexp_eq : NormedSpace.exp (t • A) x =
      c1 x • innerCenterEigenvector +
        (c2 x * Real.exp (lam2 * t)) • innerSlowEigenvector V_inf +
        (c3 x * Real.exp (lam * t)) • innerFastEigenvector V_inf := by
    conv_lhs => rw [hdecomp x]
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) (heig1 t),
      ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) (heig2 t),
      ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) (heig3 t)]
    simp only [← Real.exp_eq_exp_ℝ, Real.exp_zero, one_smul, smul_smul, mul_comm]
  rw [hexp_eq]
  have htr : ‖c1 x • innerCenterEigenvector +
        (c2 x * Real.exp (lam2 * t)) • innerSlowEigenvector V_inf +
        (c3 x * Real.exp (lam * t)) • innerFastEigenvector V_inf‖ ≤
      ‖c1 x • innerCenterEigenvector‖ +
        ‖(c2 x * Real.exp (lam2 * t)) • innerSlowEigenvector V_inf‖ +
        ‖(c3 x * Real.exp (lam * t)) • innerFastEigenvector V_inf‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (Real.exp_pos (lam2 * t)),
    abs_of_pos (Real.exp_pos (lam * t))] at htr
  have hsum_le : |c1 x| * ‖innerCenterEigenvector‖ +
      |c2 x| * Real.exp (lam2 * t) * ‖innerSlowEigenvector V_inf‖ +
      |c3 x| * Real.exp (lam * t) * ‖innerFastEigenvector V_inf‖ ≤
      (M1 * ‖innerCenterEigenvector‖ + M2 * ‖innerSlowEigenvector V_inf‖ +
        M3 * ‖innerFastEigenvector V_inf‖) * Real.exp (lam * t) * ‖x‖ := by
    have hM2_nn : 0 ≤ M2 := div_nonneg (by positivity) (abs_nonneg _)
    have hM3_nn : 0 ≤ M3 := div_nonneg (by positivity) (abs_nonneg _)
    have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
    have t1 : |c1 x| * ‖innerCenterEigenvector‖ ≤
        M1 * ‖innerCenterEigenvector‖ * Real.exp (lam * t) * ‖x‖ := by
      calc |c1 x| * ‖innerCenterEigenvector‖
          ≤ (M1 * ‖x‖) * ‖innerCenterEigenvector‖ :=
            mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
        _ ≤ (M1 * ‖x‖) * ‖innerCenterEigenvector‖ * Real.exp (lam * t) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = M1 * ‖innerCenterEigenvector‖ * Real.exp (lam * t) * ‖x‖ := by ring
    have t2 : |c2 x| * Real.exp (lam2 * t) * ‖innerSlowEigenvector V_inf‖ ≤
        M2 * ‖innerSlowEigenvector V_inf‖ * Real.exp (lam * t) * ‖x‖ := by
      calc |c2 x| * Real.exp (lam2 * t) * ‖innerSlowEigenvector V_inf‖
          ≤ (M2 * ‖x‖) * Real.exp (lam * t) * ‖innerSlowEigenvector V_inf‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hc2 h2_le (Real.exp_pos _).le (by positivity)) (norm_nonneg _)
        _ = M2 * ‖innerSlowEigenvector V_inf‖ * Real.exp (lam * t) * ‖x‖ := by ring
    have t3 : |c3 x| * Real.exp (lam * t) * ‖innerFastEigenvector V_inf‖ ≤
        M3 * ‖innerFastEigenvector V_inf‖ * Real.exp (lam * t) * ‖x‖ := by
      calc |c3 x| * Real.exp (lam * t) * ‖innerFastEigenvector V_inf‖
          ≤ (M3 * ‖x‖) * Real.exp (lam * t) * ‖innerFastEigenvector V_inf‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc3 (Real.exp_pos _).le) (norm_nonneg _)
        _ = M3 * ‖innerFastEigenvector V_inf‖ * Real.exp (lam * t) * ‖x‖ := by ring
    linarith
  exact htr.trans (hsum_le.trans (by
    have hexp_nn : 0 ≤ Real.exp (lam * t) * ‖x‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg x)
    calc (M1 * ‖innerCenterEigenvector‖ + M2 * ‖innerSlowEigenvector V_inf‖ +
          M3 * ‖innerFastEigenvector V_inf‖) * Real.exp (lam * t) * ‖x‖
        = (M1 * ‖innerCenterEigenvector‖ + M2 * ‖innerSlowEigenvector V_inf‖ +
          M3 * ‖innerFastEigenvector V_inf‖) * (Real.exp (lam * t) * ‖x‖) := by ring
      _ ≤ K * (Real.exp (lam * t) * ‖x‖) := mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn
      _ = K * Real.exp (lam * t) * ‖x‖ := by ring))

end ContractionAtInfinity

end Papers.arxiv_2411_12232
