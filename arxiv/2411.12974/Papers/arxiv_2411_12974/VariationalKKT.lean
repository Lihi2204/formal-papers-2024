module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewa Kim, Demetrio Labate, Kamrun Mily,
   Annalisa Quaini, "Data driven learning to enhance a kinetic model of distressed crowd
   dynamics", arXiv:2411.12974 (v1), https://arxiv.org/abs/2411.12974. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_12974.BenchmarkConfigurations
public import Papers.arxiv_2411_12974.DomainAndKinematics
public import Papers.arxiv_2411_12974.KineticForwardAndInverse
public import Papers.arxiv_2411_12974.TransitionOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Time-Discrete Variational Problem and KKT Optimality System

Formalization of the discretize-then-optimize time-discrete inverse crowd dynamics variational
problem, inner-product and Euclidean dot-product Lagrangian functionals, exact partial Fréchet
gradients and derivatives, coupled Karush–Kuhn–Tucker (KKT) optimality system, unregularized
orthogonality, equal adjoint components, and equivalence with
`Optimization.NonlinearProgram.IsKKTPoint` from Section 3.2 of Kim, Labate, Mily, and Quaini,
*Data driven learning to enhance a kinetic model of distressed crowd dynamics*
(`arXiv:2411.12974v1`).

## Main declarations

- **Time-discrete variational problem**: `discreteDataMismatch`, `discreteTikhonovReg`,
  `discreteRegObjective`, `IsTimeDiscreteMinimizer`,
  `isTimeDiscreteMinimizer_of_objective_eq_zero`, `exists_isTimeDiscreteMinimizer_eight`.
- **Time-discrete Lagrangians and KKT system**: `discreteInnerLagrangian`, `setDotLagrangian`,
  `discreteDotLagrangian`, `hasGradientAt_setDotLagrangian_state`,
  `hasDerivAt_setDotLagrangian_control`, `hasGradientAt_discreteDotLagrangian_mul`,
  `hasGradientAt_discreteDotLagrangian_state`, `hasDerivAt_discreteDotLagrangian_control`,
  `IsTimeDiscreteKKT`, `isTimeDiscreteKKT_iff_stationarity`,
  `isTimeDiscreteKKT_unregularized_iff_orthogonal`, `adjoint_components_eq_of_isTimeDiscreteKKT`,
  `timeDiscreteNLP`, `isTimeDiscreteKKT_iff_isKKTPoint`, `isKKTPoint_of_isTimeDiscreteKKT`.

## Source correspondence

Anchored to `arXiv.tex`:

- Data mismatch $\mathcal{J}^n$, Tikhonov regularization $\mathcal{R}^n$, regularized objective
  $\mathcal{J}^{\mathcal{R},n+1}$,
  and constrained time-discrete minimization problem: `discreteDataMismatch`,
  `discreteTikhonovReg`, `discreteRegObjective`, `IsTimeDiscreteMinimizer`.
- Inner-product and dot-product Lagrangians:
  `discreteInnerLagrangian`, `discreteDotLagrangian`.
- Coupled KKT system,
  unregularized orthogonality, equal adjoint components, and bridge to
  `Optimization.NonlinearProgram.IsKKTPoint`: `hasGradientAt_discreteDotLagrangian_mul`,
  `hasGradientAt_discreteDotLagrangian_state`, `hasDerivAt_discreteDotLagrangian_control`,
  `IsTimeDiscreteKKT`, `isTimeDiscreteKKT_iff_stationarity`,
  `isTimeDiscreteKKT_unregularized_iff_orthogonal`, `adjoint_components_eq_of_isTimeDiscreteKKT`,
  `timeDiscreteNLP`, `isTimeDiscreteKKT_iff_isKKTPoint`, `isKKTPoint_of_isTimeDiscreteKKT`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2411_12974

section TimeDiscreteVariationalSection

/-! ### 1. Time-Discrete Variational Problem -/

/-- Time-discrete data mismatch `(1 / 2) * ∫_{W.domain} (ρ - ρ_v)^2`. -/
noncomputable def discreteDataMismatch (W : WalkableDomain) (ρ ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ℝ := (1 / 2 : ℝ) * (∫ x in W.domain, (ρ x - ρ_v x) ^ 2)

/-- Definitional equation for `discreteDataMismatch`. -/
theorem discreteDataMismatch_def (W : WalkableDomain) (ρ ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discreteDataMismatch W ρ ρ_v = (1 / 2 : ℝ) * (∫ x in W.domain, (ρ x - ρ_v x) ^ 2) := rfl

/-- Evaluation lemma for `discreteDataMismatch`. -/
@[simp, grind =] theorem discreteDataMismatch_apply (W : WalkableDomain)
    (ρ ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) : discreteDataMismatch W ρ ρ_v =
      (1 / 2 : ℝ) * (∫ x in W.domain, (ρ x - ρ_v x) ^ 2) := rfl

/-- Nonnegativity of `discreteDataMismatch`. -/
theorem discreteDataMismatch_nonneg (W : WalkableDomain) (ρ ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ discreteDataMismatch W ρ ρ_v :=
  mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Time-discrete Tikhonov regularization `(ξ / 2) * ∫_{W.domain} (E - ε_ref)^2`. -/
noncomputable def discreteTikhonovReg (W : WalkableDomain) (ξ : ℝ)
    (E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ := (ξ / 2) * (∫ x in W.domain, (E x - ε_ref x) ^ 2)

/-- Definitional equation for `discreteTikhonovReg`. -/
theorem discreteTikhonovReg_def (W : WalkableDomain) (ξ : ℝ)
    (E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : discreteTikhonovReg W ξ E ε_ref =
      (ξ / 2) * (∫ x in W.domain, (E x - ε_ref x) ^ 2) := rfl

/-- Evaluation lemma for `discreteTikhonovReg`. -/
@[simp, grind =] theorem discreteTikhonovReg_apply (W : WalkableDomain) (ξ : ℝ)
    (E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : discreteTikhonovReg W ξ E ε_ref =
      (ξ / 2) * (∫ x in W.domain, (E x - ε_ref x) ^ 2) := rfl

/-- Nonnegativity of `discreteTikhonovReg` for `0 ≤ ξ`. -/
theorem discreteTikhonovReg_nonneg (W : WalkableDomain) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ discreteTikhonovReg W ξ E ε_ref :=
  mul_nonneg (div_nonneg hξ (by norm_num)) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Regularized time-discrete inverse objective `discreteDataMismatch + discreteTikhonovReg`. -/
noncomputable def discreteRegObjective (W : WalkableDomain) (ξ : ℝ)
    (ρ ρ_v E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  discreteDataMismatch W ρ ρ_v + discreteTikhonovReg W ξ E ε_ref

/-- Definitional equation for `discreteRegObjective`. -/
theorem discreteRegObjective_def (W : WalkableDomain) (ξ : ℝ)
    (ρ ρ_v E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : discreteRegObjective W ξ ρ ρ_v E ε_ref =
      discreteDataMismatch W ρ ρ_v + discreteTikhonovReg W ξ E ε_ref := rfl

/-- Evaluation lemma for `discreteRegObjective`. -/
@[simp, grind =] theorem discreteRegObjective_apply (W : WalkableDomain) (ξ : ℝ)
    (ρ ρ_v E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : discreteRegObjective W ξ ρ ρ_v E ε_ref =
      discreteDataMismatch W ρ ρ_v + discreteTikhonovReg W ξ E ε_ref := rfl

/-- Nonnegativity of `discreteRegObjective` for `0 ≤ ξ`. -/
theorem discreteRegObjective_nonneg (W : WalkableDomain) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (ρ ρ_v E ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ discreteRegObjective W ξ ρ ρ_v E ε_ref :=
  add_nonneg (discreteDataMismatch_nonneg W ρ ρ_v) (discreteTikhonovReg_nonneg W hξ E ε_ref)

/-- Constrained minimizer predicate for the time-discrete inverse crowd dynamics problem at step
`n + 1`: `ε_next` belongs to `admissibleControlSet W`, `(f_next, ε_next)` solves the time-discrete
forward equation on `W.domain`, and no other admissible pair achieves a smaller objective. -/
def IsTimeDiscreteMinimizer {N_d : ℕ} (W : WalkableDomain) (dt : ℝ)
    (A : EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (divJ_n f_n : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ) (ξ : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f_next : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε_next : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ε_next ∈ admissibleControlSet W ∧
    (∀ x ∈ W.domain, ∀ i : Fin N_d, f_next x i / dt -
      localDensity (f_n x) * interactionQuadVec (B x) (f_n x) (ε_next x) i =
        discreteForwardRhs dt (A x) (divJ_n x) (f_n x) i) ∧
    ∀ (f' : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ) (ε' : EuclideanSpace ℝ (Fin 2) → ℝ),
      ε' ∈ admissibleControlSet W → (∀ x ∈ W.domain, ∀ i : Fin N_d, f' x i / dt -
        localDensity (f_n x) * interactionQuadVec (B x) (f_n x) (ε' x) i =
          discreteForwardRhs dt (A x) (divJ_n x) (f_n x) i) →
      discreteRegObjective W ξ (fun x ↦ localDensity (f_next x)) ρ_v ε_next ε_ref ≤
        discreteRegObjective W ξ (fun x ↦ localDensity (f' x)) ρ_v ε' ε_ref

/-- Definitional equation for `IsTimeDiscreteMinimizer`. -/
theorem isTimeDiscreteMinimizer_def {N_d : ℕ} (W : WalkableDomain) (dt : ℝ)
    (A : EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (divJ_n f_n : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ) (ξ : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f_next : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ)
    (ε_next : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsTimeDiscreteMinimizer W dt A B divJ_n f_n ξ ρ_v ε_ref f_next ε_next ↔
      ε_next ∈ admissibleControlSet W ∧
        (∀ x ∈ W.domain, ∀ i : Fin N_d, f_next x i / dt -
          localDensity (f_n x) * interactionQuadVec (B x) (f_n x) (ε_next x) i =
            discreteForwardRhs dt (A x) (divJ_n x) (f_n x) i) ∧
        ∀ (f' : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ) (ε' : EuclideanSpace ℝ (Fin 2) → ℝ),
          ε' ∈ admissibleControlSet W → (∀ x ∈ W.domain, ∀ i : Fin N_d, f' x i / dt -
            localDensity (f_n x) * interactionQuadVec (B x) (f_n x) (ε' x) i =
              discreteForwardRhs dt (A x) (divJ_n x) (f_n x) i) →
          discreteRegObjective W ξ (fun x ↦ localDensity (f_next x)) ρ_v ε_next ε_ref ≤
            discreteRegObjective W ξ (fun x ↦ localDensity (f' x)) ρ_v ε' ε_ref := Iff.rfl

/-- Any feasible time-discrete state-control pair attaining zero regularized objective is a global
constrained minimizer when `0 ≤ ξ`. -/
theorem isTimeDiscreteMinimizer_of_objective_eq_zero {N_d : ℕ} (W : WalkableDomain) (dt : ℝ)
    (A : EuclideanSpace ℝ (Fin 2) → Fin N_d → Fin N_d → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Fin N_d → Fin N_d → Fin N_d → ℝ)
    (divJ_n f_n : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f_next : EuclideanSpace ℝ (Fin 2) → Fin N_d → ℝ) (ε_next : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hadm : ε_next ∈ admissibleControlSet W)
    (hstate : ∀ x ∈ W.domain, ∀ i : Fin N_d,
      f_next x i / dt - localDensity (f_n x) * interactionQuadVec (B x) (f_n x) (ε_next x) i =
        discreteForwardRhs dt (A x) (divJ_n x) (f_n x) i)
    (hzero : discreteRegObjective W ξ (fun x ↦ localDensity (f_next x)) ρ_v ε_next ε_ref = 0) :
    IsTimeDiscreteMinimizer W dt A B divJ_n f_n ξ ρ_v ε_ref f_next ε_next :=
  ⟨hadm, hstate, fun _ ε' _ _ ↦ hzero ▸ discreteRegObjective_nonneg W hξ _ ρ_v ε' ε_ref⟩

/-- Non-vacuity witness for `IsTimeDiscreteMinimizer` on `squareChamberDomain` with `N_d = 8`,
positive macroscopic density `1 / 2`, and stress `ε = 1`. -/
theorem exists_isTimeDiscreteMinimizer_eight :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ)
      (B : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ)
      (divJ_n f_n : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f_next : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (ε_next : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsTimeDiscreteMinimizer squareChamberDomain (1 / 2) A B divJ_n f_n (1 / 10)
        ρ_v ε_ref f_next ε_next ∧ (∀ x, localDensity (f_next x) = 1 / 2) := by
  let A : EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ :=
    fun _ h i ↦ envTransition 8 (unitCircleVec (dirAngle 8 h)) i
  let B : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ :=
    fun _ ↦ interactionTransitionTensor 8 (fun _ ↦ 0)
  let divJ_n : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ ↦ 0
  let f_n : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ ↦ 1 / 16
  let ε_next : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let f_next : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ :=
    fun x ↦ discreteForwardStep (1 / 2) (A x) (B x) (divJ_n x) (f_n x) (ε_next x)
  let ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ localDensity (f_next x)
  have hA1 : ∀ x h, (∑ i : Fin 8, A x h i) = 1 :=
    fun _ h ↦ sum_envTransition_eight_eq_one (norm_unitCircleVec _)
  have hB1 : ∀ x h k, (∑ i : Fin 8, B x 1 h k i) = 1 := fun _ h k ↦
    sum_interactionTransitionTensor_eight_eq_one (fun _ ↦ 0) ⟨zero_le_one, le_rfl⟩ h k
      (fun ⟨h12, _⟩ ↦ by norm_num at h12)
  refine ⟨A, B, divJ_n, f_n, ρ_v, ε_next, f_next, ε_next,
    isTimeDiscreteMinimizer_of_objective_eq_zero squareChamberDomain (1 / 2) A B divJ_n f_n
      (by norm_num) ρ_v ε_next f_next ε_next
      (by rw [mem_admissibleControlSet_iff]
          exact ⟨MeasureTheory.aestronglyMeasurable_const,
            MeasureTheory.ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩)
      (fun x _ i ↦ (discreteForwardStep_eq_iff (by norm_num) (A x) (B x) (divJ_n x) (f_n x)
        (f_next x) (ε_next x) i).mp rfl)
      (by rw [discreteRegObjective_def, discreteDataMismatch_def, discreteTikhonovReg_def]
          simp [ρ_v]),
    fun x ↦ by
      rw [(rfl : f_next x = discreteForwardStep (1 / 2) (A x) (B x) (divJ_n x) (f_n x) 1),
        sum_discreteForwardStep_eq (by norm_num) (hA1 x) (hB1 x) (divJ_n x)]
      simp [divJ_n, f_n]; norm_num⟩

end TimeDiscreteVariationalSection

section TimeDiscreteLagrangianAndKKTSection

/-! ### 2. Time-Discrete Lagrangians and KKT Optimality System -/

/-- General inner-product time-discrete Lagrangian functional on a real inner product space `H`. -/
noncomputable def discreteInnerLagrangian {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (J_next R_next dt ρ_n : ℝ) (b : ℝ → H) (g_n F Λ : H) (E : ℝ) : ℝ :=
  J_next + R_next + inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ

/-- Definitional equation for `discreteInnerLagrangian`. -/
theorem discreteInnerLagrangian_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J_next R_next dt ρ_n : ℝ) (b : ℝ → H) (g_n F Λ : H) (E : ℝ) : discreteInnerLagrangian J_next
      R_next dt ρ_n b g_n F Λ E = J_next + R_next + inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ :=
  rfl

/-- Evaluation lemma for `discreteInnerLagrangian`. -/
@[simp, grind =] theorem discreteInnerLagrangian_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (J_next R_next dt ρ_n : ℝ) (b : ℝ → H) (g_n F Λ : H) (E : ℝ) :
    discreteInnerLagrangian J_next R_next dt ρ_n b g_n F Λ E =
      J_next + R_next + inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ := rfl

/-- Set-localized Euclidean dot-product time-discrete Lagrangian functional over a bounded region
`s ⊆ ℝ²`. -/
noncomputable def setDotLagrangian {N_d : ℕ} (s : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ dt ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in s, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
    (ξ / 2) * (∫ x in s, (E - ε_ref x) ^ 2) +
    inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ

/-- Definitional equation for `setDotLagrangian`. -/
theorem setDotLagrangian_def {N_d : ℕ} (s : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ dt ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    setDotLagrangian s ξ dt ρ_n ρ_v ε_ref b g_n F Λ E =
      (1 / 2 : ℝ) * (∫ x in s, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
        (ξ / 2) * (∫ x in s, (E - ε_ref x) ^ 2) +
        inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ := rfl

/-- Evaluation lemma for `setDotLagrangian`. -/
@[simp, grind =] theorem setDotLagrangian_apply {N_d : ℕ} (s : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ dt ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    setDotLagrangian s ξ dt ρ_n ρ_v ε_ref b g_n F Λ E =
      (1 / 2 : ℝ) * (∫ x in s, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
        (ξ / 2) * (∫ x in s, (E - ε_ref x) ^ 2) +
        inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ := rfl

/-- Euclidean dot-product time-discrete Lagrangian functional on `EuclideanSpace ℝ (Fin N_d)`
over a walkable domain `W`. -/
noncomputable def discreteDotLagrangian {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : ℝ :=
  setDotLagrangian W.domain ξ dt ρ_n ρ_v ε_ref b g_n F Λ E

/-- Definitional equation for `discreteDotLagrangian`. -/
theorem discreteDotLagrangian_def {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref
      b g_n F Λ E = (1 / 2 : ℝ) * (∫ x in W.domain,
        (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
      (ξ / 2) * (∫ x in W.domain, (E - ε_ref x) ^ 2) +
      inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ := rfl

/-- Evaluation lemma for `discreteDotLagrangian`. -/
@[simp, grind =] theorem discreteDotLagrangian_apply {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref
      b g_n F Λ E = (1 / 2 : ℝ) * (∫ x in W.domain,
        (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
      (ξ / 2) * (∫ x in W.domain, (E - ε_ref x) ^ 2) +
      inner ℝ ((1 / dt) • F - ρ_n • b E - g_n) Λ := rfl

/-- Relationship between `discreteDotLagrangian` and `discreteInnerLagrangian`. -/
theorem discreteDotLagrangian_eq_discreteInnerLagrangian {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F Λ E = discreteInnerLagrangian
      (discreteDataMismatch W (fun _ ↦ localDensity (F : Fin N_d → ℝ)) ρ_v)
      (discreteTikhonovReg W ξ (fun _ ↦ E) ε_ref) dt ρ_n b g_n F Λ E := rfl

private lemma hasGradientAt_const_add_inner_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (C : ℝ) (v Λ : H) :
    HasGradientAt (fun Λ' : H ↦ C + inner ℝ v Λ') v Λ := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun Λ' : H ↦ (C + inner ℝ v Λ') - (C + inner ℝ v Λ) - inner ℝ v (Λ' - Λ)) = 0 := by
    ext Λ'; rw [inner_sub_right]; simp only [Pi.zero_apply]; ring
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_inner_left_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (w F : H) :
    HasGradientAt (fun F' : H ↦ inner ℝ F' w) w F := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun F' : H ↦ inner ℝ F' w - inner ℝ F w - inner ℝ w (F' - F)) = 0 := by
    ext F'; rw [inner_sub_right, real_inner_comm w F', real_inner_comm w F]
    simp only [Pi.zero_apply]; ring
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_comp_scalar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q : ℝ → ℝ} {q' : ℝ}
    {g : H → ℝ} {g' F : H} (hq : HasDerivAt q q' (g F)) (hg : HasGradientAt g g' F) :
    HasGradientAt (fun F' ↦ q (g F')) (q' • g') F := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hq.hasFDerivAt.comp F hg).congr_fderiv ?_; ext v; simp [mul_comm]

private lemma memLp_two_integrable_and_sq {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : Bornology.IsBounded s) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : MeasureTheory.MemLp φ 2 (MeasureTheory.volume.restrict s)) :
    MeasureTheory.IntegrableOn φ s ∧ MeasureTheory.IntegrableOn (fun x ↦ (φ x) ^ 2) s := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s) :=
    ⟨by simpa using hs.measure_lt_top⟩
  exact ⟨hφ.integrable one_le_two,
    (MeasureTheory.memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ⟩

private lemma setIntegral_sq_sub_expand {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {s : Set α} [MeasureTheory.IsFiniteMeasure (μ.restrict s)]
    {φ : α → ℝ} (hφ1 : MeasureTheory.IntegrableOn φ s μ)
    (hφ2 : MeasureTheory.IntegrableOn (fun x ↦ (φ x) ^ 2) s μ) (c : ℝ) :
    (1 / 2 : ℝ) * (∫ x in s, (c - φ x) ^ 2 ∂μ) =
      (1 / 2 : ℝ) * (μ.real s) * c ^ 2 - (∫ x in s, φ x ∂μ) * c +
        (1 / 2 : ℝ) * (∫ x in s, (φ x) ^ 2 ∂μ) := by
  have hs_ne_top : μ s ≠ ⊤ := by
    simpa [MeasureTheory.Measure.restrict_apply_univ] using
      (MeasureTheory.measure_lt_top (μ.restrict s) Set.univ).ne
  have hc2 : MeasureTheory.IntegrableOn (fun _ ↦ c ^ 2) s μ :=
    MeasureTheory.integrableOn_const (hs := hs_ne_top)
  have hc1 : MeasureTheory.IntegrableOn (fun x ↦ 2 * c * φ x) s μ := hφ1.const_mul (2 * c)
  have hsub : MeasureTheory.IntegrableOn (fun x ↦ c ^ 2 - 2 * c * φ x) s μ := hc2.sub hc1
  have hsq : (fun x ↦ (c - φ x) ^ 2) = fun x ↦ (c ^ 2 - 2 * c * φ x) + (φ x) ^ 2 := by
    ext x; ring
  rw [hsq, MeasureTheory.integral_add hsub hφ2, MeasureTheory.integral_sub hc2 hc1,
    MeasureTheory.setIntegral_const, MeasureTheory.integral_const_mul, smul_eq_mul]; ring

private lemma setIntegral_const_sub_eq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {s : Set α} [MeasureTheory.IsFiniteMeasure (μ.restrict s)]
    {φ : α → ℝ} (hφ1 : MeasureTheory.IntegrableOn φ s μ) (c : ℝ) :
    ∫ x in s, (c - φ x) ∂μ = (μ.real s) * c - ∫ x in s, φ x ∂μ := by
  have hs_ne_top : μ s ≠ ⊤ := by
    simpa [MeasureTheory.Measure.restrict_apply_univ] using
      (MeasureTheory.measure_lt_top (μ.restrict s) Set.univ).ne
  rw [MeasureTheory.integral_sub (MeasureTheory.integrableOn_const (hs := hs_ne_top)) hφ1,
    MeasureTheory.setIntegral_const, smul_eq_mul]

/-- Exact partial gradient of `setDotLagrangian s` with respect to the state vector `F` when `s` is
bounded and `ρ_v ∈ L^2(s)`. -/
theorem hasGradientAt_setDotLagrangian_state {N_d : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : Bornology.IsBounded s)
    (ξ dt ρ_n : ℝ) {ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρv : MeasureTheory.MemLp ρ_v 2 (MeasureTheory.volume.restrict s))
    (ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    HasGradientAt (fun F' ↦ setDotLagrangian s ξ dt ρ_n ρ_v ε_ref b g_n F' Λ E)
      ((∫ x in s, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ) F := by
  have ⟨hρv1, hρv2⟩ := memLp_two_integrable_and_sq hs hρv
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s) :=
    ⟨by simpa using hs.measure_lt_top⟩
  set V : ℝ := MeasureTheory.volume.real s; set I1 : ℝ := ∫ x in s, ρ_v x
  set I2 : ℝ := ∫ x in s, (ρ_v x) ^ 2
  set R : ℝ := (ξ / 2) * (∫ x in s, (E - ε_ref x) ^ 2)
  set C0 : ℝ := inner ℝ (ρ_n • b E + g_n) Λ
  let q : ℝ → ℝ := fun c ↦ (1 / 2 : ℝ) * V * c ^ 2 - I1 * c + (1 / 2 : ℝ) * I2
  let dens : EuclideanSpace ℝ (Fin N_d) → ℝ := fun g ↦ localDensity (g : Fin N_d → ℝ)
  have hq : HasDerivAt q (V * dens F - I1) (dens F) :=
    (((hasDerivAt_pow 2 (dens F)).const_mul ((1 / 2 : ℝ) * V)).sub
      ((hasDerivAt_id (dens F)).const_mul I1) |>.add
      (hasDerivAt_const _ ((1 / 2 : ℝ) * I2))).congr_deriv (by ring)
  have hgrad_eq : (V * dens F - I1) •
      (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ + 0 =
      (∫ x in s, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ := by
    rw [add_zero, ← setIntegral_const_sub_eq hρv1 (dens F)]
  rw [← hgrad_eq, hasGradientAt_iff_hasFDerivAt]
  refine ((((hasGradientAt_comp_scalar hq (hasGradientAt_localDensity N_d F)).hasFDerivAt.add
    (hasGradientAt_inner_left_const ((1 / dt) • Λ) F).hasFDerivAt).add
    (hasGradientAt_const (c := R - C0) (x := F)).hasFDerivAt).congr_fderiv
    (by simp only [map_add])).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F' ↦ ?_)
  dsimp only [Pi.add_apply]; rw [setDotLagrangian_apply]
  have hexp := setIntegral_sq_sub_expand hρv1 hρv2 (localDensity (F' : Fin N_d → ℝ))
  have hinner : inner ℝ ((1 / dt) • F' - ρ_n • b E - g_n) Λ = inner ℝ F' ((1 / dt) • Λ) - C0 := by
    rw [sub_sub, inner_sub_left, inner_smul_left, inner_smul_right]; rfl
  dsimp only [q, dens, V, I1, I2, R, C0]; rw [hinner]; linarith

/-- Exact partial derivative of `setDotLagrangian s` with respect to the control `E` when `s` is
bounded and `ε_ref ∈ L^2(s)`. -/
theorem hasDerivAt_setDotLagrangian_control {N_d : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : Bornology.IsBounded s)
    (ξ dt ρ_n : ℝ) (ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict s))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b' : EuclideanSpace ℝ (Fin N_d)} {E : ℝ}
    (hb : HasDerivAt b b' E) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) :
    HasDerivAt (fun E' ↦ setDotLagrangian s ξ dt ρ_n ρ_v ε_ref b g_n F Λ E')
      (ξ * (∫ x in s, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ) E := by
  have ⟨hε1, hε2⟩ := memLp_two_integrable_and_sq hs hεref
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s) :=
    ⟨by simpa using hs.measure_lt_top⟩
  set V : ℝ := MeasureTheory.volume.real s; set I1 : ℝ := ∫ x in s, ε_ref x
  set I2 : ℝ := ∫ x in s, (ε_ref x) ^ 2
  set J0 : ℝ := (1 / 2 : ℝ) * (∫ x in s, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2)
  set C0 : ℝ := inner ℝ ((1 / dt) • F - g_n) Λ
  let r : ℝ → ℝ := fun E' ↦ ξ * ((1 / 2 : ℝ) * V * E' ^ 2 - I1 * E' + (1 / 2 : ℝ) * I2)
  have hr : HasDerivAt r (ξ * (V * E - I1)) E :=
    ((((hasDerivAt_pow 2 E).const_mul ((1 / 2 : ℝ) * V)).sub ((hasDerivAt_id E).const_mul I1) |>.add
      (hasDerivAt_const E ((1 / 2 : ℝ) * I2))).const_mul ξ).congr_deriv (by ring)
  have hb_inner : HasDerivAt (fun E' ↦ inner ℝ (b E') Λ) (inner ℝ b' Λ) E :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N_d)) Λ).hasFDerivAt.comp_hasDerivAt
      E hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun E' ↦ by
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm])).congr_deriv
      (by simp [InnerProductSpace.toDual_apply_apply, real_inner_comm])
  have hterm : HasDerivAt (fun E' ↦ setDotLagrangian s ξ dt ρ_n ρ_v ε_ref b g_n F Λ E')
      (0 + ξ * (V * E - I1) + (0 - ρ_n * inner ℝ b' Λ)) E :=
    (((hasDerivAt_const E J0).add hr).add
      ((hasDerivAt_const E C0).sub (hb_inner.const_mul ρ_n))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun E' ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]; rw [setDotLagrangian_apply]
        have hexp := setIntegral_sq_sub_expand hε1 hε2 E'
        have hinner : inner ℝ ((1 / dt) • F - ρ_n • b E' - g_n) Λ =
            C0 - ρ_n * inner ℝ (b E') Λ := by
          rw [show (1 / dt) • F - ρ_n • b E' - g_n = ((1 / dt) • F - g_n) - ρ_n • b E' by abel,
            inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
        have hreg : (ξ / 2) * (∫ x in s, (E' - ε_ref x) ^ 2) = r E' := by
          rw [show (ξ / 2) * (∫ x in s, (E' - ε_ref x) ^ 2) =
            ξ * ((1 / 2 : ℝ) * (∫ x in s, (E' - ε_ref x) ^ 2)) from by ring, hexp]
        rw [hreg, hinner])
  refine hterm.congr_deriv ?_; rw [← setIntegral_const_sub_eq hε1 E]; ring

/-- Exact partial gradient of `discreteDotLagrangian` with respect to `Λ`. -/
theorem hasGradientAt_discreteDotLagrangian_mul {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    HasGradientAt (fun Λ' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F Λ' E)
      ((1 / dt) • F - ρ_n • b E - g_n) Λ := by
  simp only [discreteDotLagrangian_apply]
  exact hasGradientAt_const_add_inner_right
    ((1 / 2 : ℝ) * (∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
      (ξ / 2) * (∫ x in W.domain, (E - ε_ref x) ^ 2)) ((1 / dt) • F - ρ_n • b E - g_n) Λ

/-- Exact partial gradient of `discreteDotLagrangian` with respect to `F` for `ρ_v ∈ L^2`. -/
theorem hasGradientAt_discreteDotLagrangian_state {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) {ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρv : MeasureTheory.MemLp ρ_v 2 (MeasureTheory.volume.restrict W.domain))
    (ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    HasGradientAt (fun F' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F' Λ E)
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ) F :=
  hasGradientAt_setDotLagrangian_state W.domain W.bounded ξ dt ρ_n hρv ε_ref b g_n F Λ E

/-- Exact partial derivative of `discreteDotLagrangian` with respect to `E` for `ε_ref ∈ L^2`. -/
theorem hasDerivAt_discreteDotLagrangian_control {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) (ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict W.domain))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b' : EuclideanSpace ℝ (Fin N_d)} {E : ℝ}
    (hb : HasDerivAt b b' E) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) :
    HasDerivAt (fun E' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F Λ E')
      (ξ * (∫ x in W.domain, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ) E :=
  hasDerivAt_setDotLagrangian_control W.domain W.bounded ξ dt ρ_n ρ_v hεref hb g_n F Λ

/-- Coupled time-discrete Karush–Kuhn–Tucker (KKT) optimality system consisting of the state
equation, the adjoint equation, and the control optimality condition. -/
def IsTimeDiscreteKKT {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (b' g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : Prop :=
  ((1 / dt) • F - ρ_n • b E - g_n = 0) ∧
    ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
      (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ = 0) ∧
    (ξ * (∫ x in W.domain, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ = 0)

/-- Definitional equation for `IsTimeDiscreteKKT`. -/
theorem isTimeDiscreteKKT_def {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (b' g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b' g_n F Λ E =
      (((1 / dt) • F - ρ_n • b E - g_n = 0) ∧
        ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
          (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ = 0) ∧
        (ξ * (∫ x in W.domain, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ = 0)) := rfl

/-- Characterization lemma for `IsTimeDiscreteKKT`. -/
@[simp, grind =] theorem isTimeDiscreteKKT_iff {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (b' g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b' g_n F Λ E ↔
      ((1 / dt) • F - ρ_n • b E - g_n = 0) ∧
        ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
          (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ = 0) ∧
        (ξ * (∫ x in W.domain, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ = 0) := Iff.rfl

/-- Equivalence between `IsTimeDiscreteKKT` and stationarity of `discreteDotLagrangian`. -/
theorem isTimeDiscreteKKT_iff_stationarity {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    {ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρv : MeasureTheory.MemLp ρ_v 2 (MeasureTheory.volume.restrict W.domain))
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict W.domain))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b' : EuclideanSpace ℝ (Fin N_d)} {E : ℝ}
    (hb : HasDerivAt b b' E) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) :
    IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b' g_n F Λ E ↔
      gradient (fun Λ' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F Λ' E) Λ = 0 ∧
        gradient (fun F' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F' Λ E) F = 0 ∧
        deriv (fun E' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F Λ E') E = 0 := by
  rw [(hasGradientAt_discreteDotLagrangian_mul W ξ dt ρ_n ρ_v ε_ref b g_n F Λ E).gradient,
    (hasGradientAt_discreteDotLagrangian_state W ξ dt ρ_n hρv ε_ref b g_n F Λ E).gradient,
    (hasDerivAt_discreteDotLagrangian_control W ξ dt ρ_n ρ_v hεref hb g_n F Λ).deriv,
    isTimeDiscreteKKT_iff]

/-- In the unregularized problem (`ξ = 0`, `ρ_n ≠ 0`), control optimality reduces to
orthogonality `inner ℝ b' Λ = 0`. -/
theorem isTimeDiscreteKKT_unregularized_iff_orthogonal {N_d : ℕ} (W : WalkableDomain)
    (dt : ℝ) {ρ_n : ℝ} (hρ : ρ_n ≠ 0) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (b' g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    IsTimeDiscreteKKT W 0 dt ρ_n ρ_v ε_ref b b' g_n F Λ E ↔
      ((1 / dt) • F - ρ_n • b E - g_n = 0) ∧
        ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
          (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ = 0) ∧
        inner ℝ b' Λ = 0 := by rw [isTimeDiscreteKKT_iff]; simp [hρ]

/-- Every component `Λ i` of a time-discrete KKT adjoint vector equals
`-dt * ∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)` whenever `dt ≠ 0`. -/
theorem adjoint_components_eq_of_isTimeDiscreteKKT {N_d : ℕ} (W : WalkableDomain)
    (ξ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (b' g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ)
    (hkkt : IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b' g_n F Λ E) (i : Fin N_d) :
    Λ i = -dt * ∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x) := by
  have hadj := congr_arg (fun v : EuclideanSpace ℝ (Fin N_d) ↦ v i) hkkt.2.1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one, PiLp.zero_apply] at hadj
  field_simp [hdt] at hadj ⊢; linarith

/-- Finite-dimensional nonlinear program on `EuclideanSpace ℝ (Fin (N_d + 1))` encoding the
time-discrete inverse crowd dynamics problem at a single spatial point. -/
noncomputable def timeDiscreteNLP {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n : EuclideanSpace ℝ (Fin N_d)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin (N_d + 1))) (Fin N_d) (Fin 0) where
  obj z := (1 / 2 : ℝ) * (∫ x in W.domain,
      (localDensity (fun i : Fin N_d ↦ z (Fin.castSucc i)) - ρ_v x) ^ 2) +
    (ξ / 2) * (∫ x in W.domain, (z (Fin.last N_d) - ε_ref x) ^ 2)
  eqCon i z := z (Fin.castSucc i) / dt - ρ_n * b (z (Fin.last N_d)) i - g_n i
  ineqCon j _ := Fin.elim0 j

/-- Definitional equation for `timeDiscreteNLP`. -/
theorem timeDiscreteNLP_def {N_d : ℕ} (W : WalkableDomain) (ξ dt ρ_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n : EuclideanSpace ℝ (Fin N_d)) :
    timeDiscreteNLP W ξ dt ρ_n ρ_v ε_ref b g_n =
      { obj := fun z ↦ (1 / 2 : ℝ) * (∫ x in W.domain,
            (localDensity (fun i : Fin N_d ↦ z (Fin.castSucc i)) - ρ_v x) ^ 2) +
          (ξ / 2) * (∫ x in W.domain, (z (Fin.last N_d) - ε_ref x) ^ 2)
        eqCon := fun i z ↦ z (Fin.castSucc i) / dt - ρ_n * b (z (Fin.last N_d)) i - g_n i
        ineqCon := fun j _ ↦ Fin.elim0 j } := rfl

private lemma piLp_sum_apply {ι κ : Type*} [Fintype ι] (f : ι → EuclideanSpace ℝ κ) (k : κ) :
    (∑ i : ι, f i) k = ∑ i : ι, f i k := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hasGradientAt_snoc_split {N_d : ℕ}
    {f1 : EuclideanSpace ℝ (Fin N_d) → ℝ} {f2 : ℝ → ℝ}
    {gF F : EuclideanSpace ℝ (Fin N_d)} {gE E : ℝ}
    (hf1 : HasGradientAt f1 gF F) (hf2 : HasDerivAt f2 gE E) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin (N_d + 1)) ↦
        f1 (WithLp.toLp 2 (fun i : Fin N_d ↦ z (Fin.castSucc i))) + f2 (z (Fin.last N_d)))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) gF gE))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)) := by
  let L1 : EuclideanSpace ℝ (Fin (N_d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N_d) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin N_d ↦ z (Fin.castSucc i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_toLp 2 _ |>.comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castSucc i)) }
  let L2 : EuclideanSpace ℝ (Fin (N_d + 1)) →L[ℝ] ℝ :=
    { toFun := fun z ↦ z (Fin.last N_d), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 _ (Fin.last N_d) }
  let z0 : EuclideanSpace ℝ (Fin (N_d + 1)) := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)
  have hL1z0 : L1 z0 = F := by
    ext i; change (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)) (Fin.castSucc i) = F i; simp
  have hL2z0 : L2 z0 = E := by
    change (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)) (Fin.last N_d) = E; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hL1z0 ▸ hf1.hasFDerivAt).comp z0 L1.hasFDerivAt).add
    ((hL2z0 ▸ hf2.hasFDerivAt).comp z0 L2.hasFDerivAt)).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, star_trivial, smul_eq_mul]
  have hL1v : ∀ i : Fin N_d, (L1 v) i = v (Fin.castSucc i) := fun _ ↦ rfl
  have hL2v : L2 v = v (Fin.last N_d) := rfl
  simp only [hL1v, hL2v, mul_comm]

/-- Exact equivalence between `IsTimeDiscreteKKT` and `Optimization.NonlinearProgram.IsKKTPoint`
for `timeDiscreteNLP` on `EuclideanSpace ℝ (Fin (N_d + 1))` with equality multiplier `-Λ`. -/
theorem isTimeDiscreteKKT_iff_isKKTPoint {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) {ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρv : MeasureTheory.MemLp ρ_v 2 (MeasureTheory.volume.restrict W.domain))
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict W.domain))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b' : EuclideanSpace ℝ (Fin N_d)} {E : ℝ}
    (hb : HasDerivAt b b' E) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) :
    IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b' g_n F Λ E ↔
      (timeDiscreteNLP W ξ dt ρ_n ρ_v ε_ref b g_n).IsKKTPoint
        (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)) (fun i ↦ -Λ i) (fun _ ↦ 0) := by
  set P := timeDiscreteNLP W ξ dt ρ_n ρ_v ε_ref b g_n
  set z0 : EuclideanSpace ℝ (Fin (N_d + 1)) := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)
  have hobj : HasGradientAt P.obj (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)))
      (ξ * ∫ x in W.domain, (E - ε_ref x)))) z0 := by
    have hF1 : HasGradientAt
        (fun F' : EuclideanSpace ℝ (Fin N_d) ↦
          (1 / 2 : ℝ) * (∫ x in W.domain, (localDensity (F' : Fin N_d → ℝ) - ρ_v x) ^ 2))
        ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
          (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ))) F := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (((hasGradientAt_discreteDotLagrangian_state W ξ dt ρ_n hρv ε_ref b g_n F 0 E
        ).hasFDerivAt.add (hasGradientAt_const
          (c := -((ξ / 2) * (∫ x in W.domain, (E - ε_ref x) ^ 2))) (x := F)).hasFDerivAt
        ).congr_fderiv (by simp only [← map_add, smul_zero, add_zero])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun F' ↦ by
          dsimp only [Pi.add_apply]; rw [discreteDotLagrangian_apply]
          simp only [inner_zero_right, add_zero]; ring)
    have hE2 : HasDerivAt (fun E' : ℝ ↦ (ξ / 2) * (∫ x in W.domain, (E' - ε_ref x) ^ 2))
        (ξ * ∫ x in W.domain, (E - ε_ref x)) E := by
      refine (((hasDerivAt_discreteDotLagrangian_control W ξ dt ρ_n ρ_v hεref hb g_n F 0
        ).sub_const ((1 / 2 : ℝ) *
          (∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2))).congr_deriv
        (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun E' ↦ by
          dsimp only [Pi.sub_apply]; rw [discreteDotLagrangian_apply]
          simp only [inner_zero_right, add_zero]; ring)
    exact hasGradientAt_snoc_split hF1 hE2
  have heqCon : ∀ i : Fin N_d, HasGradientAt (P.eqCon i)
      (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (EuclideanSpace.single i (1 / dt) : EuclideanSpace ℝ (Fin N_d)) (-ρ_n * b' i))) z0 := by
    intro i
    have hf1 : HasGradientAt (fun F' : EuclideanSpace ℝ (Fin N_d) ↦ F' i / dt)
        (EuclideanSpace.single i (1 / dt) : EuclideanSpace ℝ (Fin N_d)) F := by
      rw [hasGradientAt_iff_isLittleO]
      have hzero : (fun F' : EuclideanSpace ℝ (Fin N_d) ↦ F' i / dt - F i / dt -
          inner ℝ (EuclideanSpace.single i (1 / dt) : EuclideanSpace ℝ (Fin N_d)) (F' - F)) =
          0 := by
        ext F'; rw [EuclideanSpace.inner_single_left]
        simp only [Pi.zero_apply, PiLp.sub_apply, starRingEnd_apply, star_trivial]; ring
      rw [hzero]; exact Asymptotics.isLittleO_zero _ _
    have hbi := (PiLp.proj 2 (fun _ : Fin N_d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt E hb
    refine (hasGradientAt_snoc_split hf1
      ((hbi.const_mul (-ρ_n)).sub_const (g_n i))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [P, timeDiscreteNLP, Function.comp_apply, PiLp.proj_apply]; ring)
  rw [P.isKKTPoint_iff_gradient, P.isFeasible_iff, hobj.gradient]
  simp_rw [fun i ↦ (heqCon i).gradient]
  have hineq : ∀ j : Fin 0, 0 ≤ P.ineqCon j z0 := fun j ↦ Fin.elim0 j
  have hineq0 : ∀ j : Fin 0, (0 : ℝ) * P.ineqCon j z0 = 0 := fun j ↦ Fin.elim0 j
  simp only [hineq, hineq0, zero_smul, Finset.sum_const_zero, sub_zero]
  have hfeas : (∀ i : Fin N_d, P.eqCon i z0 = 0) ↔ ((1 / dt) • F - ρ_n • b E - g_n = 0) := by
    rw [PiLp.ext_iff]
    exact forall_congr' fun i ↦ by simp [P, timeDiscreteNLP, z0, div_eq_inv_mul]
  set G : EuclideanSpace ℝ (Fin (N_d + 1)) :=
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (fun _ : Fin N_d ↦ (1 : ℝ))) (ξ * ∫ x in W.domain, (E - ε_ref x))) -
    ∑ i : Fin N_d, (-Λ i) • WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (EuclideanSpace.single i (1 / dt) : EuclideanSpace ℝ (Fin N_d)) (-ρ_n * b' i))
  have hsum_eq : (∑ x : Fin N_d, -Λ x * (-ρ_n * b' x)) = ρ_n * ∑ x : Fin N_d, Λ x * b' x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hlast_eq : G (Fin.last N_d) =
      ξ * (∫ x in W.domain, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ := by
    dsimp only [G]; simp only [PiLp.sub_apply]; rw [piLp_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.snoc_last]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial]; linarith
  have hcast_eq : ∀ i : Fin N_d, G (Fin.castSucc i) =
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ) i := by
    intro i; dsimp only [G]; simp only [PiLp.sub_apply]; rw [piLp_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Pi.smul_apply,
      PiLp.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      PiLp.add_apply, mul_one]; ring
  have hzero_eq : (∀ i : Fin N_d,
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ) i = 0) ↔
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ = 0) := by
    rw [PiLp.ext_iff]; simp only [PiLp.zero_apply]
  have hstat : (G = 0) ↔
      ((∫ x in W.domain, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ = 0) ∧
      (ξ * (∫ x in W.domain, (E - ε_ref x)) - ρ_n * inner ℝ b' Λ = 0) := by
    rw [PiLp.ext_iff, Fin.forall_iff_castSucc]
    simp_rw [PiLp.zero_apply, hlast_eq, hcast_eq, hzero_eq]; tauto
  rw [isTimeDiscreteKKT_iff, hfeas, hstat]; tauto

/-- Any solution of `IsTimeDiscreteKKT` yields an `Optimization.NonlinearProgram.IsKKTPoint`
for `timeDiscreteNLP` on `EuclideanSpace ℝ (Fin (N_d + 1))` with equality multiplier `-Λ`. -/
theorem isKKTPoint_of_isTimeDiscreteKKT {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) {ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρv : MeasureTheory.MemLp ρ_v 2 (MeasureTheory.volume.restrict W.domain))
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict W.domain))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b' : EuclideanSpace ℝ (Fin N_d)} {E : ℝ}
    (hb : HasDerivAt b b' E) (g_n F Λ : EuclideanSpace ℝ (Fin N_d))
    (hkkt : IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b' g_n F Λ E) :
    (timeDiscreteNLP W ξ dt ρ_n ρ_v ε_ref b g_n).IsKKTPoint
      (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)) (fun i ↦ -Λ i) (fun _ ↦ 0) :=
  (isTimeDiscreteKKT_iff_isKKTPoint W ξ dt ρ_n hρv hεref hb g_n F Λ).mp hkkt

end TimeDiscreteLagrangianAndKKTSection

end Papers.arxiv_2411_12974
