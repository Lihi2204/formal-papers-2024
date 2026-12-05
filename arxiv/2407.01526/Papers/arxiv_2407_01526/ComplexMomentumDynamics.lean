module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lorraine, "Scalable Nested
   Optimization for Deep Learning", arXiv:2407.01526 (v1), https://arxiv.org/abs/2407.01526.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.OstrowskiStability
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2407_01526.NestedOptimization

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Complex Momentum Update Operators, Polar & Cartesian Dynamics, and Local Linear Convergence

Formalizes the algorithmic and dynamical foundations of Chapter 4 (*Complex Momentum for
Optimization in Games*) of Jonathan Lorraine, *Scalable Nested Optimization for Deep Learning*
(`arXiv:2407.01526v1`), under standard Lean axioms.

## Main declarations

- Update operators and iterates: `simComplexMomStep`, `simComplexMomIter`, `altComplexMomStep`,
  `altComplexMomIter`, `aggMoStep`, `recurrentMomStep`, `simExpandedStep`, `extragradientStep`,
  `optimisticGradStep`.
- Specializations and decompositions: `simComplexMomIter_snd_eq_heavyBallIter`,
  `recurrentMomIter_two_buffer_eq_simComplexMomIter`, `simComplexMomIter_buffer_closed_form`,
  `simComplexMomIter_buffer_re_polar`, `simComplexMomIter_buffer_im_polar`,
  `complex_momentum_cartesian_buffer`, `complex_momentum_cartesian_parameters`,
  `simExpandedIter_eq_simComplexMomIter`.
- Augmented state-space operator, Jacobian, and convergence (`cm_thm:theorem`): `augStatePack`,
  `augStateEquiv`, `augFixedPointOp`, `augDynamicsMatrix`, `hasFDerivAt_augFixedPointOp`,
  `complex_momentum_quadratic_global_linear_convergence`,
  `complex_momentum_local_linear_convergence`, `simComplexMomIter_local_linear_convergence`.

## Source correspondence & errata

Anchored to `latex/complexMomentum/{main.tex,appendix.tex}`
(`arXiv:2407.01526v1`), `main.tex` lines 392–762 (`cm_eq:simul_update`, `cm_eq:alt_update`,
`cm_eq:polar_complex_update`, `cm_eq:fixed_point_operator`, `cm_thm:theorem`) and `appendix.tex`
lines 152–423, 838–996, 1258–1266. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2407_01526

open Filter
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Simultaneous & Alternating Complex Momentum and Momentum Variants -/

section SimAndAltMomentum

variable {ι ιA ιB : Type*}

/-- One simultaneous complex momentum step (`SimCM`): `μ' = β μ - g(ω)`, `ω' = ω + Re(α μ')`. -/
noncomputable def simComplexMomStep (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ)
    (state : (ι → ℂ) × EuclideanSpace ℝ ι) : (ι → ℂ) × EuclideanSpace ℝ ι :=
  let μ' : ι → ℂ := fun k ↦ β * state.1 k - ((g state.2).ofLp k : ℂ)
  (μ', WithLp.toLp 2 fun k ↦ state.2.ofLp k + (α * μ' k).re)

theorem simComplexMomStep_def (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ)
    (s : (ι → ℂ) × EuclideanSpace ℝ ι) : simComplexMomStep g α β s =
      (fun k ↦ β * s.1 k - ((g s.2).ofLp k : ℂ),
        WithLp.toLp 2 fun k ↦ s.2.ofLp k + (α * (β * s.1 k - ((g s.2).ofLp k : ℂ))).re) := rfl

@[simp, grind =] theorem simComplexMomStep_fst (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (α β : ℂ) (s : (ι → ℂ) × EuclideanSpace ℝ ι) (k : ι) :
    (simComplexMomStep g α β s).1 k = β * s.1 k - ((g s.2).ofLp k : ℂ) := rfl

@[simp, grind =] theorem simComplexMomStep_snd_ofLp (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (α β : ℂ) (s : (ι → ℂ) × EuclideanSpace ℝ ι) (k : ι) : ((simComplexMomStep g α β s).2).ofLp k =
      s.2.ofLp k + (α * (β * s.1 k - ((g s.2).ofLp k : ℂ))).re := rfl

/-- Stationary point invariance of `simComplexMomStep` at zero buffer and vanishing gradient. -/
theorem simComplexMomStep_fixed_of_grad_zero {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ωStar : EuclideanSpace ℝ ι} (hg : g ωStar = 0) (α β : ℂ) :
    simComplexMomStep g α β (0, ωStar) = (0, ωStar) := by ext k <;> simp [simComplexMomStep, hg]

/-- Iterate sequence of simultaneous complex momentum starting from `(μ₀, ω₀)`. -/
noncomputable def simComplexMomIter (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ)
    (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) : (ι → ℂ) × EuclideanSpace ℝ ι :=
  (simComplexMomStep g α β)^[j] (μ₀, ω₀)

@[simp, grind =] theorem simComplexMomIter_zero (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (α β : ℂ) (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι) :
    simComplexMomIter g α β μ₀ ω₀ 0 = (μ₀, ω₀) := rfl

theorem simComplexMomIter_succ (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ)
    (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) : simComplexMomIter g α β μ₀ ω₀ (j + 1) =
      simComplexMomStep g α β (simComplexMomIter g α β μ₀ ω₀ j) :=
  Function.iterate_succ_apply' (simComplexMomStep g α β) j (μ₀, ω₀)

/-- Alternating (Gauss–Seidel) complex momentum step (`AltCM`): updates player `A`, then `B`. -/
noncomputable def altComplexMomStep
    (g_A : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιA)
    (g_B : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιB) (α β : ℂ)
    (s : ((ιA → ℂ) × (ιB → ℂ)) × (EuclideanSpace ℝ ιA × EuclideanSpace ℝ ιB)) :
    ((ιA → ℂ) × (ιB → ℂ)) × (EuclideanSpace ℝ ιA × EuclideanSpace ℝ ιB) :=
  let μ_A' : ιA → ℂ := fun k ↦ β * s.1.1 k - ((g_A s.2.1 s.2.2).ofLp k : ℂ)
  let θ_A' : EuclideanSpace ℝ ιA := WithLp.toLp 2 fun k ↦ s.2.1.ofLp k + (α * μ_A' k).re
  let μ_B' : ιB → ℂ := fun k ↦ β * s.1.2 k - ((g_B θ_A' s.2.2).ofLp k : ℂ)
  ((μ_A', μ_B'), (θ_A', WithLp.toLp 2 fun k ↦ s.2.2.ofLp k + (α * μ_B' k).re))

/-- Iterate sequence of alternating (Gauss–Seidel) complex momentum. -/
noncomputable def altComplexMomIter
    (g_A : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιA)
    (g_B : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιB) (α β : ℂ)
    (μA₀ : ιA → ℂ) (μB₀ : ιB → ℂ) (θA₀ : EuclideanSpace ℝ ιA) (θB₀ : EuclideanSpace ℝ ιB)
    (j : ℕ) : ((ιA → ℂ) × (ιB → ℂ)) × (EuclideanSpace ℝ ιA × EuclideanSpace ℝ ιB) :=
  (altComplexMomStep g_A g_B α β)^[j] ((μA₀, μB₀), (θA₀, θB₀))

@[simp, grind =] theorem altComplexMomIter_zero
    (g_A : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιA)
    (g_B : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιB) (α β : ℂ)
    (μA₀ : ιA → ℂ) (μB₀ : ιB → ℂ) (θA₀ : EuclideanSpace ℝ ιA) (θB₀ : EuclideanSpace ℝ ιB) :
    altComplexMomIter g_A g_B α β μA₀ μB₀ θA₀ θB₀ 0 = ((μA₀, μB₀), (θA₀, θB₀)) := rfl

theorem altComplexMomIter_succ
    (g_A : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιA)
    (g_B : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιB) (α β : ℂ)
    (μA₀ : ιA → ℂ) (μB₀ : ιB → ℂ) (θA₀ : EuclideanSpace ℝ ιA) (θB₀ : EuclideanSpace ℝ ιB)
    (j : ℕ) : altComplexMomIter g_A g_B α β μA₀ μB₀ θA₀ θB₀ (j + 1) =
      altComplexMomStep g_A g_B α β (altComplexMomIter g_A g_B α β μA₀ μB₀ θA₀ θB₀ j) :=
  Function.iterate_succ_apply' (altComplexMomStep g_A g_B α β) j ((μA₀, μB₀), (θA₀, θB₀))

/-- Stationary point invariance of `altComplexMomStep` paired with zero-sum Stackelberg bridge. -/
theorem altComplexMomStep_fixed_and_stackelberg_of_zeroSum_saddle
    {L_out : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → ℝ}
    {wStar : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB} {θAStar : EuclideanSpace ℝ ιA}
    {g_A : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιA}
    {g_B : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιB → EuclideanSpace ℝ ιB}
    (hSaddle : IsSaddlePointOn Set.univ Set.univ L_out θAStar (wStar θAStar))
    (hInner : IsInnerBestResponse (fun a b ↦ -L_out a b) wStar)
    (hgA : g_A θAStar (wStar θAStar) = 0) (hgB : g_B θAStar (wStar θAStar) = 0) (α β : ℂ) :
    IsStackelbergSolution L_out (fun a b ↦ -L_out a b) wStar θAStar ∧
      altComplexMomStep g_A g_B α β ((0, 0), (θAStar, wStar θAStar)) =
        ((0, 0), (θAStar, wStar θAStar)) :=
  ⟨isStackelbergSolution_of_zeroSum_isSaddlePointOn rfl hSaddle hInner,
    by ext k <;> simp [altComplexMomStep, hgA, hgB]⟩

end SimAndAltMomentum

section MomentumVariants

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Aggregated momentum step (`AggMo`) with `K` buffers, decays `βVec`, and step weights `αVec`. -/
def aggMoStep {K : ℕ} (g : E → E) (αVec βVec : Fin K → ℝ) (s : (Fin K → E) × E) : (Fin K → E) × E :=
  let μ' : Fin K → E := fun b ↦ βVec b • s.1 b - g s.2; (μ', s.2 + ∑ b : Fin K, αVec b • μ' b)

/-- Iterate sequence of aggregated momentum (`AggMo`). -/
def aggMoIter {K : ℕ} (g : E → E) (αVec βVec : Fin K → ℝ) (μ₀ : Fin K → E) (ω₀ : E) (j : ℕ) :
    (Fin K → E) × E := (aggMoStep g αVec βVec)^[j] (μ₀, ω₀)

/-- Recurrently linked momentum step with coupling `βMat`, gradient weights `γVec`, and `αVec`. -/
def recurrentMomStep {K : ℕ} (g : E → E) (αVec : Fin K → ℝ) (βMat : Matrix (Fin K) (Fin K) ℝ)
    (γVec : Fin K → ℝ) (s : (Fin K → E) × E) : (Fin K → E) × E :=
  let μ' : Fin K → E := fun b ↦ (∑ l : Fin K, βMat l b • s.1 l) - γVec b • g s.2
  (μ', s.2 + ∑ b : Fin K, αVec b • μ' b)

theorem recurrentMomStep_def {K : ℕ} (g : E → E) (αVec : Fin K → ℝ)
    (βMat : Matrix (Fin K) (Fin K) ℝ) (γVec : Fin K → ℝ) (s : (Fin K → E) × E) :
    recurrentMomStep g αVec βMat γVec s =
      (fun b ↦ (∑ l : Fin K, βMat l b • s.1 l) - γVec b • g s.2,
        s.2 + ∑ b : Fin K, αVec b • ((∑ l : Fin K, βMat l b • s.1 l) - γVec b • g s.2)) := rfl

/-- Iterate sequence of recurrently linked momentum. -/
def recurrentMomIter {K : ℕ} (g : E → E) (αVec : Fin K → ℝ) (βMat : Matrix (Fin K) (Fin K) ℝ)
    (γVec : Fin K → ℝ) (μ₀ : Fin K → E) (ω₀ : E) (j : ℕ) : (Fin K → E) × E :=
  (recurrentMomStep g αVec βMat γVec)^[j] (μ₀, ω₀)

/-- Diagonal cross-buffer coupling `Matrix.diagonal βVec` with unit gradient weights `fun _ ↦ 1`
reduces `recurrentMomStep` identically to `aggMoStep`. -/
theorem recurrentMomStep_diagonal_eq_aggMoStep {K : ℕ} (g : E → E) (αVec βVec : Fin K → ℝ)
    (s : (Fin K → E) × E) :
    recurrentMomStep g αVec (Matrix.diagonal βVec) (fun _ ↦ 1) s = aggMoStep g αVec βVec s := by
  have hbuf : (fun b : Fin K ↦ (∑ l, Matrix.diagonal βVec l b • s.1 l) - (1 : ℝ) • g s.2) =
      fun b ↦ βVec b • s.1 b - g s.2 := funext fun b ↦ by
    rw [Finset.sum_eq_single b (fun l _ hlb ↦ by rw [Matrix.diagonal_apply_ne _ hlb, zero_smul])
      (fun hb ↦ absurd (Finset.mem_univ b) hb), Matrix.diagonal_apply_eq, one_smul]
  exact Prod.ext hbuf (congrArg (s.2 + ·)
    (Finset.sum_congr rfl fun b _ ↦ congrArg (αVec b • ·) (congrFun hbuf b)))

/-- Real-valued expanded complex momentum step (`SimCM - ℝ valued`) on `(Re μ, Im μ, ω)`. -/
noncomputable def simExpandedStep (g : E → E) (α β : ℂ) (s : E × E × E) : E × E × E :=
  (β.re • s.1 - β.im • s.2.1 - g s.2.2, β.re • s.2.1 + β.im • s.1,
    s.2.2 - α.re • g s.2.2 + (α * β).re • s.1 - (α * β).im • s.2.1)

theorem simExpandedStep_def (g : E → E) (α β : ℂ) (s : E × E × E) :
    simExpandedStep g α β s = (β.re • s.1 - β.im • s.2.1 - g s.2.2, β.re • s.2.1 + β.im • s.1,
      s.2.2 - α.re • g s.2.2 + (α * β).re • s.1 - (α * β).im • s.2.1) := rfl

/-- Iterate sequence of real-expanded complex momentum. -/
noncomputable def simExpandedIter (g : E → E) (α β : ℂ) (μRe₀ μIm₀ ω₀ : E) (j : ℕ) : E × E × E :=
  (simExpandedStep g α β)^[j] (μRe₀, μIm₀, ω₀)

/-- Extragradient (`EG`) step `ω' = ω - α • g(ω - αExtr • g(ω))`. -/
def extragradientStep (g : E → E) (α αExtr : ℝ) (ω : E) : E := ω - α • g (ω - αExtr • g ω)

@[simp, grind =] theorem extragradientStep_fixed_of_grad_zero {g : E → E} {ωStar : E}
    (hg : g ωStar = 0) (α αExtr : ℝ) : extragradientStep g α αExtr ωStar = ωStar := by
  simp [extragradientStep, hg]

/-- Iterate sequence of extragradient (`EG`). -/
def extragradientIter (g : E → E) (α αExtr : ℝ) (ω₀ : E) (j : ℕ) : E :=
  (extragradientStep g α αExtr)^[j] ω₀

/-- Optimistic gradient (`OG`) step updating `(ω_j, ω_{j-1})` via `2 * α` and `αExtr`. -/
def optimisticGradStep (g : E → E) (α αExtr : ℝ) (s : E × E) : E × E :=
  (s.1 - (2 * α) • g s.1 + αExtr • g s.2, s.1)

@[simp, grind =] theorem optimisticGradStep_fixed_of_grad_zero {g : E → E} {ωStar : E}
    (hg : g ωStar = 0) (α αExtr : ℝ) :
    optimisticGradStep g α αExtr (ωStar, ωStar) = (ωStar, ωStar) := by simp [optimisticGradStep, hg]

/-- Iterate sequence of optimistic gradient (`OG`), returning `ω_j`. -/
def optimisticGradIter (g : E → E) (α αExtr : ℝ) (ω₀ ωNeg1 : E) (j : ℕ) : E :=
  ((optimisticGradStep g α αExtr)^[j] (ω₀, ωNeg1)).1

/-- Two-step optimistic gradient recurrence `ω_{j+2} = ω_{j+1} - 2α g(ω_{j+1}) + αExtr g(ω_j)`. -/
theorem optimisticGradIter_succ_succ (g : E → E) (α αExtr : ℝ) (ω₀ ωNeg1 : E) (j : ℕ) :
    optimisticGradIter g α αExtr ω₀ ωNeg1 (j + 2) =
      optimisticGradIter g α αExtr ω₀ ωNeg1 (j + 1) -
        (2 * α) • g (optimisticGradIter g α αExtr ω₀ ωNeg1 (j + 1)) +
        αExtr • g (optimisticGradIter g α αExtr ω₀ ωNeg1 j) := by
  simp only [optimisticGradIter, Function.iterate_succ_apply', optimisticGradStep]

end MomentumVariants

/-! ### 2. Heavy-Ball, 2-Buffer Recurrent, Polar, and Cartesian Decompositions -/

section SpecializationsAndDecompositions

variable {ι : Type*} (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

private theorem simComplexMomIter_real_eq_heavyBallPair {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (ω₀ ωNeg1 : EuclideanSpace ℝ ι) (j : ℕ) :
    let p := Optimization.heavyBallPair g α β ω₀ ωNeg1 j
    simComplexMomIter g (α : ℂ) (β : ℂ) (fun k ↦ (((ω₀.ofLp k - ωNeg1.ofLp k) / α : ℝ) : ℂ)) ω₀ j =
      (fun k ↦ (((p.1.ofLp k - p.2.ofLp k) / α : ℝ) : ℂ), p.1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only at ih ⊢; rw [simComplexMomIter_succ, ih, Optimization.heavyBallPair_succ]
    set p := Optimization.heavyBallPair g α β ω₀ ωNeg1 j
    refine Prod.ext (funext fun k ↦ ?_) (by
      ext k; simp only [simComplexMomStep_snd_ofLp, Optimization.heavyBallStep_fst, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; norm_cast; field_simp [hα]; ring)
    simp only [simComplexMomStep_fst, Optimization.heavyBallStep_snd,
      Optimization.heavyBallStep_fst, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    norm_cast; field_simp [hα]; ring

/-- **Polyak Heavy-Ball and Gidel Negative-Momentum Specialization**: when `α : ℝ` (`α ≠ 0`) and
`β : ℝ` are real, initializing `μ₀ k = (ω₀ k - ω_{-1} k) / α` makes `(simComplexMomIter ... j).2`
equal to `Optimization.heavyBallIter g α β ω₀ ωNeg1 j`. -/
theorem simComplexMomIter_snd_eq_heavyBallIter {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (ω₀ ωNeg1 : EuclideanSpace ℝ ι) (j : ℕ) :
    (simComplexMomIter g (α : ℂ) (β : ℂ)
      (fun k ↦ (((ω₀.ofLp k - ωNeg1.ofLp k) / α : ℝ) : ℂ)) ω₀ j).2 =
      Optimization.heavyBallIter g α β ω₀ ωNeg1 j := by
  rw [simComplexMomIter_real_eq_heavyBallPair g hα β ω₀ ωNeg1 j, Optimization.heavyBallPair_fst]

/-- Two-step heavy-ball / negative-momentum recurrence satisfied by `simComplexMomIter` under real
parameters `α ≠ 0` and `β`. -/
theorem simComplexMomIter_real_two_step_recurrence {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (ω₀ ωNeg1 : EuclideanSpace ℝ ι) (j : ℕ) :
    let μ₀ : ι → ℂ := fun k ↦ (((ω₀.ofLp k - ωNeg1.ofLp k) / α : ℝ) : ℂ)
    (simComplexMomIter g (α : ℂ) (β : ℂ) μ₀ ω₀ (j + 2)).2 =
      (simComplexMomIter g (α : ℂ) (β : ℂ) μ₀ ω₀ (j + 1)).2 -
        α • g (simComplexMomIter g (α : ℂ) (β : ℂ) μ₀ ω₀ (j + 1)).2 +
        β • ((simComplexMomIter g (α : ℂ) (β : ℂ) μ₀ ω₀ (j + 1)).2 -
          (simComplexMomIter g (α : ℂ) (β : ℂ) μ₀ ω₀ j).2) := by
  dsimp only; simp only [simComplexMomIter_snd_eq_heavyBallIter g hα β ω₀ ωNeg1,
    Optimization.heavyBallIter_succ_succ]

/-- **2-Buffer Recurrently Linked Specialization**: 2-buffer recurrent momentum with coupling matrix
`![![β.re, β.im], ![-β.im, β.re]]`, gradient entering buffer `0` (`![1, 0]`), and output weights
`![α.re, -α.im]` produces the exact same iterates as `simComplexMomIter`. -/
theorem recurrentMomIter_two_buffer_eq_simComplexMomIter (α β : ℂ) (μ₀ : ι → ℂ)
    (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) :
    let βMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![β.re, β.im], ![-β.im, β.re]]
    let μInit : Fin 2 → EuclideanSpace ℝ ι :=
      ![WithLp.toLp 2 fun k ↦ (μ₀ k).re, WithLp.toLp 2 fun k ↦ (μ₀ k).im]
    let recState := recurrentMomIter g ![α.re, -α.im] βMat ![1, 0] μInit ω₀ j
    let cmState := simComplexMomIter g α β μ₀ ω₀ j
    recState.1 0 = WithLp.toLp 2 (fun k ↦ (cmState.1 k).re) ∧
      recState.1 1 = WithLp.toLp 2 (fun k ↦ (cmState.1 k).im) ∧ recState.2 = cmState.2 := by
  dsimp only
  set βMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![β.re, β.im], ![-β.im, β.re]]
  set μInit : Fin 2 → EuclideanSpace ℝ ι :=
    ![WithLp.toLp 2 fun k ↦ (μ₀ k).re, WithLp.toLp 2 fun k ↦ (μ₀ k).im]
  have hβ : βMat 0 0 = β.re ∧ βMat 1 0 = -β.im ∧ βMat 0 1 = β.im ∧ βMat 1 1 = β.re :=
    ⟨rfl, rfl, rfl, rfl⟩
  induction j with
  | zero => refine ⟨?_, ?_, rfl⟩ <;> simp [recurrentMomIter, μInit]
  | succ j ih =>
    obtain ⟨ih0, ih1, ihω⟩ := ih
    simp only [recurrentMomIter, Function.iterate_succ_apply'] at ih0 ih1 ihω ⊢
    set rs := (recurrentMomStep g ![α.re, -α.im] βMat ![1, 0])^[j] (μInit, ω₀)
    set cs := simComplexMomIter g α β μ₀ ω₀ j
    have hb0 : (recurrentMomStep g ![α.re, -α.im] βMat ![1, 0] rs).1 0 =
        WithLp.toLp 2 (fun k ↦ ((simComplexMomStep g α β cs).1 k).re) := by
      ext k; simp only [recurrentMomStep_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hβ.1, hβ.2.1, ih0, ih1, ihω,
        simComplexMomStep_fst, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re]; ring
    have hb1 : (recurrentMomStep g ![α.re, -α.im] βMat ![1, 0] rs).1 1 =
        WithLp.toLp 2 (fun k ↦ ((simComplexMomStep g α β cs).1 k).im) := by
      ext k; simp only [recurrentMomStep_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hβ.2.2.1, hβ.2.2.2, ih0, ih1, ihω,
        simComplexMomStep_fst, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Complex.sub_im, Complex.mul_im, Complex.ofReal_im]; ring
    refine ⟨simComplexMomIter_succ g α β μ₀ ω₀ j ▸ hb0,
      simComplexMomIter_succ g α β μ₀ ω₀ j ▸ hb1, ?_⟩
    rw [simComplexMomIter_succ]; ext k
    have h_sum : (recurrentMomStep g ![α.re, -α.im] βMat ![1, 0] rs).2 =
        rs.2 + (α.re • (recurrentMomStep g ![α.re, -α.im] βMat ![1, 0] rs).1 0 +
          (-α.im) • (recurrentMomStep g ![α.re, -α.im] βMat ![1, 0] rs).1 1) := by
      simp [recurrentMomStep_def, Fin.sum_univ_two]
    rw [h_sum, hb0, hb1, ihω]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, simComplexMomStep_snd_ofLp,
      Complex.mul_re]
    change cs.2.ofLp k + (α.re * ((simComplexMomStep g α β cs).1 k).re +
        -α.im * ((simComplexMomStep g α β cs).1 k).im) = _
    simp only [simComplexMomStep_fst]; ring

/-- Closed-form unrolled momentum buffer at step `j + 1` in terms of `μ₀` and past gradients. -/
theorem simComplexMomIter_buffer_closed_form (α β : ℂ) (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι)
    (j : ℕ) (r : ι) : (simComplexMomIter g α β μ₀ ω₀ (j + 1)).1 r = β ^ (j + 1) * μ₀ r -
      ∑ k ∈ Finset.range (j + 1),
        β ^ k * ((g (simComplexMomIter g α β μ₀ ω₀ (j - k)).2).ofLp r : ℂ) := by
  induction j with
  | zero => simp [simComplexMomIter_succ]
  | succ j ih =>
    rw [simComplexMomIter_succ, simComplexMomStep_fst, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul]
    rw [mul_sub, Finset.mul_sum]
    have hsum : ∑ x ∈ Finset.range (j + 1),
        β * (β ^ x * ((g (simComplexMomIter g α β μ₀ ω₀ (j - x)).2).ofLp r : ℂ)) =
        ∑ x ∈ Finset.range (j + 1),
          β ^ (x + 1) * ((g (simComplexMomIter g α β μ₀ ω₀ (j - x)).2).ofLp r : ℂ) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, ← pow_succ']
    rw [hsum, ← mul_assoc, ← pow_succ']; ring

/-- Zero-initialized (`μ₀ = 0`) closed-form buffer expansion `μ^{j+1} = - ∑ β^k g^{j-k}`. -/
theorem simComplexMomIter_buffer_zero_init (α β : ℂ) (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) (r : ι) :
    (simComplexMomIter g α β 0 ω₀ (j + 1)).1 r = - ∑ k ∈ Finset.range (j + 1),
      β ^ k * ((g (simComplexMomIter g α β 0 ω₀ (j - k)).2).ofLp r : ℂ) := by
  simpa using simComplexMomIter_buffer_closed_form g α β 0 ω₀ j r

omit g in
/-- Polar Euler power identity `z ^ k = ‖z‖ ^ k * (cos(k arg z) + i sin(k arg z))`. -/
theorem complex_pow_eq_norm_pow_mul_cos_add_sin_arg (z : ℂ) (k : ℕ) :
    z ^ k = ((‖z‖ ^ k : ℝ) : ℂ) *
      ((Real.cos (k * z.arg) : ℂ) + (Real.sin (k * z.arg) : ℂ) * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * ((z.arg : ℂ) * Complex.I) = (((k : ℝ) * z.arg : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Polar cosine expansion of `Re(μ^{j+1}_r)` for zero-initialized buffer `μ₀ = 0`. -/
theorem simComplexMomIter_buffer_re_polar (α β : ℂ) (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) (r : ι) :
    ((simComplexMomIter g α β 0 ω₀ (j + 1)).1 r).re =
      - ∑ k ∈ Finset.range (j + 1), Real.cos (k * β.arg) * ‖β‖ ^ k *
          (g (simComplexMomIter g α β 0 ω₀ (j - k)).2).ofLp r := by
  rw [simComplexMomIter_buffer_zero_init, Complex.neg_re, Complex.re_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complex_pow_eq_norm_pow_mul_cos_add_sin_arg β k]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]; ring

/-- Polar sine expansion of `Im(μ^{j+1}_r)` for zero-initialized buffer `μ₀ = 0`. -/
theorem simComplexMomIter_buffer_im_polar (α β : ℂ) (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) (r : ι) :
    ((simComplexMomIter g α β 0 ω₀ (j + 1)).1 r).im =
      - ∑ k ∈ Finset.range (j + 1), Real.sin (k * β.arg) * ‖β‖ ^ k *
          (g (simComplexMomIter g α β 0 ω₀ (j - k)).2).ofLp r := by
  rw [simComplexMomIter_buffer_zero_init, Complex.neg_im, Complex.im_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complex_pow_eq_norm_pow_mul_cos_add_sin_arg β k]
  simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

omit g in
/-- **Cartesian Momentum Buffer Decomposition**: equivalence between `μ^{j+1} = β μ^j - g^j` and
coupled real/imaginary recurrences. -/
theorem complex_momentum_cartesian_buffer (β : ℂ) (μNext μ gC : ι → ℂ) :
    (∀ r : ι, μNext r = β * μ r - gC r) ↔ ∀ r : ι,
      (μNext r).re = β.re * (μ r).re - β.im * (μ r).im - (gC r).re ∧
      (μNext r).im = β.im * (μ r).re + β.re * (μ r).im - (gC r).im := by
  refine forall_congr' fun r ↦ ?_
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im]
  exact and_congr_right' (by rw [add_comm (β.im * (μ r).re) (β.re * (μ r).im)])

omit g in
/-- **Cartesian Parameter Update Decomposition**: for real gradients `gR : ι → ℝ` and
`μNext r = β * μ r - gR r`, `ωNext r = ω r + Re(α * μNext r)` is equivalent to
`ωNext r = ω r - Re(α) * gR r + Re(α β) * Re(μ r) - Im(α β) * Im(μ r)`. -/
theorem complex_momentum_cartesian_parameters (α β : ℂ) (μ μNext : ι → ℂ)
    (ω ωNext gR : ι → ℝ) (hBuf : ∀ r : ι, μNext r = β * μ r - (gR r : ℂ)) :
    (∀ r : ι, ωNext r = ω r + (α * μNext r).re) ↔
      ∀ r : ι, ωNext r = ω r - α.re * gR r + (α * β).re * (μ r).re - (α * β).im * (μ r).im := by
  refine forall_congr' fun r ↦ ?_
  have hre : ω r + (α * μNext r).re =
      ω r - α.re * gR r + (α * β).re * (μ r).re - (α * β).im * (μ r).im := by
    rw [hBuf r, mul_sub, ← mul_assoc]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]; ring
  rw [hre]

/-- Exact trajectory equivalence between `simExpandedIter` and `simComplexMomIter`. -/
theorem simExpandedIter_eq_simComplexMomIter (α β : ℂ) (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι)
    (j : ℕ) :
    simExpandedIter g α β (WithLp.toLp 2 fun k ↦ (μ₀ k).re) (WithLp.toLp 2 fun k ↦ (μ₀ k).im) ω₀ j =
      (WithLp.toLp 2 fun k ↦ ((simComplexMomIter g α β μ₀ ω₀ j).1 k).re,
        WithLp.toLp 2 fun k ↦ ((simComplexMomIter g α β μ₀ ω₀ j).1 k).im,
        (simComplexMomIter g α β μ₀ ω₀ j).2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [simExpandedIter, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, simComplexMomIter_succ]
    set cs := simComplexMomIter g α β μ₀ ω₀ j
    have hbuf := (complex_momentum_cartesian_buffer β (simComplexMomStep g α β cs).1 cs.1
      (fun k ↦ ((g cs.2).ofLp k : ℂ))).mp fun _ ↦ rfl
    have hpar := (complex_momentum_cartesian_parameters α β cs.1 (simComplexMomStep g α β cs).1
      (fun k ↦ cs.2.ofLp k) (fun k ↦ ((simComplexMomStep g α β cs).2).ofLp k)
      (fun k ↦ (g cs.2).ofLp k) fun _ ↦ rfl).mp fun _ ↦ rfl
    refine Prod.ext (by ext k; dsimp only [simExpandedStep_def]; rw [(hbuf k).1]; simp)
      (Prod.ext ?_ (by ext k; simpa [simExpandedStep_def] using (hpar k).symm))
    ext k; have hk := (hbuf k).2; simp only [Complex.ofReal_im, sub_zero] at hk
    dsimp only [simExpandedStep_def]; rw [hk]; simp [add_comm]

end SpecializationsAndDecompositions

/-! ### 3. Augmented Fixed-Point Operator $F_{\alpha, \beta}$, Jacobian $J(\alpha, \beta)$, and
Local Linear Convergence -/

section AugmentedDynamics

variable {ι : Type*}

/-- Packs `μ : ι → ℂ` and `ω : EuclideanSpace ℝ ι` into `[Re(μ), Im(μ), ω]` in
`EuclideanSpace ℝ (Fin 3 × ι)`. -/
def augStatePack (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin 3 × ι) :=
  WithLp.toLp 2 fun p ↦ match p.1 with | 0 => (μ p.2).re | 1 => (μ p.2).im | 2 => ω.ofLp p.2

@[simp, grind =] theorem augStatePack_zero_fst (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) (k : ι) :
    (augStatePack μ ω).ofLp (0, k) = (μ k).re := rfl

@[simp, grind =] theorem augStatePack_one_fst (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) (k : ι) :
    (augStatePack μ ω).ofLp (1, k) = (μ k).im := rfl

@[simp, grind =] theorem augStatePack_two_fst (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) (k : ι) :
    (augStatePack μ ω).ofLp (2, k) = ω.ofLp k := rfl

/-- Unpacks `z : EuclideanSpace ℝ (Fin 3 × ι)` back into `(μ, ω)`. -/
def augStateUnpack (z : EuclideanSpace ℝ (Fin 3 × ι)) : (ι → ℂ) × EuclideanSpace ℝ ι :=
  (fun k ↦ ⟨z.ofLp (0, k), z.ofLp (1, k)⟩, WithLp.toLp 2 fun k ↦ z.ofLp (2, k))

@[simp, grind =] theorem augStateUnpack_pack (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) :
    augStateUnpack (augStatePack μ ω) = (μ, ω) :=
  Prod.ext (funext fun k ↦ Complex.eta (μ k)) (by ext k; rfl)

@[simp, grind =] theorem augStatePack_unpack (z : EuclideanSpace ℝ (Fin 3 × ι)) :
    augStatePack (augStateUnpack z).1 (augStateUnpack z).2 = z := by
  ext ⟨i, k⟩; fin_cases i <;> rfl

/-- Bijection between `(ι → ℂ) × EuclideanSpace ℝ ι` and `EuclideanSpace ℝ (Fin 3 × ι)`. -/
def augStateEquiv : ((ι → ℂ) × EuclideanSpace ℝ ι) ≃ EuclideanSpace ℝ (Fin 3 × ι) :=
  ⟨fun s ↦ augStatePack s.1 s.2, augStateUnpack, fun s ↦ augStateUnpack_pack s.1 s.2,
    augStatePack_unpack⟩

/-- Isometric squared-norm identity `‖augStatePack μ ω‖ ^ 2 = ∑ k, (Re² + Im²) + ‖ω‖ ^ 2`. -/
theorem norm_augStatePack_sq [Fintype ι] (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) :
    ‖augStatePack μ ω‖ ^ 2 = (∑ k : ι, ((μ k).re ^ 2 + (μ k).im ^ 2)) + ‖ω‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_three, Finset.sum_add_distrib]; rfl

theorem augStatePack_sub (μ₁ μ₂ : ι → ℂ) (ω₁ ω₂ : EuclideanSpace ℝ ι) :
    augStatePack μ₁ ω₁ - augStatePack μ₂ ω₂ = augStatePack (μ₁ - μ₂) (ω₁ - ω₂) := by
  ext ⟨i, k⟩; fin_cases i <;> rfl

private theorem norm_sub_le_augStatePack [Fintype ι] (μ₁ μ₂ : ι → ℂ) (ω₁ ω₂ : EuclideanSpace ℝ ι) :
    ‖ω₁ - ω₂‖ ≤ ‖augStatePack μ₁ ω₁ - augStatePack μ₂ ω₂‖ ∧
      ∀ k : ι, ‖μ₁ k - μ₂ k‖ ≤ ‖augStatePack μ₁ ω₁ - augStatePack μ₂ ω₂‖ := by
  rw [augStatePack_sub]
  have hsum_nn : 0 ≤ ∑ r : ι, (((μ₁ - μ₂) r).re ^ 2 + ((μ₁ - μ₂) r).im ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, fun k ↦ ?_⟩
  · have hsq : ‖ω₁ - ω₂‖ ^ 2 ≤ ‖augStatePack (μ₁ - μ₂) (ω₁ - ω₂)‖ ^ 2 := by
      rw [norm_augStatePack_sq]; linarith
    nlinarith [norm_nonneg (ω₁ - ω₂), norm_nonneg (augStatePack (μ₁ - μ₂) (ω₁ - ω₂))]
  · have hreim : ‖(μ₁ - μ₂) k‖ ^ 2 = ((μ₁ - μ₂) k).re ^ 2 + ((μ₁ - μ₂) k).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq : ‖μ₁ k - μ₂ k‖ ^ 2 ≤ ‖augStatePack (μ₁ - μ₂) (ω₁ - ω₂)‖ ^ 2 := by
      rw [norm_augStatePack_sq]
      exact (hreim ▸ Finset.single_le_sum (f := fun r ↦ ((μ₁ - μ₂) r).re ^ 2 + ((μ₁ - μ₂) r).im ^ 2)
        (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith [norm_nonneg (μ₁ k - μ₂ k), norm_nonneg (augStatePack (μ₁ - μ₂) (ω₁ - ω₂))]

/-- Augmented fixed-point operator `F_{α, β}` on `[Re(μ), Im(μ), ω] ∈ EuclideanSpace ℝ (Fin 3 × ι)`.
-/
noncomputable def augFixedPointOp (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ)
    (z : EuclideanSpace ℝ (Fin 3 × ι)) : EuclideanSpace ℝ (Fin 3 × ι) :=
  let s' := simComplexMomStep g α β (augStateUnpack z); augStatePack s'.1 s'.2

@[simp, grind =] theorem augFixedPointOp_pack (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (α β : ℂ) (μ : ι → ℂ) (ω : EuclideanSpace ℝ ι) : augFixedPointOp g α β (augStatePack μ ω) =
      augStatePack (simComplexMomStep g α β (μ, ω)).1 (simComplexMomStep g α β (μ, ω)).2 := by
  simp [augFixedPointOp]

/-- Stationary point of `augFixedPointOp` at `augStatePack 0 ωStar` when `g ωStar = 0`. -/
theorem augFixedPointOp_fixed_of_grad_zero {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ωStar : EuclideanSpace ℝ ι} (hg : g ωStar = 0) (α β : ℂ) :
    augFixedPointOp g α β (augStatePack 0 ωStar) = augStatePack 0 ωStar := by
  rw [augFixedPointOp_pack, simComplexMomStep_fixed_of_grad_zero hg]

/-- Exact conjugacy between iterates of `augFixedPointOp` and `simComplexMomIter`. -/
theorem augFixedPointOp_iter_pack (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ)
    (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι) (j : ℕ) :
    (augFixedPointOp g α β)^[j] (augStatePack μ₀ ω₀) =
      augStatePack (simComplexMomIter g α β μ₀ ω₀ j).1 (simComplexMomIter g α β μ₀ ω₀ j).2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, augFixedPointOp_pack, simComplexMomIter_succ]

/-- The $3d \times 3d$ Jacobian matrix `J(α, β)` of the augmented dynamics `[Re(μ), Im(μ), ω]`
associated with joint-gradient Jacobian `H : Matrix ι ι ℝ`. -/
def augDynamicsMatrix [DecidableEq ι] (H : Matrix ι ι ℝ) (α β : ℂ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => if p.2 = q.2 then β.re else 0 | 0, 1 => if p.2 = q.2 then -β.im else 0
    | 0, 2 => -H p.2 q.2 | 1, 0 => if p.2 = q.2 then β.im else 0
    | 1, 1 => if p.2 = q.2 then β.re else 0 | 1, 2 => 0
    | 2, 0 => if p.2 = q.2 then (α * β).re else 0 | 2, 1 => if p.2 = q.2 then -(α * β).im else 0
    | 2, 2 => (if p.2 = q.2 then 1 else 0) - α.re * H p.2 q.2

@[simp] theorem augDynamicsMatrix_apply [DecidableEq ι] (H : Matrix ι ι ℝ) (α β : ℂ)
    (p q : Fin 3 × ι) : augDynamicsMatrix H α β p q = match p.1, q.1 with
      | 0, 0 => if p.2 = q.2 then β.re else 0 | 0, 1 => if p.2 = q.2 then -β.im else 0
      | 0, 2 => -H p.2 q.2 | 1, 0 => if p.2 = q.2 then β.im else 0
      | 1, 1 => if p.2 = q.2 then β.re else 0 | 1, 2 => 0
      | 2, 0 => if p.2 = q.2 then (α * β).re else 0 | 2, 1 => if p.2 = q.2 then -(α * β).im else 0
      | 2, 2 => (if p.2 = q.2 then 1 else 0) - α.re * H p.2 q.2 := rfl

end AugmentedDynamics

section AugmentedCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_ofLp {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (i : m) : (M.toEuclideanLin x).ofLp i = (M *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

omit [DecidableEq ι] in
private noncomputable def augParamProjCLM :
    EuclideanSpace ℝ (Fin 3 × ι) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (augStateUnpack z).2
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }

omit [DecidableEq ι] in
private lemma augParamProjCLM_apply (z : EuclideanSpace ℝ (Fin 3 × ι)) :
    augParamProjCLM z = (augStateUnpack z).2 := rfl

omit [DecidableEq ι] in
private noncomputable def augGradLiftCLM (α : ℂ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin 3 × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ augStatePack (fun k ↦ -(u.ofLp k : ℂ)) (-α.re • u)
      map_add' := fun _ _ ↦ by ext ⟨i, k⟩; fin_cases i <;> simp [augStatePack, add_comm]
      map_smul' := fun _ _ ↦ by ext ⟨i, k⟩; fin_cases i <;> simp [augStatePack, mul_left_comm] }

omit [DecidableEq ι] in
private lemma augGradLiftCLM_apply (α : ℂ) (u : EuclideanSpace ℝ ι) :
    augGradLiftCLM α u = augStatePack (fun k ↦ -(u.ofLp k : ℂ)) (-α.re • u) := rfl

private theorem augDynamicsMatrix_mulVec (H : Matrix ι ι ℝ) (α β : ℂ) (v : Fin 3 × ι → ℝ) (k : ι) :
    (augDynamicsMatrix H α β *ᵥ v) (0, k) =
        β.re * v (0, k) - β.im * v (1, k) - ∑ l, H k l * v (2, l) ∧
      (augDynamicsMatrix H α β *ᵥ v) (1, k) = β.im * v (0, k) + β.re * v (1, k) ∧
      (augDynamicsMatrix H α β *ᵥ v) (2, k) = (α * β).re * v (0, k) - (α * β).im * v (1, k) +
        v (2, k) - α.re * ∑ l, H k l * v (2, l) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      augDynamicsMatrix_apply, ite_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      augDynamicsMatrix_apply, ite_mul, zero_mul, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      augDynamicsMatrix_apply, ite_mul, zero_mul, one_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring

private theorem augFixedPointOp_eq_linear_add_grad
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α β : ℂ) (z : EuclideanSpace ℝ (Fin 3 × ι)) :
    augFixedPointOp g α β z = (augDynamicsMatrix (0 : Matrix ι ι ℝ) α β).toEuclideanLin z +
      augGradLiftCLM α (g (augParamProjCLM z)) := by
  set s := augStateUnpack z
  have hpar := (complex_momentum_cartesian_parameters α β s.1 (simComplexMomStep g α β s).1
    (fun k ↦ s.2.ofLp k) (fun k ↦ ((simComplexMomStep g α β s).2).ofLp k)
    (fun k ↦ (g s.2).ofLp k) fun _ ↦ rfl).mp fun _ ↦ rfl
  ext ⟨i, k⟩; obtain ⟨h0, h1, h2⟩ := augDynamicsMatrix_mulVec (0 : Matrix ι ι ℝ) α β z.ofLp k
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · change (augStatePack _ _).ofLp (0, k) = _
    rw [augStatePack_zero_fst, PiLp.add_apply, toEuclideanLin_ofLp, h0, augGradLiftCLM_apply,
      augParamProjCLM_apply, augStatePack_zero_fst]
    simp only [simComplexMomStep_fst, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, augStateUnpack]; ring
  · change (augStatePack _ _).ofLp (1, k) = _
    rw [augStatePack_one_fst, PiLp.add_apply, toEuclideanLin_ofLp, h1, augGradLiftCLM_apply,
      augParamProjCLM_apply, augStatePack_one_fst]
    simp only [simComplexMomStep_fst, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_im, augStateUnpack]; ring
  · change (augStatePack _ _).ofLp (2, k) = _
    rw [augStatePack_two_fst, hpar k, PiLp.add_apply, toEuclideanLin_ofLp, h2, augGradLiftCLM_apply,
      augParamProjCLM_apply, augStatePack_two_fst]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      s, augStateUnpack]; ring

private theorem augDynamicsMatrix_toEuclideanLin_decomp (H : Matrix ι ι ℝ) (α β : ℂ)
    (v : EuclideanSpace ℝ (Fin 3 × ι)) : (augDynamicsMatrix H α β).toEuclideanLin v =
      (augDynamicsMatrix (0 : Matrix ι ι ℝ) α β).toEuclideanLin v +
        augGradLiftCLM α (H.toEuclideanLin (augParamProjCLM v)) := by
  ext ⟨i, k⟩; obtain ⟨hH0, hH1, hH2⟩ := augDynamicsMatrix_mulVec H α β v.ofLp k
  obtain ⟨h00, h01, h02⟩ := augDynamicsMatrix_mulVec (0 : Matrix ι ι ℝ) α β v.ofLp k
  have hHv : ((H.toEuclideanLin (augParamProjCLM v)).ofLp k) = ∑ l, H k l * v.ofLp (2, l) := by
    simp [Matrix.mulVec, dotProduct, augParamProjCLM_apply, augStateUnpack]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [toEuclideanLin_ofLp, PiLp.add_apply, toEuclideanLin_ofLp, hH0, h00, augGradLiftCLM_apply,
      augStatePack_zero_fst, Complex.neg_re, Complex.ofReal_re, hHv]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]; ring
  · rw [toEuclideanLin_ofLp, PiLp.add_apply, toEuclideanLin_ofLp, hH1, h01, augGradLiftCLM_apply,
      augStatePack_one_fst, Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero]
  · rw [toEuclideanLin_ofLp, PiLp.add_apply, toEuclideanLin_ofLp, hH2, h02, augGradLiftCLM_apply,
      augStatePack_two_fst, PiLp.smul_apply, smul_eq_mul, hHv]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]; ring

/-- **Fréchet Derivative of the Augmented Fixed-Point Operator**: if `g` has Fréchet derivative
`H.toEuclideanLin.toContinuousLinearMap` at `ω`, then `augFixedPointOp g α β` has Fréchet derivative
`(augDynamicsMatrix H α β).toEuclideanLin.toContinuousLinearMap` at `augStatePack μ ω`. -/
theorem hasFDerivAt_augFixedPointOp {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} {ω : EuclideanSpace ℝ ι} (μ : ι → ℂ) (α β : ℂ)
    (hg : HasFDerivAt g H.toEuclideanLin.toContinuousLinearMap ω) :
    HasFDerivAt (augFixedPointOp g α β)
      (augDynamicsMatrix H α β).toEuclideanLin.toContinuousLinearMap (augStatePack μ ω) := by
  let L₀ := (augDynamicsMatrix (0 : Matrix ι ι ℝ) α β).toEuclideanLin.toContinuousLinearMap
  have hPω : augParamProjCLM (augStatePack μ ω) = ω := by simp [augParamProjCLM_apply]
  have hcomp : HasFDerivAt (fun z ↦ L₀ z + augGradLiftCLM α (g (augParamProjCLM z)))
      (L₀ + (augGradLiftCLM α).comp (H.toEuclideanLin.toContinuousLinearMap.comp augParamProjCLM))
      (augStatePack μ ω) :=
    L₀.hasFDerivAt.add ((augGradLiftCLM α).hasFDerivAt.comp (augStatePack μ ω)
      ((hPω.symm ▸ hg).comp (augStatePack μ ω) augParamProjCLM.hasFDerivAt))
  rw [show augFixedPointOp g α β = fun z ↦ L₀ z + augGradLiftCLM α (g (augParamProjCLM z)) from
    funext (augFixedPointOp_eq_linear_add_grad g α β)]
  exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦
    (augDynamicsMatrix_toEuclideanLin_decomp H α β v).symm)

/-- Exact power evolution `z^j - z^* = J(α, β)^j (z^0 - z^*)` of `augFixedPointOp` on any quadratic
game with affine joint gradient `g(ω) = H (ω - ωStar)`. -/
theorem augFixedPointOp_iter_quadratic_sub (H : Matrix ι ι ℝ) (ωStar : EuclideanSpace ℝ ι) (α β : ℂ)
    (z₀ : EuclideanSpace ℝ (Fin 3 × ι)) (j : ℕ) :
    (augFixedPointOp (fun ω ↦ H.toEuclideanLin (ω - ωStar)) α β)^[j] z₀ - augStatePack 0 ωStar =
      ((augDynamicsMatrix H α β) ^ j).toEuclideanLin (z₀ - augStatePack 0 ωStar) := by
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun ω ↦ H.toEuclideanLin (ω - ωStar)
  have hstep : ∀ z : EuclideanSpace ℝ (Fin 3 × ι), augFixedPointOp g α β z - augStatePack 0 ωStar =
      (augDynamicsMatrix H α β).toEuclideanLin (z - augStatePack 0 ωStar) := fun z ↦ by
    conv_lhs => rw [← augFixedPointOp_fixed_of_grad_zero (g := g) (by simp [g]) α β]
    rw [augFixedPointOp_eq_linear_add_grad, augFixedPointOp_eq_linear_add_grad]
    have hw : augParamProjCLM (augStatePack (0 : ι → ℂ) ωStar) = ωStar := by
      simp [augParamProjCLM_apply]
    have hP : augParamProjCLM z - ωStar = augParamProjCLM (z - augStatePack 0 ωStar) := by
      rw [map_sub, hw]
    have hg0 : g (augParamProjCLM (augStatePack (0 : ι → ℂ) ωStar)) = 0 := by simp [g, hw]
    rw [hg0, map_zero, add_zero, add_sub_right_comm, ← map_sub]
    simp only [g, hP]
    exact (augDynamicsMatrix_toEuclideanLin_decomp H α β (z - augStatePack 0 ωStar)).symm
  induction j with
  | zero => ext p; simp
  | succ j ih => rw [Function.iterate_succ_apply', hstep, ih, pow_succ', toEuclideanLin_mul_apply]

/-- **Global Linear Convergence for Quadratic Games**: when `g(ω) = H(ω - ωStar)` and
`Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < 1`, from EVERY initial state `z₀`,
`(augFixedPointOp g α β)^[j] z₀` converges globally to `augStatePack 0 ωStar` at linear rate
`O((ρ(J) + ε)^j)` for every `ε > 0`. -/
theorem complex_momentum_quadratic_global_linear_convergence {H : Matrix ι ι ℝ}
    (ωStar : EuclideanSpace ℝ ι) {α β : ℂ}
    (hρ : Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 1, ∀ z₀ : EuclideanSpace ℝ (Fin 3 × ι),
      (∀ j : ℕ, ‖(augFixedPointOp (fun ω ↦ H.toEuclideanLin (ω - ωStar)) α β)^[j] z₀ -
          augStatePack 0 ωStar‖ ≤
        C * (Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) + ε) ^ j *
          ‖z₀ - augStatePack 0 ωStar‖) ∧
      Tendsto (fun j : ℕ ↦ (augFixedPointOp (fun ω ↦ H.toEuclideanLin (ω - ωStar)) α β)^[j] z₀)
        atTop (𝓝 (augStatePack 0 ωStar)) := by
  let ρ := Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β)
  let r_eff := min (ρ + ε) ((ρ + 1) / 2)
  have hρ_lt : ρ < r_eff := lt_min (by linarith) (by linarith)
  have hr_pos : 0 < r_eff := (Dynamics.realMatrixSpectralRadius_nonneg _).trans_lt hρ_lt
  have hr_lt_one : r_eff < 1 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨_, C, hC, hpow⟩ :=
    Dynamics.exists_euclidean_pow_norm_le_of_realMatrixSpectralRadius_lt hr_pos hρ_lt
  refine ⟨C, hC, fun z₀ ↦ ?_⟩
  have h_eff : ∀ j : ℕ, ‖(augFixedPointOp (fun ω ↦ H.toEuclideanLin (ω - ωStar)) α β)^[j] z₀ -
      augStatePack 0 ωStar‖ ≤ C * r_eff ^ j * ‖z₀ - augStatePack 0 ωStar‖ := fun j ↦ by
    rw [augFixedPointOp_iter_quadratic_sub]; exact hpow j (z₀ - augStatePack 0 ωStar)
  refine ⟨fun j ↦ (h_eff j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le (min_le_left _ _) j) (by linarith))
    (norm_nonneg _)), tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one
  exact squeeze_zero (fun _ ↦ norm_nonneg _) h_eff
    (by simpa using (hp.const_mul C).mul_const ‖z₀ - augStatePack 0 ωStar‖)

/-- **Local Linear Convergence of Complex Momentum**: if `g ωStar = 0`, `g` has Fréchet derivative
`H.toEuclideanLin.toContinuousLinearMap` at `ωStar`, and
`Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < 1`, then for every `ε > 0` there
exist `δ > 0` and `C ≥ 1` such that every `z₀ ∈ Metric.ball (augStatePack 0 ωStar) δ` converges to
`augStatePack 0 ωStar` at linear rate `O((ρ(J) + ε)^j)`. -/
theorem complex_momentum_local_linear_convergence {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} {ωStar : EuclideanSpace ℝ ι} {α β : ℂ} (hg_zero : g ωStar = 0)
    (hg_deriv : HasFDerivAt g H.toEuclideanLin.toContinuousLinearMap ωStar)
    (hρ : Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 1, ∀ z₀ ∈ Metric.ball (augStatePack 0 ωStar) δ,
      (∀ j : ℕ, ‖(augFixedPointOp g α β)^[j] z₀ - augStatePack 0 ωStar‖ ≤
        C * (Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) + ε) ^ j *
          ‖z₀ - augStatePack 0 ωStar‖) ∧
      Tendsto (fun j : ℕ ↦ (augFixedPointOp g α β)^[j] z₀) atTop (𝓝 (augStatePack 0 ωStar)) :=
  Dynamics.ostrowski_euclidean_local_linear_convergence
    (augFixedPointOp_fixed_of_grad_zero hg_zero α β)
    (hasFDerivAt_augFixedPointOp 0 α β hg_deriv) hρ hε

/-- Unpacked `(μ, ω)`-form of `complex_momentum_local_linear_convergence` for `simComplexMomIter`.
-/
theorem simComplexMomIter_local_linear_convergence {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} {ωStar : EuclideanSpace ℝ ι} {α β : ℂ} (hg_zero : g ωStar = 0)
    (hg_deriv : HasFDerivAt g H.toEuclideanLin.toContinuousLinearMap ωStar)
    (hρ : Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 1, ∀ (μ₀ : ι → ℂ) (ω₀ : EuclideanSpace ℝ ι),
      augStatePack μ₀ ω₀ ∈ Metric.ball (augStatePack 0 ωStar) δ →
      (∀ j : ℕ, ‖(simComplexMomIter g α β μ₀ ω₀ j).2 - ωStar‖ ≤
        C * (Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) + ε) ^ j *
          ‖augStatePack μ₀ ω₀ - augStatePack 0 ωStar‖) ∧
      Tendsto (fun j : ℕ ↦ (simComplexMomIter g α β μ₀ ω₀ j).2) atTop (𝓝 ωStar) ∧
      Tendsto (fun j : ℕ ↦ (simComplexMomIter g α β μ₀ ω₀ j).1) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC, hconv⟩ := complex_momentum_local_linear_convergence hg_zero hg_deriv hρ hε
  refine ⟨δ, hδ, C, hC, fun μ₀ ω₀ hmem ↦ ?_⟩
  obtain ⟨hrate, hlim⟩ := hconv (augStatePack μ₀ ω₀) hmem
  have hlim_norm := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  refine ⟨fun j ↦ (augFixedPointOp_iter_pack g α β μ₀ ω₀ j ▸
      (norm_sub_le_augStatePack _ 0 _ ωStar).1).trans (hrate j),
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ augFixedPointOp_iter_pack g α β μ₀ ω₀ j ▸ (norm_sub_le_augStatePack _ 0 _ ωStar).1)
      hlim_norm),
    tendsto_pi_nhds.mpr fun k ↦ tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ augFixedPointOp_iter_pack g α β μ₀ ω₀ j ▸
        (norm_sub_le_augStatePack _ 0 _ ωStar).2 k) hlim_norm)⟩

end AugmentedCalculus

end Papers.arxiv_2407_01526
