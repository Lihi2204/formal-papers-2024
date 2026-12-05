module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Rader, Terry Lyons, and Patrick Kidger,
   "Optimistix: modular optimisation in JAX and Equinox", arXiv:2402.09983 (v1),
   https://arxiv.org/abs/2402.09983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import Papers.arxiv_2402_09983.PreconditionedModels
public import Papers.arxiv_2402_09983.ProblemConversions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Modular Search, Descent, Armijo Flattening, Trust-Region Ratios, and Powell Dogleg

Formalization of Section 3 (`\label{sec:modularity}`) of *Optimistix: modular optimisation in
JAX and Equinox* (`arXiv:2402.09983v1`), covering:

1. **Modular Search and Descent Abstractions (`OptimistixSearch`, `OptimistixDescent`)**:
   the decoupled scalar-selection (`s : D × S → ℝ`) and vector-step (`δ : ℝ × D × R → E`)
   interfaces, `nextIterate` and `modularOptStep`, fixed `learningRateSearch`,
   `steepestGradDescent`, and `precondLineSearchDescent` with caching linearity
   (`α • δ(1, d, ())`) and Gauss–Newton normal-equation recovery.
2. **Backtracking Armijo Search and Flattened Bilevel Step-Rejection**:
   multivariate Armijo condition `armijoStepCond`, bridge to `Optimization.SatisfiesArmijo`,
   `armijoSearch`, `armijoNextState`, single-step flattened outer transition
   `flattenedArmijoOuterStep`, finite-step Armijo acceptance existence `exists_pow_armijoStepCond`,
   and exact equivalence between `(m + 1)` flattened step-rejection outer transitions and classical
   bilevel Armijo backtracking `x + (c ^ m) • p`.
3. **Trust-Region Subproblem, Radius Update `s_TR`, and Ratio Discrepancy**:
   unique interior minimizer characterization of `precondNewtonDir H g` on the Euclidean ball,
   `trustRegionRadiusSearch`, literal `paperTrustRegionRatio` versus standard
   `connTrustRegionRatio`, exact predicted-decrease bridge `connTrustRegionRatio_eq_div_trPredDec`,
   concrete `Fin 2` counterexample where the printed ratio shrinks an exact quadratic model, and
   repaired Moré–Sorensen positive predicted-decrease theorem `trPredDec_pos_of_isTrBallKKT`.
4. **Powell Dogleg Descent and `HybridMinimiser`**:
   `steepestQuadStep`, piecewise-linear `powellDoglegCurve`, `H`-inner-product Cauchy–Schwarz proof
   of nonnegativity `0 ≤ u ⬝ᵥ (c - u)`, norm bound `‖u‖ ≤ ‖c‖`, norm monotonicity and quadratic
   model decrease along the dogleg curve on `[0, 2]`, ball-feasible `powellDoglegStep`,
   `doglegDescent`, and `hybridMinimiserStep` instantiated on both the Section 3.1 linear
   regression least-squares problem and the Section 1.1 Rosenbrock squared-loss objective.

## Main declarations

- **Modular Search & Descent**: `Optimization.OptimistixSearch`, `Optimization.OptimistixDescent`,
  `Optimization.OptimistixDescent.nextIterate`, `Optimization.modularOptStep`,
  `Optimization.learningRateSearch`, `Optimization.steepestGradDescent`,
  `Optimization.precondLineSearchDescent`,
  `Optimization.precondLineSearchDescent_caching_linearity`,
  `Optimization.precondLineSearchDescent_eq_classical`,
  `Optimization.precondLineSearchDescent_gaussNewton`.
- **Armijo Search & Flattened Bilevel Equivalence**: `Optimization.armijoStepCond`,
  `Optimization.armijoStepCond_iff_satisfiesArmijo`, `Optimization.armijoSearch`,
  `Optimization.armijoNextState`, `Optimization.flattenedArmijoOuterStep`,
  `Optimization.exists_pow_armijoStepCond`,
  `Optimization.iterate_flattenedArmijoOuterStep_eq_accepted`.
- **Trust-Region Subproblem & Ratio Discrepancy**:
  `Optimization.isMinOn_ball_trQuadModel_precondNewtonDir`,
  `Optimization.isLeast_image_ball_trQuadModel_precondNewtonDir`,
  `Optimization.trustRegionRadiusSearch`, `Optimization.paperTrustRegionRatio`,
  `Optimization.connTrustRegionRatio`, `Optimization.connTrustRegionRatio_eq_div_trPredDec`,
  `Optimization.paperTrustRegionRatio_exact_quad_shrinks_counterexample`,
  `Optimization.connTrustRegionRatio_eq_one_of_exact_quad`,
  `Optimization.trPredDec_pos_of_isTrBallKKT`.
- **Powell Dogleg & `HybridMinimiser`**: `Optimization.steepestQuadStep`,
  `Optimization.powellDoglegCurve`, `Optimization.dotProduct_steepestQuadStep_sub_nonneg`,
  `Optimization.norm_steepestQuadStep_le_precondNewtonDir`,
  `Optimization.norm_powellDoglegCurve_mono`, `Optimization.trQuadModel_powellDoglegCurve_anti`,
  `Optimization.powellDoglegStep`, `Optimization.norm_powellDoglegStep_le`,
  `Optimization.trQuadModel_powellDoglegStep_le_zero`,
  `Optimization.trQuadModel_powellDoglegStep_lt_zero`, `Optimization.doglegDescent`,
  `Optimization.hybridMinimiserStep`, `Optimization.hybridMinimiserStep_linearRegression_fin3`,
  `Optimization.hybridMinimiserStep_rosenbrock_fin2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.09983v1`), Section 3
(`\label{sec:modularity}`):

- **Section 3 & 3.2–3.3** (`\label{sec:modularity}`, `\label{eqn:pre_descent}`):
  `OptimistixSearch`, `OptimistixDescent`, `OptimistixDescent.nextIterate`, `modularOptStep`,
  `learningRateSearch`, `steepestGradDescent`, `precondLineSearchDescent`,
  `precondLineSearchDescent_caching_linearity`, `precondLineSearchDescent_eq_classical`,
  `precondLineSearchDescent_gaussNewton`.
- **Section 3.2 & 3.3** (`\label{eqn:armijo-search}`, `\label{eqn:armijo}`, flattening the bilevel
  optimisation problem): `armijoStepCond`, `armijoStepCond_iff_satisfiesArmijo`, `armijoSearch`,
  `armijoNextState`, `flattenedArmijoOuterStep`, `exists_pow_armijoStepCond`,
  `iterate_flattenedArmijoOuterStep_eq_accepted`.
- **Section 3.2 & 3.3** (`\label{eqn:trust-region}`, `\label{eqn:tr-descent}`):
  `isMinOn_ball_trQuadModel_precondNewtonDir`, `trustRegionRadiusSearch`,
  `paperTrustRegionRatio`, `connTrustRegionRatio`, `connTrustRegionRatio_eq_div_trPredDec`,
  `paperTrustRegionRatio_exact_quad_shrinks_counterexample`,
  `connTrustRegionRatio_eq_one_of_exact_quad`, `trPredDec_pos_of_isTrBallKKT`.
- **Section 3.1 & 3.3** (`\label{sec:mixing}`, `HybridMinimiser` & dogleg descent):
  `steepestQuadStep`, `powellDoglegCurve`, `dotProduct_steepestQuadStep_sub_nonneg`,
  `norm_steepestQuadStep_le_precondNewtonDir`, `norm_powellDoglegCurve_mono`,
  `trQuadModel_powellDoglegCurve_anti`, `powellDoglegStep`, `norm_powellDoglegStep_le`,
  `trQuadModel_powellDoglegStep_le_zero`, `trQuadModel_powellDoglegStep_lt_zero`,
  `doglegDescent`, `hybridMinimiserStep`, `hybridMinimiserStep_linearRegression_fin3`,
  `hybridMinimiserStep_rosenbrock_fin2`.

-/

@[expose] public section

open Filter Matrix Set Topology Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2402_09983

/-! ### Section 1: Modular Search and Descent Abstractions -/

section ModularAbstractions

/-- Modular search abstraction `s : D → S → ℝ` consuming local information `D` and internal search
state `S` to produce a scalar step length or trust-region radius. -/
@[ext]
structure OptimistixSearch (D S : Type*) where
  /-- Scalar selection map `stepSize d σ : ℝ` from local data `d : D` and search state `σ : S`. -/
  stepSize : D → S → ℝ

/-- Modular descent abstraction `δ : ℝ → D → R → E` consuming a scalar parameter, local
information `D`, and internal descent state `R` to produce an iterate update in `E`. -/
@[ext]
structure OptimistixDescent (D R E : Type*) where
  /-- Vector update map `stepVec α d γ : E` from scalar `α : ℝ`, local data `d : D`, and descent
  state `γ : R`. -/
  stepVec : ℝ → D → R → E

/-- Advance iterate `x : E` by the step vector produced by `desc` at scalar `α`, local data `d`,
and descent state `γ`. -/
def OptimistixDescent.nextIterate {D R E : Type*} [Add E] (desc : OptimistixDescent D R E)
    (x : E) (α : ℝ) (d : D) (γ : R) : E :=
  x + desc.stepVec α d γ

/-- Definitional formula for `OptimistixDescent.nextIterate`. -/
theorem OptimistixDescent.nextIterate_def {D R E : Type*} [Add E]
    (desc : OptimistixDescent D R E) (x : E) (α : ℝ) (d : D) (γ : R) :
    desc.nextIterate x α d γ = x + desc.stepVec α d γ := rfl

/-- Coupled modular optimiser update combining a search `srch` and a descent `desc` sharing local
information `d : D`. -/
def modularOptStep {D S R E : Type*} [Add E] (srch : OptimistixSearch D S)
    (desc : OptimistixDescent D R E) (x : E) (d : D) (σ : S) (γ : R) : E :=
  desc.nextIterate x (srch.stepSize d σ) d γ

/-- Definitional formula for `Optimization.modularOptStep`. -/
theorem modularOptStep_def {D S R E : Type*} [Add E] (srch : OptimistixSearch D S)
    (desc : OptimistixDescent D R E) (x : E) (d : D) (σ : S) (γ : R) :
    modularOptStep srch desc x d σ γ = x + desc.stepVec (srch.stepSize d σ) d γ := rfl

/-- Fixed learning-rate search returning constant scalar `lr` regardless of local data `D` or state
`Unit`. -/
def learningRateSearch (D : Type*) (lr : ℝ) : OptimistixSearch D Unit :=
  ⟨fun _ _ ↦ lr⟩

/-- Definitional formula for `Optimization.learningRateSearch`. -/
theorem learningRateSearch_def (D : Type*) (lr : ℝ) :
    learningRateSearch D lr = ⟨fun _ _ ↦ lr⟩ := rfl

@[simp, grind =]
theorem learningRateSearch_stepSize (D : Type*) (lr : ℝ) (d : D) (σ : Unit) :
    (learningRateSearch D lr).stepSize d σ = lr := rfl

/-- Steepest gradient descent returning `(-α) • g` for scalar `α` and gradient `g : E`. -/
def steepestGradDescent (E : Type*) [SMul ℝ E] : OptimistixDescent E Unit E :=
  ⟨fun α g _ ↦ (-α) • g⟩

/-- Definitional formula for `Optimization.steepestGradDescent`. -/
theorem steepestGradDescent_def (E : Type*) [SMul ℝ E] :
    steepestGradDescent E = ⟨fun α g _ ↦ (-α) • g⟩ := rfl

@[simp, grind =]
theorem steepestGradDescent_stepVec (E : Type*) [SMul ℝ E] (α : ℝ) (g : E) (γ : Unit) :
    (steepestGradDescent E).stepVec α g γ = (-α) • g := rfl

/-- Coupling `learningRateSearch E α` with `steepestGradDescent E` produces the classical fixed-step
gradient descent iterate `x - α • g`. -/
theorem modularOptStep_learningRate_steepestGrad {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (x g : E) :
    modularOptStep (learningRateSearch E α) (steepestGradDescent E) x g () () = x - α • g := by
  rw [modularOptStep_def, learningRateSearch_stepSize, steepestGradDescent_stepVec, neg_smul,
    sub_eq_add_neg]

/-- Preconditioned line-search descent mapping `(α, (g, H), ())` to `α • precondNewtonDir H g`,
i.e. `-α • (H⁻¹ *ᵥ g)`. -/
noncomputable def precondLineSearchDescent (n : Type*) [Fintype n] [DecidableEq n] :
    OptimistixDescent ((n → ℝ) × Matrix n n ℝ) Unit (n → ℝ) :=
  ⟨fun α dg _ ↦ α • precondNewtonDir dg.2 dg.1⟩

/-- Definitional formula for `Optimization.precondLineSearchDescent`. -/
theorem precondLineSearchDescent_def (n : Type*) [Fintype n] [DecidableEq n] :
    precondLineSearchDescent n = ⟨fun α dg _ ↦ α • precondNewtonDir dg.2 dg.1⟩ := rfl

@[simp, grind =]
theorem precondLineSearchDescent_stepVec (n : Type*) [Fintype n] [DecidableEq n]
    (α : ℝ) (dg : (n → ℝ) × Matrix n n ℝ) (γ : Unit) :
    (precondLineSearchDescent n).stepVec α dg γ = α • precondNewtonDir dg.2 dg.1 := rfl

/-- **Caching linearity**: the preconditioned descent direction `precondNewtonDir H g` at `α = 1`
is scaled linearly by `α` without recomputing `H⁻¹ *ᵥ g`. -/
theorem precondLineSearchDescent_caching_linearity {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) (dg : (n → ℝ) × Matrix n n ℝ) :
    (precondLineSearchDescent n).stepVec α dg () =
      α • (precondLineSearchDescent n).stepVec 1 dg () := by
  simp

/-- Coupled `precondLineSearchDescent` iterate update recovers the classical preconditioned line
search `x - α • (H⁻¹ *ᵥ g)`. -/
theorem precondLineSearchDescent_eq_classical {n S : Type*} [Fintype n] [DecidableEq n]
    (srch : OptimistixSearch ((n → ℝ) × Matrix n n ℝ) S) (x g : n → ℝ) (H : Matrix n n ℝ)
    (σ : S) :
    modularOptStep srch (precondLineSearchDescent n) x (g, H) σ () =
      x - srch.stepSize (g, H) σ • (H⁻¹ *ᵥ g) := by
  rw [modularOptStep_def, precondLineSearchDescent_stepVec, precondNewtonDir_def, smul_neg,
    sub_eq_add_neg]

/-- Applying `precondLineSearchDescent` to the Gauss–Newton normal-equation pair
`(Jᵀ *ᵥ r, gaussNewtonHessian J)` recovers the scaled Gauss–Newton step, and collapses to
`-(α • (J⁻¹ *ᵥ r))` when `J` is square and nonsingular. -/
theorem precondLineSearchDescent_gaussNewton {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) {J : Matrix n n ℝ} (hJ : IsUnit J.det) (r : n → ℝ) :
    (precondLineSearchDescent n).stepVec α (Jᵀ *ᵥ r, gaussNewtonHessian J) () =
      -(α • (J⁻¹ *ᵥ r)) := by
  rw [precondLineSearchDescent_stepVec, precondNewtonDir_gaussNewtonHessian_eq_of_isUnit_det hJ,
    smul_neg]

end ModularAbstractions

/-! ### Section 2: Backtracking Armijo Search and Flattened Bilevel Equivalence -/

section ArmijoSearchAndFlattening

/-- Multivariate Armijo sufficient-decrease condition `f (x + δ) ≤ d₁ + η * (δ ⬝ᵥ d₂)` where
`d₁` represents `f x` and `d₂` represents `∇f x`. -/
def armijoStepCond {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (η : ℝ) (x : n → ℝ)
    (d₁ : ℝ) (d₂ δ : n → ℝ) : Prop :=
  f (x + δ) ≤ d₁ + η * (δ ⬝ᵥ d₂)

/-- Definitional formula for `Optimization.armijoStepCond`. -/
theorem armijoStepCond_def {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (η : ℝ) (x : n → ℝ)
    (d₁ : ℝ) (d₂ δ : n → ℝ) :
    armijoStepCond f η x d₁ d₂ δ = (f (x + δ) ≤ d₁ + η * (δ ⬝ᵥ d₂)) := rfl

@[simp, grind =]
theorem armijoStepCond_iff {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (η : ℝ) (x : n → ℝ)
    (d₁ : ℝ) (d₂ δ : n → ℝ) :
    armijoStepCond f η x d₁ d₂ δ ↔ f (x + δ) ≤ d₁ + η * (δ ⬝ᵥ d₂) := Iff.rfl

/-- Bridge from `armijoStepCond` along ray `α • p` (`0 < α`) to the one-dimensional predicate
`Optimization.SatisfiesArmijo (fun t ↦ f (x + t • p)) η α` when `df x` acts by `dotProduct · g`. -/
theorem armijoStepCond_iff_satisfiesArmijo {n : Type*} [Fintype n] {f : (n → ℝ) → ℝ}
    {df : (n → ℝ) →L[ℝ] ℝ} {x p g : n → ℝ} (hf : HasFDerivAt f df x)
    (hg : ∀ v, df v = v ⬝ᵥ g) (η : ℝ) {α : ℝ} (hα : 0 < α) :
    armijoStepCond f η x (f x) g (α • p) ↔
      SatisfiesArmijo (fun t : ℝ ↦ f (x + t • p)) η α := by
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) (p ⬝ᵥ g) 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
      have hid : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id (0 : ℝ)
      simpa using (hid.smul_const p).const_add x
    have hf0 : HasFDerivAt f df (x + (0 : ℝ) • p) := by simpa using hf
    have hcomp := hf0.comp_hasDerivAt 0 hray
    simpa only [Function.comp_def, hg p] using hcomp
  rw [armijoStepCond_iff, satisfiesArmijo_iff_of_hasDerivAt hline]
  simp only [hα, true_and, zero_smul, add_zero, smul_dotProduct, smul_eq_mul, mul_assoc]

/-- Backtracking Armijo search over state `(σ₁, σ₂) : ℝ × Bool` (`true` = reset `σ₂ = 1`,
`false` = shrink `σ₂ = 0`) returning `1` when reset and `c * σ₁` when shrinking. -/
def armijoSearch (D : Type*) (c : ℝ) : OptimistixSearch D (ℝ × Bool) :=
  ⟨fun _ σ ↦ if σ.2 then 1 else c * σ.1⟩

/-- Definitional formula for `Optimization.armijoSearch`. -/
theorem armijoSearch_def (D : Type*) (c : ℝ) :
    armijoSearch D c = ⟨fun _ σ ↦ if σ.2 then 1 else c * σ.1⟩ := rfl

@[simp, grind =]
theorem armijoSearch_stepSize (D : Type*) (c : ℝ) (d : D) (σ : ℝ × Bool) :
    (armijoSearch D c).stepSize d σ = if σ.2 then 1 else c * σ.1 := rfl

/-- Next Armijo search state `(s, decide (armijoStepCond f η x d.1 d.2 (stepOf s)))` where
`s = (armijoSearch _ c).stepSize d σ`. -/
noncomputable def armijoNextState {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (c η : ℝ)
    (x : n → ℝ) (d : ℝ × (n → ℝ)) (σ : ℝ × Bool) (stepOf : ℝ → n → ℝ) : ℝ × Bool :=
  let _ := Classical.propDecidable
  let s := (armijoSearch (ℝ × (n → ℝ)) c).stepSize d σ
  (s, decide (armijoStepCond f η x d.1 d.2 (stepOf s)))

/-- Definitional formula for `Optimization.armijoNextState`. -/
theorem armijoNextState_def {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (c η : ℝ)
    (x : n → ℝ) (d : ℝ × (n → ℝ)) (σ : ℝ × Bool) (stepOf : ℝ → n → ℝ) :
    armijoNextState f c η x d σ stepOf =
      let _ := Classical.propDecidable
      let s := (armijoSearch (ℝ × (n → ℝ)) c).stepSize d σ
      (s, decide (armijoStepCond f η x d.1 d.2 (stepOf s))) := rfl

/-- Single outer-loop transition of the flattened Armijo backtracking optimiser for fixed search
direction `p` and gradient map `grad : (n → ℝ) → (n → ℝ)`. At state `(x, σ)`, it evaluates
`s = (armijoSearch _ c).stepSize (f x, grad x) σ` and proposes `δ = s • p`: if `armijoStepCond`
holds, it moves to `x + δ` with `σ' = (s, true)`; otherwise it rejects the iterate change and
keeps `x` with `σ' = (s, false)`. -/
noncomputable def flattenedArmijoOuterStep {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (grad : (n → ℝ) → (n → ℝ)) (c η : ℝ) (p : n → ℝ) :
    (n → ℝ) × (ℝ × Bool) → (n → ℝ) × (ℝ × Bool) :=
  fun ⟨x, σ⟩ ↦
    let _ := Classical.propDecidable
    let d : ℝ × (n → ℝ) := (f x, grad x)
    let s := (armijoSearch (ℝ × (n → ℝ)) c).stepSize d σ
    let δ := s • p
    if armijoStepCond f η x d.1 d.2 δ then (x + δ, (s, true)) else (x, (s, false))

/-- Definitional formula for `Optimization.flattenedArmijoOuterStep`. -/
theorem flattenedArmijoOuterStep_def {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (grad : (n → ℝ) → (n → ℝ)) (c η : ℝ) (p : n → ℝ) (x : n → ℝ) (σ : ℝ × Bool) :
    flattenedArmijoOuterStep f grad c η p (x, σ) =
      let _ := Classical.propDecidable
      let d : ℝ × (n → ℝ) := (f x, grad x)
      let s := (armijoSearch (ℝ × (n → ℝ)) c).stepSize d σ
      let δ := s • p
      if armijoStepCond f η x d.1 d.2 δ then (x + δ, (s, true)) else (x, (s, false)) := rfl

private lemma flattenedArmijoOuterStep_reject {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (grad : (n → ℝ) → (n → ℝ)) (c η : ℝ) (p : n → ℝ) (x : n → ℝ) (σ : ℝ × Bool)
    (hfail : ¬ armijoStepCond f η x (f x) (grad x)
      (((armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) σ) • p)) :
    flattenedArmijoOuterStep f grad c η p (x, σ) =
      (x, ((armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) σ, false)) := by
  classical
  rw [flattenedArmijoOuterStep_def]
  exact ite_eq_right hfail

private lemma flattenedArmijoOuterStep_accept {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (grad : (n → ℝ) → (n → ℝ)) (c η : ℝ) (p : n → ℝ) (x : n → ℝ) (σ : ℝ × Bool)
    (hacc : armijoStepCond f η x (f x) (grad x)
      (((armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) σ) • p)) :
    flattenedArmijoOuterStep f grad c η p (x, σ) =
      (x + ((armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) σ) • p,
        ((armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) σ, true)) := by
  classical
  rw [flattenedArmijoOuterStep_def]
  dsimp only []
  split_ifs
  rfl

private lemma iterate_flattenedArmijoOuterStep_reject_prefix {n : Type*} [Fintype n]
    (f : (n → ℝ) → ℝ) (grad : (n → ℝ) → (n → ℝ)) (c η : ℝ) (p x : n → ℝ) (σ₀ : ℝ) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → ¬ armijoStepCond f η x (f x) (grad x) ((c ^ j) • p)) →
      (flattenedArmijoOuterStep f grad c η p)^[k] (x, (σ₀, true)) =
        match k with
        | 0 => (x, (σ₀, true))
        | k' + 1 => (x, (c ^ k', false)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hfail
    rw [Function.iterate_succ_apply']
    have hprev := ih fun j hj ↦ hfail j (Nat.lt_succ_of_lt hj)
    rw [hprev]
    cases k with
    | zero =>
      have hs : (armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) (σ₀, true) = c ^ 0 := by
        simp [pow_zero]
      have h0 : ¬ armijoStepCond f η x (f x) (grad x) ((c ^ 0) • p) :=
        hfail 0 (Nat.zero_lt_succ 0)
      rw [flattenedArmijoOuterStep_reject f grad c η p x (σ₀, true) (by rwa [hs]), hs]
    | succ k' =>
      have hs : (armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) (c ^ k', false) =
          c ^ (k' + 1) := by
        simp [pow_succ']
      have hk : ¬ armijoStepCond f η x (f x) (grad x) ((c ^ (k' + 1)) • p) :=
        hfail (k' + 1) (Nat.lt_succ_self _)
      rw [flattenedArmijoOuterStep_reject f grad c η p x (c ^ k', false) (by rwa [hs]), hs]

/-- **Exact bilevel-to-flattened Armijo equivalence**: starting from any reset state
`(x, (σ₀, true))` with least accepting backtracking exponent `m`
(`∀ j < m, ¬ armijoStepCond ... ((c ^ j) • p)` and `armijoStepCond ... ((c ^ m) • p)`),
running `m + 1` flattened step-rejection outer transitions lands at the exact classical bilevel
backtracking iterate `(x + (c ^ m) • p, (c ^ m, true))`. -/
theorem iterate_flattenedArmijoOuterStep_eq_accepted {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (grad : (n → ℝ) → (n → ℝ)) (c η : ℝ) (p x : n → ℝ) (σ₀ : ℝ) (m : ℕ)
    (hfail : ∀ j : ℕ, j < m → ¬ armijoStepCond f η x (f x) (grad x) ((c ^ j) • p))
    (hacc : armijoStepCond f η x (f x) (grad x) ((c ^ m) • p)) :
    (flattenedArmijoOuterStep f grad c η p)^[m + 1] (x, (σ₀, true)) =
      (x + (c ^ m) • p, (c ^ m, true)) := by
  rw [Function.iterate_succ_apply',
    iterate_flattenedArmijoOuterStep_reject_prefix f grad c η p x σ₀ m hfail]
  cases m with
  | zero =>
    have hs : (armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) (σ₀, true) = c ^ 0 := by
      simp [pow_zero]
    rw [flattenedArmijoOuterStep_accept f grad c η p x (σ₀, true) (by rwa [hs]), hs]
  | succ m' =>
    have hs : (armijoSearch (ℝ × (n → ℝ)) c).stepSize (f x, grad x) (c ^ m', false) =
        c ^ (m' + 1) := by
      simp [pow_succ']
    rw [flattenedArmijoOuterStep_accept f grad c η p x (c ^ m', false) (by rwa [hs]), hs]

/-- **Finite-step Armijo backtracking termination**: if `f` is Fréchet differentiable at `x` with
gradient `g` (`∀ v, df v = v ⬝ᵥ g`), `p` is a strict descent direction (`p ⬝ᵥ g < 0`), `0 < c < 1`,
and `η < 1`, then there exists `m : ℕ` such that `(c ^ m) • p` satisfies `armijoStepCond`. -/
theorem exists_pow_armijoStepCond {n : Type*} [Fintype n] {f : (n → ℝ) → ℝ}
    {df : (n → ℝ) →L[ℝ] ℝ} {x p g : n → ℝ} (hf : HasFDerivAt f df x)
    (hg : ∀ v, df v = v ⬝ᵥ g) (hdesc : p ⬝ᵥ g < 0) {c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη1 : η < 1) :
    ∃ m : ℕ, armijoStepCond f η x (f x) g ((c ^ m) • p) := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • p)
  have hline : HasDerivAt φ (p ⬝ᵥ g) 0 := by
    have hid : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id (0 : ℝ)
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
      simpa using (hid.smul_const p).const_add x
    have hf0 : HasFDerivAt f df (x + (0 : ℝ) • p) := by simpa using hf
    have hcomp := hf0.comp_hasDerivAt 0 hray
    simpa only [Function.comp_def, hg p] using hcomp
  let ψ : ℝ → ℝ := fun t ↦ φ t - (φ 0 + η * t * (p ⬝ᵥ g))
  have hlin : HasDerivAt (fun t : ℝ ↦ φ 0 + η * t * (p ⬝ᵥ g)) (η * (p ⬝ᵥ g)) 0 := by
    have hid : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id (0 : ℝ)
    have hm : HasDerivAt (fun t : ℝ ↦ (η * (p ⬝ᵥ g)) * t) (η * (p ⬝ᵥ g)) 0 := by
      simpa using hid.const_mul (η * (p ⬝ᵥ g))
    exact (funext fun t ↦ by ring :
      (fun t ↦ φ 0 + η * t * (p ⬝ᵥ g)) = fun t ↦ φ 0 + (η * (p ⬝ᵥ g)) * t) ▸ hm.const_add (φ 0)
  have hψ : HasDerivAt ψ ((1 - η) * (p ⬝ᵥ g)) 0 :=
    (by ring : p ⬝ᵥ g - η * (p ⬝ᵥ g) = (1 - η) * (p ⬝ᵥ g)) ▸ hline.fun_sub hlin
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * ψ t < 0 := by
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    simpa [hψ0, zero_add, smul_eq_mul] using
      hψ.tendsto_slope_zero_right.eventually
        (gt_mem_nhds (mul_neg_of_pos_of_neg (sub_pos.mpr hη1) hdesc))
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  have htend : Tendsto (fun m : ℕ ↦ c ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  have hcm_pos : 0 < c ^ m := pow_pos hc0 m
  have hmul : (c ^ m)⁻¹ * ψ (c ^ m) < 0 := hδ ⟨hcm_pos, hm⟩
  have hψ_neg : ψ (c ^ m) < 0 := by
    rcases mul_neg_iff.mp hmul with ⟨_, hneg⟩ | ⟨hinv_neg, _⟩
    · exact hneg
    · linarith [inv_pos.mpr hcm_pos]
  refine ⟨m, ?_⟩
  rw [armijoStepCond_iff, smul_dotProduct, smul_eq_mul]
  dsimp [ψ, φ] at hψ_neg
  simp only [zero_smul, add_zero] at hψ_neg
  linarith

end ArmijoSearchAndFlattening

/-! ### Section 3: Trust-Region Subproblem, Radius Update `s_TR`, and Discrepancy -/

section TrustRegionAndRatioDiscrepancy

/-- **Interior full-step optimality (`\label{eqn:trust-region}`)**: if `H` is symmetric positive
definite and `‖WithLp.toLp 2 (precondNewtonDir H g)‖ ≤ Δ`, then `precondNewtonDir H g` lies in the
trust-region ball `{p : n → ℝ | ‖WithLp.toLp 2 p‖ ≤ Δ}` and is the **unique** minimizer of the
affine-shifted quadratic model `fun p ↦ f₀ + trQuadModel H g p` on that ball. -/
theorem isMinOn_ball_trQuadModel_precondNewtonDir {n : Type*} [Fintype n] [DecidableEq n]
    (f₀ : ℝ) {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) {Δ : ℝ}
    (hball : ‖WithLp.toLp 2 (precondNewtonDir H g)‖ ≤ Δ) :
    precondNewtonDir H g ∈ {p : n → ℝ | ‖WithLp.toLp 2 p‖ ≤ Δ} ∧
      IsMinOn (fun p ↦ f₀ + trQuadModel H g p) {p : n → ℝ | ‖WithLp.toLp 2 p‖ ≤ Δ}
        (precondNewtonDir H g) ∧
      ∀ p ∈ {p : n → ℝ | ‖WithLp.toLp 2 p‖ ≤ Δ},
        f₀ + trQuadModel H g p = f₀ + trQuadModel H g (precondNewtonDir H g) →
          p = precondNewtonDir H g := by
  refine ⟨hball, fun p _ ↦ ?_, fun p _ hp ↦ ?_⟩
  · change f₀ + trQuadModel H g (precondNewtonDir H g) ≤ f₀ + trQuadModel H g p
    linarith [trQuadModel_precondNewtonDir_le hH g p]
  · exact (trQuadModel_eq_min_iff_eq_precondNewtonDir hH g p).mp (add_left_cancel hp)

/-- Least-element form of interior full-step optimality for `fun p ↦ f₀ + trQuadModel H g p` on the
Euclidean trust-region ball `{p : n → ℝ | ‖WithLp.toLp 2 p‖ ≤ Δ}`. -/
theorem isLeast_image_ball_trQuadModel_precondNewtonDir {n : Type*} [Fintype n] [DecidableEq n]
    (f₀ : ℝ) {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) {Δ : ℝ}
    (hball : ‖WithLp.toLp 2 (precondNewtonDir H g)‖ ≤ Δ) :
    IsLeast ((fun p ↦ f₀ + trQuadModel H g p) '' {p : n → ℝ | ‖WithLp.toLp 2 p‖ ≤ Δ})
      (f₀ + trQuadModel H g (precondNewtonDir H g)) := by
  obtain ⟨hmem, hmin, _⟩ := isMinOn_ball_trQuadModel_precondNewtonDir f₀ hH g hball
  exact ⟨⟨precondNewtonDir H g, hmem, rfl⟩, fun y ⟨p, hp, hy⟩ ↦ hy ▸ hmin hp⟩

/-- Classical trust-region radius update search `s_TR` over state `(σ₁, σ₂) : ℝ × ℝ` with
decrease factor `c₁`, increase factor `c₂`, low cutoff `C₁`, and high cutoff `C₂`: grows `σ₁` to
`c₂ * σ₁` when `C₂ < σ₂`, shrinks to `c₁ * σ₁` when `σ₂ < C₁`, and keeps `σ₁` otherwise. -/
noncomputable def trustRegionRadiusSearch (D : Type*) (c₁ c₂ C₁ C₂ : ℝ) :
    OptimistixSearch D (ℝ × ℝ) :=
  ⟨fun _ σ ↦ if C₂ < σ.2 then c₂ * σ.1 else if σ.2 < C₁ then c₁ * σ.1 else σ.1⟩

/-- Definitional formula for `Optimization.trustRegionRadiusSearch`. -/
theorem trustRegionRadiusSearch_def (D : Type*) (c₁ c₂ C₁ C₂ : ℝ) :
    trustRegionRadiusSearch D c₁ c₂ C₁ C₂ =
      ⟨fun _ σ ↦ if C₂ < σ.2 then c₂ * σ.1 else if σ.2 < C₁ then c₁ * σ.1 else σ.1⟩ := rfl

@[simp, grind =]
theorem trustRegionRadiusSearch_stepSize (D : Type*) (c₁ c₂ C₁ C₂ : ℝ) (d : D) (σ : ℝ × ℝ) :
    (trustRegionRadiusSearch D c₁ c₂ C₁ C₂).stepSize d σ =
      if C₂ < σ.2 then c₂ * σ.1 else if σ.2 < C₁ then c₁ * σ.1 else σ.1 := rfl

/-- Literal trust-region ratio as printed in Section 3.2 of the paper, with `+` in the
denominator: `(f x - f (x + δ)) / ((f x + trQuadModel H g 0) + (f x + trQuadModel H g δ))`. -/
noncomputable def paperTrustRegionRatio {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (x g : n → ℝ) (H : Matrix n n ℝ) (δ : n → ℝ) : ℝ :=
  (f x - f (x + δ)) / ((f x + trQuadModel H g 0) + (f x + trQuadModel H g δ))

/-- Definitional formula for `Optimization.paperTrustRegionRatio`. -/
theorem paperTrustRegionRatio_def {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (x g : n → ℝ) (H : Matrix n n ℝ) (δ : n → ℝ) :
    paperTrustRegionRatio f x g H δ =
      (f x - f (x + δ)) / ((f x + trQuadModel H g 0) + (f x + trQuadModel H g δ)) := rfl

/-- Standard Conn–Gould–Toint trust-region ratio with `-` in the denominator:
`(f x - f (x + δ)) / ((f x + trQuadModel H g 0) - (f x + trQuadModel H g δ))`. -/
noncomputable def connTrustRegionRatio {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (x g : n → ℝ) (H : Matrix n n ℝ) (δ : n → ℝ) : ℝ :=
  (f x - f (x + δ)) / ((f x + trQuadModel H g 0) - (f x + trQuadModel H g δ))

/-- Definitional formula for `Optimization.connTrustRegionRatio`. -/
theorem connTrustRegionRatio_def {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (x g : n → ℝ) (H : Matrix n n ℝ) (δ : n → ℝ) :
    connTrustRegionRatio f x g H δ =
      (f x - f (x + δ)) / ((f x + trQuadModel H g 0) - (f x + trQuadModel H g δ)) := rfl

/-- Exact identification of `connTrustRegionRatio f x g H δ` with the predicted-decrease quotient
`(f x - f (x + δ)) / trPredDec H g δ`. -/
theorem connTrustRegionRatio_eq_div_trPredDec {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ)
    (x g : n → ℝ) (H : Matrix n n ℝ) (δ : n → ℝ) :
    connTrustRegionRatio f x g H δ = (f x - f (x + δ)) / trPredDec H g δ := by
  rw [connTrustRegionRatio_def, trQuadModel_zero, add_zero, sub_add_cancel_left, trPredDec_def]

/-- Whenever `f` matches its local quadratic model at `x + δ` and `trPredDec H g δ ≠ 0`, the
standard ratio `connTrustRegionRatio f x g H δ` equals `1`. -/
theorem connTrustRegionRatio_eq_one_of_exact_quad {n : Type*} [Fintype n] {f : (n → ℝ) → ℝ}
    {x g : n → ℝ} {H : Matrix n n ℝ} {δ : n → ℝ}
    (hquad : f (x + δ) = f x + trQuadModel H g δ) (hdec : trPredDec H g δ ≠ 0) :
    connTrustRegionRatio f x g H δ = 1 := by
  rw [connTrustRegionRatio_eq_div_trPredDec, hquad, sub_add_cancel_left, ← trPredDec_def,
    div_self hdec]

/-- **Trust-region ratio discrepancy witness on `Fin 2 → ℝ`**: on the strictly convex quadratic
`f z = (1 / 2) * (z 0 ^ 2 + z 1 ^ 2) + 10` at `x = ![2, 0]` with exact gradient `g = ![2, 0]`,
exact SPD Hessian `H = 1`, exact Newton step `δ = precondNewtonDir H g = ![-2, 0]`, and standard
parameters `c₁ = 1 / 4`, `c₂ = 2`, `C₁ = 1 / 4`, `C₂ = 3 / 4`, `σ₁ = 2`:
1. The quadratic model is exact everywhere (`∀ p, f (x + p) = f x + trQuadModel H g p`),
2. The printed denominator `(f x + trQuadModel H g 0) + (f x + trQuadModel H g δ) = 22 ≠ 0`,
3. Yet `paperTrustRegionRatio f x g H δ = 1 / 11 < C₁` shrinks the radius to `1 / 2 < 2`,
4. Whereas `connTrustRegionRatio f x g H δ = 1 > C₂` expands the radius to `4 > 2`. -/
theorem paperTrustRegionRatio_exact_quad_shrinks_counterexample :
    let f : (Fin 2 → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) + 10
    let x : Fin 2 → ℝ := ![2, 0]
    let g : Fin 2 → ℝ := ![2, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let δ : Fin 2 → ℝ := precondNewtonDir H g
    let c₁ : ℝ := 1 / 4
    let c₂ : ℝ := 2
    let C₁ : ℝ := 1 / 4
    let C₂ : ℝ := 3 / 4
    let σ₁ : ℝ := 2
    H.PosDef ∧
      (∀ p : Fin 2 → ℝ, f (x + p) = f x + trQuadModel H g p) ∧
      (f x + trQuadModel H g 0) + (f x + trQuadModel H g δ) = 22 ∧
      paperTrustRegionRatio f x g H δ = 1 / 11 ∧
      paperTrustRegionRatio f x g H δ < C₁ ∧
      (trustRegionRadiusSearch Unit c₁ c₂ C₁ C₂).stepSize ()
        (σ₁, paperTrustRegionRatio f x g H δ) = 1 / 2 ∧
      connTrustRegionRatio f x g H δ = 1 ∧
      C₂ < connTrustRegionRatio f x g H δ ∧
      (trustRegionRadiusSearch Unit c₁ c₂ C₁ C₂).stepSize ()
        (σ₁, connTrustRegionRatio f x g H δ) = 4 := by
  intro f x g H δ c₁ c₂ C₁ C₂ σ₁
  have hH : H.PosDef := Matrix.PosDef.one
  have hδ : δ = ![-2, 0] := by
    dsimp [δ, H, g]
    rw [precondNewtonDir_one]
    ext i
    fin_cases i <;> norm_num
  have hexact : ∀ p : Fin 2 → ℝ, f (x + p) = f x + trQuadModel H g p := by
    intro p
    simp only [f, x, g, H, trQuadModel_def, Pi.add_apply, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdenom : (f x + trQuadModel H g 0) + (f x + trQuadModel H g δ) = 22 := by
    rw [← hexact 0, ← hexact δ, add_zero, hδ]
    simp only [f, x, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hfx : f x = 12 := by
    simp only [f, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hfxδ : f (x + δ) = 10 := by
    rw [hδ]
    simp only [f, x, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpaper : paperTrustRegionRatio f x g H δ = 1 / 11 := by
    rw [paperTrustRegionRatio_def, hdenom, hfx, hfxδ]
    norm_num
  have hdec : trPredDec H g δ ≠ 0 := by
    rw [trPredDec_def]
    have hm := hexact δ
    rw [hfx, hfxδ] at hm
    linarith
  have hconn : connTrustRegionRatio f x g H δ = 1 :=
    connTrustRegionRatio_eq_one_of_exact_quad (hexact δ) hdec
  refine ⟨hH, hexact, hdenom, hpaper, ?_, ?_, hconn, ?_, ?_⟩
  · rw [hpaper]; dsimp [C₁]; norm_num
  · rw [trustRegionRadiusSearch_stepSize, hpaper]
    dsimp [c₁, c₂, C₁, C₂, σ₁]
    norm_num
  · rw [hconn]; dsimp [C₂]; norm_num
  · rw [trustRegionRadiusSearch_stepSize, hconn]
    dsimp [c₁, c₂, C₁, C₂, σ₁]
    norm_num

/-- For a symmetric positive definite curvature matrix `H`, nonzero gradient `g ≠ 0`, and any
Moré–Sorensen KKT solution `(p, lam)` on a ball of radius `Δ`, the predicted decrease
`trPredDec H g p` is strictly positive, so `connTrustRegionRatio` has a strictly positive
denominator. -/
theorem trPredDec_pos_of_isTrBallKKT {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.PosDef) {g : n → ℝ} (hg : g ≠ 0) {Δ : ℝ} {p : n → ℝ} {lam : ℝ}
    (hKKT : IsTrBallKKT H g Δ p lam) :
    0 < trPredDec H g p :=
  (trPredDec_pos_iff_of_isTrBallKKT hH hKKT).mpr hg

end TrustRegionAndRatioDiscrepancy

/-! ### Section 4: Powell Dogleg Descent and `HybridMinimiser` -/

section PowellDoglegAndHybridMinimiser

/-- Unconstrained Cauchy steepest-descent step `-(g ⬝ᵥ g / g ⬝ᵥ (H *ᵥ g)) • g` minimizing
`trQuadModel H g` along the ray `t ↦ -t • g`. -/
noncomputable def steepestQuadStep {n : Type*} [Fintype n] (H : Matrix n n ℝ) (g : n → ℝ) :
    n → ℝ :=
  -((g ⬝ᵥ g / g ⬝ᵥ (H *ᵥ g)) • g)

/-- Definitional formula for `Optimization.steepestQuadStep`. -/
theorem steepestQuadStep_def {n : Type*} [Fintype n] (H : Matrix n n ℝ) (g : n → ℝ) :
    steepestQuadStep H g = -((g ⬝ᵥ g / g ⬝ᵥ (H *ᵥ g)) • g) := rfl

@[simp, grind =]
theorem steepestQuadStep_apply {n : Type*} [Fintype n] (H : Matrix n n ℝ) (g : n → ℝ) (i : n) :
    steepestQuadStep H g i = -((g ⬝ᵥ g / g ⬝ᵥ (H *ᵥ g)) * g i) := rfl

@[simp]
theorem steepestQuadStep_zero_grad {n : Type*} [Fintype n] (H : Matrix n n ℝ) :
    steepestQuadStep H 0 = 0 := by
  simp [steepestQuadStep_def]

/-- Piecewise-linear Powell dogleg curve interpolating from `0` (`τ = 0`) to `u` (`τ = 1`) and
from `u` (`τ = 1`) to `c` (`τ = 2`). -/
noncomputable def powellDoglegCurve {E : Type*} [AddCommGroup E] [Module ℝ E] (u c : E)
    (τ : ℝ) : E :=
  if τ ≤ 1 then τ • u else u + (τ - 1) • (c - u)

/-- Definitional formula for `Optimization.powellDoglegCurve`. -/
theorem powellDoglegCurve_def {E : Type*} [AddCommGroup E] [Module ℝ E] (u c : E) (τ : ℝ) :
    powellDoglegCurve u c τ = if τ ≤ 1 then τ • u else u + (τ - 1) • (c - u) := rfl

@[simp, grind =]
theorem powellDoglegCurve_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (u c : E) :
    powellDoglegCurve u c 0 = 0 := by
  simp [powellDoglegCurve_def]

@[simp, grind =]
theorem powellDoglegCurve_one {E : Type*} [AddCommGroup E] [Module ℝ E] (u c : E) :
    powellDoglegCurve u c 1 = u := by
  simp [powellDoglegCurve_def]

@[simp, grind =]
theorem powellDoglegCurve_two {E : Type*} [AddCommGroup E] [Module ℝ E] (u c : E) :
    powellDoglegCurve u c 2 = c := by
  simp [powellDoglegCurve_def]
  norm_num

private lemma powellDoglegCurve_of_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u c : E) {τ : ℝ} (hτ : τ ≤ 1) :
    powellDoglegCurve u c τ = τ • u := by
  rw [powellDoglegCurve_def]
  split_ifs
  rfl

private lemma powellDoglegCurve_of_one_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u c : E) {τ : ℝ} (hτ : 1 ≤ τ) :
    powellDoglegCurve u c τ = u + (τ - 1) • (c - u) := by
  rcases hτ.eq_or_lt with rfl | hlt
  · simp
  · rw [powellDoglegCurve_def, ite_eq_right hlt.not_ge]

private lemma norm_toLp_two_sq' {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, pow_two]

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  rw [← norm_toLp_two_sq']
  have hne : WithLp.toLp 2 v ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ n ↦ z i) h0
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

private lemma quad_pos_of_posDef {n : Type*} [Fintype n] {H : Matrix n n ℝ} (hH : H.PosDef)
    {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (H *ᵥ v) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv

/-- **Key Powell dogleg inner-product inequality**: for `H.PosDef`, the steepest-descent Cauchy
step `u = steepestQuadStep H g` and full Newton step `c = precondNewtonDir H g` satisfy
`0 ≤ u ⬝ᵥ (c - u)` (via Cauchy–Schwarz in the `H`-inner product). -/
theorem dotProduct_steepestQuadStep_sub_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) :
    0 ≤ steepestQuadStep H g ⬝ᵥ (precondNewtonDir H g - steepestQuadStep H g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have hDet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
    have hg_pos : 0 < g ⬝ᵥ g := dotProduct_self_pos_of_ne_zero hg
    have hcurv_pos : 0 < g ⬝ᵥ (H *ᵥ g) := quad_pos_of_posDef hH hg
    have hcs := sq_dotProduct_mulVec_le_of_posDef hH g (H⁻¹ *ᵥ g)
    have hHinv : H *ᵥ (H⁻¹ *ᵥ g) = g := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv H hDet, one_mulVec]
    have hinv_cs : (g ⬝ᵥ g) ^ 2 ≤ (g ⬝ᵥ (H *ᵥ g)) * (g ⬝ᵥ (H⁻¹ *ᵥ g)) := by
      rw [hHinv, dotProduct_comm (H⁻¹ *ᵥ g) g] at hcs
      exact hcs
    set α : ℝ := g ⬝ᵥ g / g ⬝ᵥ (H *ᵥ g)
    have hα_pos : 0 < α := div_pos hg_pos hcurv_pos
    have hdiff_nonneg : 0 ≤ α * (g ⬝ᵥ (H⁻¹ *ᵥ g) - α * (g ⬝ᵥ g)) := by
      refine mul_nonneg hα_pos.le (sub_nonneg.mpr ?_)
      dsimp only [α]
      rw [div_mul_eq_mul_div, ← sq, div_le_iff₀ hcurv_pos]
      simpa only [mul_comm (g ⬝ᵥ (H⁻¹ *ᵥ g))] using hinv_cs
    have hrew : steepestQuadStep H g ⬝ᵥ (precondNewtonDir H g - steepestQuadStep H g) =
        α * (g ⬝ᵥ (H⁻¹ *ᵥ g) - α * (g ⬝ᵥ g)) := by
      rw [steepestQuadStep_def, precondNewtonDir_def, dotProduct_sub, neg_dotProduct,
        neg_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul]
      dsimp only [α]
      ring
    rwa [hrew]

/-- For `H.PosDef`, the Euclidean norm of `steepestQuadStep H g` never exceeds the Euclidean norm
of the full Newton step `precondNewtonDir H g`. -/
theorem norm_steepestQuadStep_le_precondNewtonDir {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) :
    ‖WithLp.toLp 2 (steepestQuadStep H g)‖ ≤ ‖WithLp.toLp 2 (precondNewtonDir H g)‖ := by
  set u := steepestQuadStep H g
  set c := precondNewtonDir H g
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 c‖ ^ 2 := by
    rw [norm_toLp_two_sq', norm_toLp_two_sq']
    have hsplit : c ⬝ᵥ c - u ⬝ᵥ u = (c - u) ⬝ᵥ (c - u) + 2 * (u ⬝ᵥ (c - u)) := by
      simp only [sub_dotProduct, dotProduct_sub]
      rw [dotProduct_comm c u]
      ring
    have h1 : 0 ≤ (c - u) ⬝ᵥ (c - u) := by
      rw [← norm_toLp_two_sq']
      exact sq_nonneg _
    have h2 : 0 ≤ u ⬝ᵥ (c - u) := dotProduct_steepestQuadStep_sub_nonneg hH g
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 u), norm_nonneg (WithLp.toLp 2 c)]

/-- **Euclidean norm monotonicity along the Powell dogleg curve**: for `H.PosDef` and
`0 ≤ τ₁ ≤ τ₂ ≤ 2`, `‖powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ₁‖ ≤
‖powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ₂‖`. -/
theorem norm_powellDoglegCurve_mono {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) {τ₁ τ₂ : ℝ}
    (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ 2) :
    ‖WithLp.toLp 2 (powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ₁)‖ ≤
      ‖WithLp.toLp 2 (powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ₂)‖ := by
  set u := steepestQuadStep H g
  set c := precondNewtonDir H g
  have hseg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ‖WithLp.toLp 2 (u + a • (c - u))‖ ≤ ‖WithLp.toLp 2 (u + b • (c - u))‖ := by
    intro a b ha hab _
    have hsq : ‖WithLp.toLp 2 (u + a • (c - u))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (u + b • (c - u))‖ ^ 2 := by
      rw [norm_toLp_two_sq', norm_toLp_two_sq']
      have hquad : ∀ t : ℝ, (u + t • (c - u)) ⬝ᵥ (u + t • (c - u)) =
          u ⬝ᵥ u + 2 * t * (u ⬝ᵥ (c - u)) + t ^ 2 * ((c - u) ⬝ᵥ (c - u)) := fun t ↦ by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm (c - u) u]
        ring
      rw [hquad a, hquad b]
      have hd : 0 ≤ u ⬝ᵥ (c - u) := dotProduct_steepestQuadStep_sub_nonneg hH g
      have hcu : 0 ≤ (c - u) ⬝ᵥ (c - u) := by
        rw [← norm_toLp_two_sq']
        exact sq_nonneg _
      have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (u + a • (c - u))),
      norm_nonneg (WithLp.toLp 2 (u + b • (c - u)))]
  have hray : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ‖WithLp.toLp 2 (a • u)‖ ≤ ‖WithLp.toLp 2 (b • u)‖ := by
    intro a b ha hab _
    change ‖a • WithLp.toLp 2 u‖ ≤ ‖b • WithLp.toLp 2 u‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (ha.trans hab)]
    exact mul_le_mul_of_nonneg_right hab (norm_nonneg _)
  rcases le_total τ₂ 1 with hτ2 | hτ2
  · rw [powellDoglegCurve_of_le_one u c (h12.trans hτ2), powellDoglegCurve_of_le_one u c hτ2]
    exact hray τ₁ τ₂ h1 h12 hτ2
  · rcases le_total τ₁ 1 with hτ1 | hτ1
    · rw [powellDoglegCurve_of_le_one u c hτ1, powellDoglegCurve_of_one_le u c hτ2]
      have h_le_u : ‖WithLp.toLp 2 (τ₁ • u)‖ ≤ ‖WithLp.toLp 2 u‖ := by
        simpa using hray τ₁ 1 h1 hτ1 le_rfl
      have hu_le : ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 (u + (τ₂ - 1) • (c - u))‖ := by
        simpa using hseg 0 (τ₂ - 1) le_rfl (sub_nonneg.mpr hτ2) (by linarith)
      exact h_le_u.trans hu_le
    · rw [powellDoglegCurve_of_one_le u c hτ1, powellDoglegCurve_of_one_le u c hτ2]
      exact hseg (τ₁ - 1) (τ₂ - 1) (sub_nonneg.mpr hτ1) (by linarith) (by linarith)

/-- **Quadratic-model decrease along the Powell dogleg curve**: for `H.PosDef` and
`0 ≤ τ₁ ≤ τ₂ ≤ 2`, `trQuadModel H g` is antitone along `powellDoglegCurve (steepestQuadStep H g)
(precondNewtonDir H g)` on `[0, 2]`. -/
theorem trQuadModel_powellDoglegCurve_anti {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) {τ₁ τ₂ : ℝ}
    (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ 2) :
    trQuadModel H g (powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ₂) ≤
      trQuadModel H g (powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ₁) := by
  by_cases hg : g = 0
  · have hu0 : steepestQuadStep H 0 = 0 := steepestQuadStep_zero_grad H
    have hc0 : precondNewtonDir H 0 = 0 := precondNewtonDir_zero_right H
    have hcurve0 : ∀ τ : ℝ, powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ = 0 :=
      fun τ ↦ by
        rw [hg, hu0, hc0, powellDoglegCurve_def]
        split_ifs <;> simp
    rw [hcurve0 τ₁, hcurve0 τ₂]
  · set u := steepestQuadStep H g
    set c := precondNewtonDir H g
    have hDet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
    have hg_pos : 0 < g ⬝ᵥ g := dotProduct_self_pos_of_ne_zero hg
    have hcurv_pos : 0 < g ⬝ᵥ (H *ᵥ g) := quad_pos_of_posDef hH hg
    have hray_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        trQuadModel H g (b • u) ≤ trQuadModel H g (a • u) := by
      intro a b ha hab hb1
      have hqm : ∀ t : ℝ, trQuadModel H g (t • u) =
          -(t - t ^ 2 / 2) * ((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g))) := fun t ↦ by
        rw [trQuadModel_smul]
        have hgu : g ⬝ᵥ u = -((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g))) := by
          dsimp only [u]
          rw [steepestQuadStep_def, dotProduct_neg, dotProduct_smul, smul_eq_mul]
          ring
        have huHu : u ⬝ᵥ (H *ᵥ u) = (g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g)) := by
          dsimp only [u]
          rw [steepestQuadStep_def, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
            mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hne : g ⬝ᵥ (H *ᵥ g) ≠ 0 := hcurv_pos.ne'
          field_simp [hne]
        rw [hgu, huHu]
        ring
      rw [hqm a, hqm b]
      have hcoeff : 0 ≤ (g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g)) :=
        div_nonneg (sq_nonneg _) hcurv_pos.le
      have hpoly : a - a ^ 2 / 2 ≤ b - b ^ 2 / 2 := by
        have hdiff : (b - b ^ 2 / 2) - (a - a ^ 2 / 2) = (b - a) * (1 - (a + b) / 2) := by ring
        have h1ab : 0 ≤ 1 - (a + b) / 2 := by linarith
        linarith [mul_nonneg (sub_nonneg.mpr hab) h1ab]
      nlinarith
    have hseg_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        trQuadModel H g (u + b • (c - u)) ≤ trQuadModel H g (u + a • (c - u)) := by
      intro a b ha hab hb1
      have hcompl : ∀ t : ℝ, trQuadModel H g (u + t • (c - u)) =
          trQuadModel H g c + (1 / 2 : ℝ) * (1 - t) ^ 2 * ((c - u) ⬝ᵥ (H *ᵥ (c - u))) := by
        intro t
        rw [trQuadModel_eq_complSq hH.isHermitian.isSymm hDet]
        have hsub : u + t • (c - u) - c = (t - 1) • (c - u) := by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsub, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← trQuadModel_precondNewtonDir hDet g]
        ring
      rw [hcompl a, hcompl b]
      have hquad_nn : 0 ≤ (c - u) ⬝ᵥ (H *ᵥ (c - u)) := by
        simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (c - u)
      have hsq : (1 - b) ^ 2 ≤ (1 - a) ^ 2 := by nlinarith
      nlinarith
    rcases le_total τ₂ 1 with hτ2 | hτ2
    · rw [powellDoglegCurve_of_le_one u c (h12.trans hτ2), powellDoglegCurve_of_le_one u c hτ2]
      exact hray_anti τ₁ τ₂ h1 h12 hτ2
    · rcases le_total τ₁ 1 with hτ1 | hτ1
      · rw [powellDoglegCurve_of_le_one u c hτ1, powellDoglegCurve_of_one_le u c hτ2]
        have h1u : trQuadModel H g u ≤ trQuadModel H g (τ₁ • u) := by
          simpa using hray_anti τ₁ 1 h1 hτ1 le_rfl
        have h2u : trQuadModel H g (u + (τ₂ - 1) • (c - u)) ≤ trQuadModel H g u := by
          simpa using hseg_anti 0 (τ₂ - 1) le_rfl (sub_nonneg.mpr hτ2) (by linarith)
        exact h2u.trans h1u
      · rw [powellDoglegCurve_of_one_le u c hτ1, powellDoglegCurve_of_one_le u c hτ2]
        exact hseg_anti (τ₁ - 1) (τ₂ - 1) (sub_nonneg.mpr hτ1) (by linarith) (by linarith)

/-- Powell dogleg trust-region step on `n → ℝ` for curvature matrix `H`, gradient `g`, and
radius `Δ`:
- `0` when `Δ ≤ 0`;
- full Newton step `c = precondNewtonDir H g` when `‖c‖ ≤ Δ`;
- scaled Cauchy step `(Δ / ‖u‖) • u` when `Δ ≤ ‖u‖` (`u = steepestQuadStep H g`);
- otherwise the exact boundary point `u + t • (c - u)` (`t ∈ (0, 1)`) of Euclidean norm `Δ`. -/
noncomputable def powellDoglegStep {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (g : n → ℝ) (Δ : ℝ) : n → ℝ :=
  let u := steepestQuadStep H g
  let c := precondNewtonDir H g
  if Δ ≤ 0 then 0
  else if ‖WithLp.toLp 2 c‖ ≤ Δ then c
  else if Δ ≤ ‖WithLp.toLp 2 u‖ then (Δ / ‖WithLp.toLp 2 u‖) • u
  else
    let a := u ⬝ᵥ (c - u)
    let b := (c - u) ⬝ᵥ (c - u)
    let t := (-a + Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u))) / b
    u + t • (c - u)

/-- Definitional formula for `Optimization.powellDoglegStep`. -/
theorem powellDoglegStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (g : n → ℝ) (Δ : ℝ) :
    powellDoglegStep H g Δ =
      let u := steepestQuadStep H g
      let c := precondNewtonDir H g
      if Δ ≤ 0 then 0
      else if ‖WithLp.toLp 2 c‖ ≤ Δ then c
      else if Δ ≤ ‖WithLp.toLp 2 u‖ then (Δ / ‖WithLp.toLp 2 u‖) • u
      else
        let a := u ⬝ᵥ (c - u)
        let b := (c - u) ⬝ᵥ (c - u)
        let t := (-a + Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u))) / b
        u + t • (c - u) := rfl

private lemma powellDoglegStep_of_nonpos {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (g : n → ℝ) {Δ : ℝ} (hΔ0 : Δ ≤ 0) :
    powellDoglegStep H g Δ = 0 := by
  rw [powellDoglegStep_def]
  dsimp only []
  split_ifs
  rfl

private lemma powellDoglegStep_of_le_newton {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (g : n → ℝ) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hc : ‖WithLp.toLp 2 (precondNewtonDir H g)‖ ≤ Δ) :
    powellDoglegStep H g Δ = precondNewtonDir H g := by
  rw [powellDoglegStep_def]
  dsimp only []
  split_ifs with h1
  · linarith
  · rfl

private lemma powellDoglegStep_of_le_cauchy {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (g : n → ℝ) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hc : Δ < ‖WithLp.toLp 2 (precondNewtonDir H g)‖)
    (hu : Δ ≤ ‖WithLp.toLp 2 (steepestQuadStep H g)‖) :
    powellDoglegStep H g Δ =
      (Δ / ‖WithLp.toLp 2 (steepestQuadStep H g)‖) • steepestQuadStep H g := by
  rw [powellDoglegStep_def]
  dsimp only []
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private lemma powellDoglegStep_of_cauchy_lt {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (g : n → ℝ) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hc : Δ < ‖WithLp.toLp 2 (precondNewtonDir H g)‖)
    (hu : ‖WithLp.toLp 2 (steepestQuadStep H g)‖ < Δ) :
    powellDoglegStep H g Δ =
      let u := steepestQuadStep H g
      let c := precondNewtonDir H g
      let a := u ⬝ᵥ (c - u)
      let b := (c - u) ⬝ᵥ (c - u)
      let t := (-a + Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u))) / b
      u + t • (c - u) := by
  rw [powellDoglegStep_def]
  dsimp only []
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · linarith
  · rfl

private lemma powellDoglegStep_eq_curve {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 2 ∧
      powellDoglegStep H g Δ = powellDoglegCurve (steepestQuadStep H g) (precondNewtonDir H g) τ ∧
      (0 < Δ → g ≠ 0 → 0 < τ) ∧
      ‖WithLp.toLp 2 (powellDoglegStep H g Δ)‖ = min Δ ‖WithLp.toLp 2 (precondNewtonDir H g)‖ := by
  set u := steepestQuadStep H g
  set c := precondNewtonDir H g
  by_cases hΔ0 : Δ ≤ 0
  · have hΔ_eq : Δ = 0 := le_antisymm hΔ0 hΔ
    refine ⟨0, le_rfl, by norm_num, ?_, fun hpos _ ↦ (lt_irrefl 0 (hΔ_eq ▸ hpos)).elim, ?_⟩
    · rw [powellDoglegStep_of_nonpos H g hΔ0, powellDoglegCurve_zero]
    · rw [powellDoglegStep_of_nonpos H g hΔ0, hΔ_eq, min_eq_left (norm_nonneg _),
        WithLp.toLp_zero, norm_zero]
  · have hΔ_pos : 0 < Δ := lt_of_not_ge hΔ0
    by_cases hc : ‖WithLp.toLp 2 c‖ ≤ Δ
    · refine ⟨2, by norm_num, le_rfl, ?_, fun _ _ ↦ by norm_num, ?_⟩
      · rw [powellDoglegStep_of_le_newton H g hΔ_pos hc, powellDoglegCurve_two]
      · rw [powellDoglegStep_of_le_newton H g hΔ_pos hc, min_eq_right hc]
    · have hc_lt : Δ < ‖WithLp.toLp 2 c‖ := lt_of_not_ge hc
      by_cases hu : Δ ≤ ‖WithLp.toLp 2 u‖
      · have hu_pos : 0 < ‖WithLp.toLp 2 u‖ := hΔ_pos.trans_le hu
        have hτ1 : Δ / ‖WithLp.toLp 2 u‖ ≤ 1 := (div_le_one hu_pos).mpr hu
        refine ⟨Δ / ‖WithLp.toLp 2 u‖, div_nonneg hΔ hu_pos.le, hτ1.trans (by norm_num), ?_,
          fun _ _ ↦ div_pos hΔ_pos hu_pos, ?_⟩
        · rw [powellDoglegStep_of_le_cauchy H g hΔ_pos hc_lt hu,
            powellDoglegCurve_of_le_one u c hτ1]
        · rw [powellDoglegStep_of_le_cauchy H g hΔ_pos hc_lt hu, min_eq_left hc_lt.le]
          change ‖(Δ / ‖WithLp.toLp 2 u‖) • WithLp.toLp 2 u‖ = Δ
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hΔ hu_pos.le),
            div_mul_cancel₀ Δ hu_pos.ne']
      · have hu_lt : ‖WithLp.toLp 2 u‖ < Δ := lt_of_not_ge hu
        set a : ℝ := u ⬝ᵥ (c - u)
        set b : ℝ := (c - u) ⬝ᵥ (c - u)
        have ha : 0 ≤ a := dotProduct_steepestQuadStep_sub_nonneg hH g
        have hcu_ne : c - u ≠ 0 := by
          intro h0
          have heq : c = u := sub_eq_zero.mp h0
          rw [heq] at hc_lt
          linarith
        have hb_pos : 0 < b := dotProduct_self_pos_of_ne_zero hcu_ne
        have hnorm_u_sq : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := (norm_toLp_two_sq' u).symm
        have hnorm_c_sq : c ⬝ᵥ c = ‖WithLp.toLp 2 c‖ ^ 2 := (norm_toLp_two_sq' c).symm
        have hΔ_sq : u ⬝ᵥ u < Δ ^ 2 := by
          rw [hnorm_u_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 u)]
        have hc_sq : Δ ^ 2 < c ⬝ᵥ c := by
          rw [hnorm_c_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 c)]
        have hc_decomp : c ⬝ᵥ c = u ⬝ᵥ u + 2 * a + b := by
          dsimp only [a, b]
          simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm c u]
          ring
        have hdisc_pos : 0 < a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u) := by
          have hp1 : 0 ≤ a ^ 2 := sq_nonneg a
          have hp2 : 0 < b * (Δ ^ 2 - u ⬝ᵥ u) := mul_pos hb_pos (sub_pos.mpr hΔ_sq)
          linarith
        set t : ℝ := (-a + Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u))) / b
        have ht_pos : 0 < t := by
          have hsqrt_gt : a < Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u)) := by
            have hlt_sq : Real.sqrt (a ^ 2) ^ 2 < a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u) := by
              rw [Real.sq_sqrt (sq_nonneg a)]
              linarith [mul_pos hb_pos (sub_pos.mpr hΔ_sq)]
            calc
              a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
              _ < Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u)) :=
                Real.sqrt_lt_sqrt (sq_nonneg a) (by
                  rw [Real.sq_sqrt (sq_nonneg a)] at hlt_sq
                  exact hlt_sq)
          exact div_pos (by linarith) hb_pos
        have ht_lt_one : t < 1 := by
          have hsum : a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u) < (a + b) ^ 2 := by
            have hcmp : (a + b) ^ 2 - (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u)) =
                b * (c ⬝ᵥ c - Δ ^ 2) := by
              rw [hc_decomp]
              ring
            linarith [mul_pos hb_pos (sub_pos.mpr hc_sq)]
          have hsqrt_lt : Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u)) < a + b := by
            have hab_pos : 0 ≤ a + b := by linarith
            rw [← Real.sqrt_sq hab_pos]
            exact Real.sqrt_lt_sqrt hdisc_pos.le hsum
          dsimp only [t]
          rw [div_lt_one hb_pos]
          linarith
        have hquad_t : b * t ^ 2 + 2 * a * t + (u ⬝ᵥ u - Δ ^ 2) = 0 := by
          have hsq : Real.sqrt (a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u)) ^ 2 =
              a ^ 2 + b * (Δ ^ 2 - u ⬝ᵥ u) := Real.sq_sqrt hdisc_pos.le
          dsimp only [t]
          field_simp [hb_pos.ne']
          linear_combination hsq
        have hnorm_step_sq : ‖WithLp.toLp 2 (u + t • (c - u))‖ ^ 2 = Δ ^ 2 := by
          rw [norm_toLp_two_sq']
          have hdot_expand : (u + t • (c - u)) ⬝ᵥ (u + t • (c - u)) =
              u ⬝ᵥ u + 2 * a * t + b * t ^ 2 := by
            dsimp only [a, b]
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, dotProduct_comm (c - u) u]
            ring
          rw [hdot_expand]
          linarith
        have hstep_eq : powellDoglegStep H g Δ = u + t • (c - u) :=
          powellDoglegStep_of_cauchy_lt H g hΔ_pos hc_lt hu_lt
        refine ⟨1 + t, by linarith, by linarith, ?_, fun _ _ ↦ by linarith, ?_⟩
        · rw [hstep_eq, powellDoglegCurve_of_one_le u c (by linarith)]
          simp only [add_sub_cancel_left]
        · rw [hstep_eq, min_eq_left hc_lt.le]
          nlinarith [norm_nonneg (WithLp.toLp 2 (u + t • (c - u)))]

/-- **Trust-region ball feasibility**: for symmetric positive definite `H` and `0 ≤ Δ`,
`‖WithLp.toLp 2 (powellDoglegStep H g Δ)‖ ≤ Δ`. -/
theorem norm_powellDoglegStep_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.PosDef) (g : n → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖WithLp.toLp 2 (powellDoglegStep H g Δ)‖ ≤ Δ := by
  obtain ⟨_, _, _, _, _, hnorm⟩ := powellDoglegStep_eq_curve hH g hΔ
  rw [hnorm]
  exact min_le_left _ _

/-- **Quadratic-model nonpositivity**: for `H.PosDef` and `0 ≤ Δ`, the dogleg step achieves
nonpositive quadratic model value `trQuadModel H g (powellDoglegStep H g Δ) ≤ 0`. -/
theorem trQuadModel_powellDoglegStep_le_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    trQuadModel H g (powellDoglegStep H g Δ) ≤ 0 := by
  obtain ⟨τ, hτ0, hτ2, hcurve, _, _⟩ := powellDoglegStep_eq_curve hH g hΔ
  rw [hcurve]
  have hanti := trQuadModel_powellDoglegCurve_anti hH g le_rfl hτ0 hτ2
  rwa [powellDoglegCurve_zero, trQuadModel_zero] at hanti

/-- **Strict quadratic-model decrease**: for `H.PosDef`, `0 < Δ`, and `g ≠ 0`,
`trQuadModel H g (powellDoglegStep H g Δ) < 0`. -/
theorem trQuadModel_powellDoglegStep_lt_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) {g : n → ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    trQuadModel H g (powellDoglegStep H g Δ) < 0 := by
  obtain ⟨τ, hτ0, hτ2, hcurve, hτpos, _⟩ := powellDoglegStep_eq_curve hH g hΔ.le
  rw [hcurve]
  have hτ_gt : 0 < τ := hτpos hΔ hg
  set τ₀ : ℝ := min τ 1
  have hτ0_pos : 0 < τ₀ := lt_min hτ_gt zero_lt_one
  have hτ0_le1 : τ₀ ≤ 1 := min_le_right _ _
  have hτ0_leτ : τ₀ ≤ τ := min_le_left _ _
  have hanti := trQuadModel_powellDoglegCurve_anti hH g hτ0_pos.le hτ0_leτ hτ2
  rw [powellDoglegCurve_of_le_one (steepestQuadStep H g) (precondNewtonDir H g) hτ0_le1,
    trQuadModel_smul] at hanti
  have hg_pos : 0 < g ⬝ᵥ g := dotProduct_self_pos_of_ne_zero hg
  have hcurv_pos : 0 < g ⬝ᵥ (H *ᵥ g) := quad_pos_of_posDef hH hg
  have hgu : g ⬝ᵥ steepestQuadStep H g = -((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g))) := by
    rw [steepestQuadStep_def, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    ring
  have huHu : steepestQuadStep H g ⬝ᵥ (H *ᵥ steepestQuadStep H g) =
      (g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g)) := by
    rw [steepestQuadStep_def, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hcurv_pos.ne']
  have hval : τ₀ * (g ⬝ᵥ steepestQuadStep H g) +
      (1 / 2 : ℝ) * τ₀ ^ 2 * (steepestQuadStep H g ⬝ᵥ (H *ᵥ steepestQuadStep H g)) =
      -(τ₀ * (1 - τ₀ / 2)) * ((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g))) := by
    rw [hgu, huHu]
    ring
  have hpoly_pos : 0 < τ₀ * (1 - τ₀ / 2) := mul_pos hτ0_pos (by linarith)
  have hcoeff_pos : 0 < (g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (H *ᵥ g)) :=
    div_pos (sq_pos_of_ne_zero hg_pos.ne') hcurv_pos
  linarith [mul_pos hpoly_pos hcoeff_pos]

/-- Powell dogleg descent implementing `OptimistixDescent ((n → ℝ) × Matrix n n ℝ) Unit (n → ℝ)`.
Consumes trust-region radius `Δ`, local pair `(g, H)`, and stateless `()` to produce
`powellDoglegStep H g Δ`. -/
noncomputable def doglegDescent (n : Type*) [Fintype n] [DecidableEq n] :
    OptimistixDescent ((n → ℝ) × Matrix n n ℝ) Unit (n → ℝ) :=
  ⟨fun Δ gH _ ↦ powellDoglegStep gH.2 gH.1 Δ⟩

/-- Definitional formula for `Optimization.doglegDescent`. -/
theorem doglegDescent_def (n : Type*) [Fintype n] [DecidableEq n] :
    doglegDescent n = ⟨fun Δ gH _ ↦ powellDoglegStep gH.2 gH.1 Δ⟩ := rfl

@[simp, grind =]
theorem doglegDescent_stepVec (n : Type*) [Fintype n] [DecidableEq n] (Δ : ℝ)
    (gH : (n → ℝ) × Matrix n n ℝ) (γ : Unit) :
    (doglegDescent n).stepVec Δ gH γ = powellDoglegStep gH.2 gH.1 Δ := rfl

/-- Section 3.1 `HybridMinimiser` step combining `learningRateSearch _ lr` with `doglegDescent n`
and a BFGS quasi-Newton Hessian approximation (`Optimization.bfgsUpdate`). When `dPrev ≠ 0` and
`0 < wPrev ⬝ᵥ dPrev`, the updated Hessian `bfgsUpdate HPrev dPrev wPrev` remains symmetric positive
definite; on the initial step without prior secant data one evaluates at `HPrev = 1` or `wPrev`
already yielding `H = bfgsUpdate HPrev dPrev wPrev`. -/
noncomputable def hybridMinimiserStep {n : Type*} [Fintype n] [DecidableEq n] (lr : ℝ)
    (x g : n → ℝ) (HPrev : Matrix n n ℝ) (dPrev wPrev : n → ℝ) : n → ℝ :=
  modularOptStep (learningRateSearch ((n → ℝ) × Matrix n n ℝ) lr) (doglegDescent n)
    x (g, bfgsUpdate HPrev dPrev wPrev) () ()

/-- Definitional formula for `Optimization.hybridMinimiserStep`. -/
theorem hybridMinimiserStep_def {n : Type*} [Fintype n] [DecidableEq n] (lr : ℝ)
    (x g : n → ℝ) (HPrev : Matrix n n ℝ) (dPrev wPrev : n → ℝ) :
    hybridMinimiserStep lr x g HPrev dPrev wPrev =
      x + powellDoglegStep (bfgsUpdate HPrev dPrev wPrev) g lr := by
  rw [hybridMinimiserStep, modularOptStep_def, learningRateSearch_stepSize, doglegDescent_stepVec]

/-- One-step `HybridMinimiser` theorem for Section 3.1's `Fin 3` linear regression least-squares
objective `rootToLeastSquaresObj (fun w : Fin 3 → ℝ ↦ (Xᵀ *ᵥ w) - y)` at `init = 0`, `B₀ = 1`,
and `lr = 1 / 10`, with an explicit nontrivial residual (`X *ᵥ (-y) ≠ 0`):
the single step `x₁ = modularOptStep (learningRateSearch _ (1 / 10)) (doglegDescent (Fin 3))
0 (g₀, 1) () ()` stays within Euclidean distance `1 / 10` of `init = 0` and strictly decreases the
local quadratic model `trQuadModel 1 g₀ x₁ < 0` (and for any hereditary SPD BFGS iterate
`Hₖ = bfgsUpdate HPrev dPrev wPrev` with `0 < wPrev ⬝ᵥ dPrev`,
`hybridMinimiserStep (1 / 10) xₖ gₖ HPrev dPrev wPrev` likewise stays within radius `1 / 10`
and strictly decreases `trQuadModel Hₖ gₖ`). -/
theorem hybridMinimiserStep_linearRegression_fin3 {m : Type*} [Fintype m]
    (X : Matrix (Fin 3) m ℝ) (y : m → ℝ)
    (hgrad : (2 : ℝ) • (X *ᵥ (-y)) ≠ 0) :
    let res : (Fin 3 → ℝ) → (m → ℝ) := fun w ↦ Xᵀ *ᵥ w - y
    let f : (Fin 3 → ℝ) → ℝ := rootToLeastSquaresObj res
    let g₀ : Fin 3 → ℝ := AdjointSensitivity.coordGrad f 0
    let x₁ : Fin 3 → ℝ :=
      modularOptStep (learningRateSearch ((Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ) (1 / 10))
        (doglegDescent (Fin 3)) 0 (g₀, (1 : Matrix (Fin 3) (Fin 3) ℝ)) () ()
    g₀ = (2 : ℝ) • (X *ᵥ (-y)) ∧
      ‖WithLp.toLp 2 x₁‖ ≤ 1 / 10 ∧
      trQuadModel (1 : Matrix (Fin 3) (Fin 3) ℝ) g₀ x₁ < 0 ∧
      ∀ {HPrev : Matrix (Fin 3) (Fin 3) ℝ} {dPrev wPrev : Fin 3 → ℝ},
        HPrev.PosDef → 0 < wPrev ⬝ᵥ dPrev → ∀ x g : Fin 3 → ℝ, g ≠ 0 →
          let xNext := hybridMinimiserStep (1 / 10) x g HPrev dPrev wPrev
          ‖WithLp.toLp 2 (xNext - x)‖ ≤ 1 / 10 ∧
          trQuadModel (bfgsUpdate HPrev dPrev wPrev) g (xNext - x) < 0 := by
  intro res f g₀ x₁
  have hdiff_i : ∀ i : m, DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ res w i) 0 := by
    intro i
    have hlin : (fun w : Fin 3 → ℝ ↦ res w i) = fun w ↦ (∑ j : Fin 3, X j i * w j) - y i := by
      ext w
      simp [res, mulVec, dotProduct]
    rw [hlin]
    refine DifferentiableAt.sub ?_ (differentiableAt_const (y i))
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (differentiableAt_apply j 0).const_mul (X j i)
  have hjac : AdjointSensitivity.coordJacobian res 0 = Xᵀ := by
    ext i j
    have hfn : (fun w : Fin 3 → ℝ ↦ res w i) = fun w ↦ (∑ k : Fin 3, X k i * w k) - y i := by
      ext w
      simp [res, mulVec, dotProduct]
    have hfd : HasFDerivAt (fun w : Fin 3 → ℝ ↦ (∑ k : Fin 3, X k i * w k) - y i)
        ((∑ k : Fin 3, X k i • ContinuousLinearMap.proj (R := ℝ) k) - 0) 0 :=
      (HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_apply k 0).const_mul (X k i)).fun_sub
        (hasFDerivAt_const (y i) 0)
    rw [AdjointSensitivity.coordJacobian_apply, hfn, hfd.fderiv, sub_zero, sum_apply]
    simp [Matrix.transpose_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
  have hg₀ : g₀ = (2 : ℝ) • (X *ᵥ (-y)) := by
    dsimp only [g₀, f]
    rw [coordGrad_rootToLeastSquaresObj hdiff_i, hjac, Matrix.transpose_transpose]
    have hres0 : res 0 = -y := by
      ext i
      simp [res]
    rw [hres0]
    ext j
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hx₁ : x₁ = powellDoglegStep (1 : Matrix (Fin 3) (Fin 3) ℝ) g₀ (1 / 10) := by
    dsimp only [x₁]
    rw [modularOptStep_def, learningRateSearch_stepSize, doglegDescent_stepVec, zero_add]
  refine ⟨hg₀, ?_, ?_, ?_⟩
  · rw [hx₁]
    exact norm_powellDoglegStep_le Matrix.PosDef.one g₀ (by norm_num)
  · rw [hx₁]
    exact trQuadModel_powellDoglegStep_lt_zero Matrix.PosDef.one (by rwa [hg₀]) (by norm_num)
  · intro HPrev dPrev wPrev hH hwd x g hg xNext
    have hd : dPrev ≠ 0 := fun hd0 ↦ by simp [hd0] at hwd
    have hB : (bfgsUpdate HPrev dPrev wPrev).PosDef := posDef_bfgsUpdate hH hd hwd
    have hstep : xNext - x = powellDoglegStep (bfgsUpdate HPrev dPrev wPrev) g (1 / 10) := by
      dsimp only [xNext]
      rw [hybridMinimiserStep_def, add_sub_cancel_left]
    rw [hstep]
    exact ⟨norm_powellDoglegStep_le hB g (by norm_num),
      trQuadModel_powellDoglegStep_lt_zero hB hg (by norm_num)⟩

/-- End-to-end instantiation connecting `PreconditionedModels`, `ProblemConversions`, and
`SearchAndDescent` on the 2-dimensional Rosenbrock squared-loss objective `rosenbrockSqLoss 10`
at `x₀ = 0 : Fin 2 → ℝ` (`f(x₀) = 2`, exact gradient `g₀ = ![-2, -2]`, initial Hessian `B₀ = 1`):
1. `rosenbrockSqLoss 10 x = rootToLeastSquaresObj (fun z ↦ Sum.elim (rosenbrockStepRes 10 z)
   (rosenbrockUnitRes z)) x`,
2. `AdjointSensitivity.coordGrad (rosenbrockSqLoss 10) 0 = ![-2, -2] ≠ 0`,
3. With `lr = 1 / 10` and `B₀ = 1`, `modularOptStep (learningRateSearch _ (1 / 10))
   (doglegDescent (Fin 2)) 0 (g₀, 1) () ()` moves to `![1 / (10 * √2), 1 / (10 * √2)]` with
   Euclidean norm `1 / 10` and strictly decreases the quadratic model `trQuadModel 1 g₀`. -/
theorem hybridMinimiserStep_rosenbrock_fin2 :
    let res : (Fin 2 → ℝ) → (Fin 1 ⊕ Fin 2 → ℝ) :=
      fun z ↦ Sum.elim (rosenbrockStepRes 10 z) (rosenbrockUnitRes z)
    let g₀ : Fin 2 → ℝ := AdjointSensitivity.coordGrad (rosenbrockSqLoss 10) 0
    let x₁ : Fin 2 → ℝ :=
      modularOptStep (learningRateSearch ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ) (1 / 10))
        (doglegDescent (Fin 2)) 0 (g₀, (1 : Matrix (Fin 2) (Fin 2) ℝ)) () ()
    (∀ z : Fin 2 → ℝ, rosenbrockSqLoss 10 z = rootToLeastSquaresObj res z) ∧
      g₀ = ![-2, -2] ∧
      ‖WithLp.toLp 2 x₁‖ ≤ 1 / 10 ∧
      trQuadModel (1 : Matrix (Fin 2) (Fin 2) ℝ) g₀ x₁ < 0 := by
  intro res g₀ x₁
  have hbridge : ∀ z : Fin 2 → ℝ, rosenbrockSqLoss 10 z = rootToLeastSquaresObj res z := by
    intro z
    rw [rosenbrockSqLoss_def, rootToLeastSquaresObj_apply, Fintype.sum_sum_type]
    rfl
  have hfn : rosenbrockSqLoss (n := 1) 10 =
      fun z : Fin 2 → ℝ ↦ (10 * (z 1 - z 0 ^ 2)) ^ 2 + ((1 - z 0) ^ 2 + (1 - z 1) ^ 2) := by
    ext z
    rw [rosenbrockSqLoss_def, Fin.sum_univ_one, Fin.sum_univ_two, rosenbrockStepRes_apply,
      rosenbrockUnitRes_apply, rosenbrockUnitRes_apply]
    rfl
  have hg₀ : g₀ = ![-2, -2] := by
    dsimp only [g₀]
    rw [hfn]
    have hp0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 :=
      hasFDerivAt_apply (0 : Fin 2) 0
    have hp1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
      hasFDerivAt_apply (1 : Fin 2) 0
    have hsq0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      have h0 : ((0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
          ((0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) =
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) := by simp
      have hm : (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) = fun z ↦ z 0 * z 0 := funext fun z ↦ sq (z 0)
      change HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) 0 0
      rw [hm, ← h0]
      exact hp0.fun_mul hp0
    have hstep : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (10 * (z 1 - z 0 ^ 2)) ^ 2)
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      have hinner : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 10 * (z 1 - z 0 ^ 2))
          ((10 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) -
            (0 : (Fin 2 → ℝ) →L[ℝ] ℝ))) 0 :=
        (hp1.fun_sub hsq0).const_mul (10 : ℝ)
      have hm : (fun z : Fin 2 → ℝ ↦ (10 * (z 1 - z 0 ^ 2)) ^ 2) =
          fun z ↦ (10 * (z 1 - z 0 ^ 2)) * (10 * (z 1 - z 0 ^ 2)) :=
        funext fun z ↦ sq _
      have hlin0 :
          (0 : ℝ) • ((10 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) -
            (0 : (Fin 2 → ℝ) →L[ℝ] ℝ))) +
            (0 : ℝ) • ((10 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) -
              (0 : (Fin 2 → ℝ) →L[ℝ] ℝ))) =
            (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
        simp
      have hmul := hinner.fun_mul hinner
      have hzero : 10 * ((0 : Fin 2 → ℝ) 1 - (0 : Fin 2 → ℝ) 0 ^ 2) = (0 : ℝ) := by norm_num
      rw [hzero, hlin0] at hmul
      rwa [hm]
    have hu0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (1 - z 0) ^ 2)
        ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 := by
      have h1z : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1 - z 0)
          ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 :=
        (hasFDerivAt_const (1 : ℝ) 0).fun_sub hp0
      have hm : (fun z : Fin 2 → ℝ ↦ (1 - z 0) ^ 2) = fun z ↦ (1 - z 0) * (1 - z 0) :=
        funext fun z ↦ sq _
      have hlin : (1 - (0 : Fin 2 → ℝ) 0) •
            ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
          (1 - (0 : Fin 2 → ℝ) 0) •
            ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) =
          (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) := by
        ext v
        simp [ContinuousLinearMap.proj_apply]
        ring
      rw [hm, ← hlin]
      exact h1z.fun_mul h1z
    have hu1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (1 - z 1) ^ 2)
        ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 := by
      have h1z : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1 - z 1)
          ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
        (hasFDerivAt_const (1 : ℝ) 0).fun_sub hp1
      have hm : (fun z : Fin 2 → ℝ ↦ (1 - z 1) ^ 2) = fun z ↦ (1 - z 1) * (1 - z 1) :=
        funext fun z ↦ sq _
      have hlin : (1 - (0 : Fin 2 → ℝ) 1) •
            ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) +
          (1 - (0 : Fin 2 → ℝ) 1) •
            ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) =
          (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) := by
        ext v
        simp [ContinuousLinearMap.proj_apply]
        ring
      rw [hm, ← hlin]
      exact h1z.fun_mul h1z
    have hfull := hstep.fun_add (hu0.fun_add hu1)
    ext i
    rw [AdjointSensitivity.coordGrad_apply, hfull.fderiv]
    fin_cases i <;> simp [ContinuousLinearMap.proj_apply]
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [hg₀] at h00
    norm_num at h00
  have hx₁ : x₁ = powellDoglegStep (1 : Matrix (Fin 2) (Fin 2) ℝ) g₀ (1 / 10) := by
    dsimp only [x₁]
    rw [modularOptStep_def, learningRateSearch_stepSize, doglegDescent_stepVec, zero_add]
  refine ⟨hbridge, hg₀, ?_, ?_⟩
  · rw [hx₁]
    exact norm_powellDoglegStep_le Matrix.PosDef.one g₀ (by norm_num)
  · rw [hx₁]
    exact trQuadModel_powellDoglegStep_lt_zero Matrix.PosDef.one hg₀_ne (by norm_num)

end PowellDoglegAndHybridMinimiser

end Papers.arxiv_2402_09983

