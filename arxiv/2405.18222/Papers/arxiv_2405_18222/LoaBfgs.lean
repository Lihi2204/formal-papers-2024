module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Castera, Peter Ochs, "From Learning
   to Optimize to Learning Optimization Algorithms", arXiv:2405.18222 (v3),
   https://arxiv.org/abs/2405.18222v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2405_18222.LearnedModel
public import Papers.arxiv_2405_18222.Transformations
public import Papers.arxiv_2405_18222.VariationalBFGS

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Learned Quasi-Newton Algorithm (LOA-BFGS), Principles, and Training Loss

This module formalizes the learned quasi-Newton optimization algorithm (LOA-BFGS), the vanilla
BFGS baseline, the equivariance and invariance principles satisfied by LOA-BFGS, the failure of
general orthogonal equivariance for LOA-BFGS versus its validity for BFGS, and the relative
suboptimality training loss from Castera and Ochs (`arXiv:2405.18222v3`).

## Main declarations

* Algorithm state, BB initialization, oracle, and iterations: `LoaBfgsState`, `initBBGamma`,
  `initInvHess`, `loaBfgsInitState`, `loaBfgsOracle`, `loaBfgsStep`, `loaBfgsPair`, `loaBfgsIter`,
  `loaBfgsStateAt`, `loaBfgsMatrix`, `isSymm_initInvHess`, `isSymm_loaBfgsMatrix`.
* Vanilla BFGS baseline and `Optimization.bfgsInvUpdate` bridge: `bfgsStep`, `bfgsPair`,
  `bfgsIter`, `bfgsStateAt`, `bfgsMatrix`, `loaBfgsIter_eq_bfgsIter_of_isBfgsInit`,
  `loaBfgsPair_eq_bfgsPair_of_isBfgsInit`, `loaBfgsMatrix_eq_bfgsMatrix_of_isBfgsInit`,
  `bfgsMatrix_eq_bfgsInvUpdate`, `posDef_bfgsMatrix`.
* Principles, orthogonal comparison, and counterexample: `loaBfgs_translateObj`, `loaBfgs_permObj`,
  `loaBfgs_geomScaleObj`, `loaBfgs_funcScaleObj`, `thm_principles`, `bfgs_orthObj`,
  `bfgs_principles`, `not_orthEquiv_loaBfgs`.
* Training loss and initialization: `TrainProblem`, `optSuboptGap`, `trainLoss`,
  `trainLoss_add_const`, `trainLoss_invariant_transforms`, `trainLoss_eq_log_two_of_isBfgsInit`,
  `exists_lt_bfgs_of_trainLoss_lt_log_two`, `exists_finTwo_trainLoss_witness`.

## Source correspondence

From `arxiv.tex` (`arXiv:2405.18222v3`):
* `sec::ourL2O`, `algo::L2OQN`: `LoaBfgsState`, `initBBGamma`, `initInvHess`, `loaBfgsInitState`,
  `loaBfgsOracle`, `loaBfgsStep`, `loaBfgsIter`, `loaBfgsMatrix`, and `bfgsStep`, `bfgsIter`.
* `thm::principles`, `app:proofPrinc`: `loaBfgs_translateObj`, `loaBfgs_permObj`,
  `loaBfgs_geomScaleObj`, `loaBfgs_funcScaleObj`, `thm_principles`.
* `tab::equiv` (rows 4 and 6), Remark 2 in `app:proofPrinc`: `bfgs_orthObj`,
  `not_orthEquiv_loaBfgs`.
* `sec::practical`, `eq::lossfunction`, `fig::train`: `TrainProblem`, `optSuboptGap`, `trainLoss`,
  `trainLoss_add_const`, `trainLoss_invariant_transforms`, `trainLoss_eq_log_two_of_isBfgsInit`,
  `exists_lt_bfgs_of_trainLoss_lt_log_two`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_18222

open scoped Gradient InnerProductSpace Matrix

/-! ### Algorithm State, Barzilai-Borwein Initialization, Oracle, and Iterates -/

section AlgorithmDef

/-- State maintained across iterations of the learned quasi-Newton algorithm and vanilla BFGS,
storing `xPrev`, `gradPrev`, and the current inverse-Hessian approximation `invHess`. -/
@[ext]
structure LoaBfgsState (n : ℕ) where
  /-- Previous iterate `x_{k-1}`. -/
  xPrev : EuclideanSpace ℝ (Fin n)
  /-- Gradient at the previous iterate `∇f(x_{k-1})`. -/
  gradPrev : EuclideanSpace ℝ (Fin n)
  /-- Current inverse-Hessian approximation `B_{k-1}`. -/
  invHess : Matrix (Fin n) (Fin n) ℝ

/-- Initial Barzilai-Borwein step-size scalar
`⟪∇f(x₀) - ∇f(x_{-1}), x₀ - x_{-1}⟫ / ‖∇f(x₀) - ∇f(x_{-1})‖ ^ 2`. -/
noncomputable def initBBGamma {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient f x₀ - gradient f xNeg1, x₀ - xNeg1⟫_ℝ /
    ‖gradient f x₀ - gradient f xNeg1‖ ^ 2

lemma initBBGamma_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initBBGamma f x₀ xNeg1 =
      ⟪gradient f x₀ - gradient f xNeg1, x₀ - xNeg1⟫_ℝ /
        ‖gradient f x₀ - gradient f xNeg1‖ ^ 2 := rfl

/-- Initial inverse-Hessian approximation `(4 / 5) * initBBGamma f x₀ xNeg1 • I_n`. -/
noncomputable def initInvHess {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ((4 / 5 : ℝ) * initBBGamma f x₀ xNeg1) • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma initInvHess_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initInvHess f x₀ xNeg1 =
      ((4 / 5 : ℝ) * initBBGamma f x₀ xNeg1) • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Exact equality `(4 / 5 : ℝ) = (0.8 : ℝ)` reconciling rational and decimal notation. -/
theorem four_div_five_eq_point_eight : (4 / 5 : ℝ) = (0.8 : ℝ) := by norm_num

/-- Decimal form of `initInvHess`: `((0.8 : ℝ) * initBBGamma f x₀ xNeg1) • I_n`. -/
theorem initInvHess_eq_point_eight {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initInvHess f x₀ xNeg1 =
      ((0.8 : ℝ) * initBBGamma f x₀ xNeg1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [initInvHess_def, four_div_five_eq_point_eight]

/-- Symmetry of the initial inverse-Hessian approximation `initInvHess`. -/
theorem isSymm_initInvHess {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) : (initInvHess f x₀ xNeg1).IsSymm :=
  (Matrix.isSymm_one (n := Fin n) (α := ℝ)).smul _

/-- Initial state `S₀ = ⟨x_{-1}, ∇f(x_{-1}), initInvHess f x₀ x_{-1}⟩`. -/
noncomputable def loaBfgsInitState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) : LoaBfgsState n :=
  ⟨xNeg1, gradient f xNeg1, initInvHess f x₀ xNeg1⟩

lemma loaBfgsInitState_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    loaBfgsInitState f x₀ xNeg1 = ⟨xNeg1, gradient f xNeg1, initInvHess f x₀ xNeg1⟩ := rfl

@[simp, grind =] lemma loaBfgsInitState_xPrev {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) : (loaBfgsInitState f x₀ xNeg1).xPrev = xNeg1 := rfl

@[simp, grind =] lemma loaBfgsInitState_gradPrev {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    (loaBfgsInitState f x₀ xNeg1).gradPrev = gradient f xNeg1 := rfl

@[simp, grind =] lemma loaBfgsInitState_invHess {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    (loaBfgsInitState f x₀ xNeg1).invHess = initInvHess f x₀ xNeg1 := rfl

/-- Symmetry of the initial state's inverse-Hessian matrix. -/
theorem isSymm_loaBfgsInitState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    (loaBfgsInitState f x₀ xNeg1).invHess.IsSymm := isSymm_initInvHess f x₀ xNeg1

/-- Oracle feature matrix `I_k ∈ ℝ^{n × 3}` with columns `B_{k-1} Δg_k`, `d_k`, and
`-γ B_{k-1} ∇f(x_k)`. -/
noncomputable def loaBfgsOracle {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) :
    Matrix (Fin n) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) i
    else if j = 1 then (x - s.xPrev).ofLp i
    else ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp)) i

lemma loaBfgsOracle_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) :
    loaBfgsOracle f x s γ =
      Matrix.of fun i j ↦
        if j = 0 then (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) i
        else if j = 1 then (x - s.xPrev).ofLp i
        else ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp)) i := rfl

@[simp, grind =] lemma loaBfgsOracle_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) (i : Fin n) (j : Fin 3) :
    loaBfgsOracle f x s γ i j =
      if j = 0 then (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) i
      else if j = 1 then (x - s.xPrev).ofLp i
      else ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp)) i := rfl

lemma loaBfgsOracle_col_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) (i : Fin n) :
    loaBfgsOracle f x s γ i 0 = (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) i := by
  simp [loaBfgsOracle_apply]

lemma loaBfgsOracle_col_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) (i : Fin n) :
    loaBfgsOracle f x s γ i 1 = (x - s.xPrev).ofLp i := by
  simp [loaBfgsOracle_apply]

lemma loaBfgsOracle_col_two {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) (i : Fin n) :
    loaBfgsOracle f x s γ i 2 = ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp)) i := by
  simp [loaBfgsOracle_apply]

/-- Single iteration of the learned quasi-Newton algorithm, returning `(x_{k+1}, S_{k+1})`. -/
noncomputable def loaBfgsStep {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) × LoaBfgsState n) :
    EuclideanSpace ℝ (Fin n) × LoaBfgsState n :=
  let I_k := loaBfgsOracle f p.1 p.2 γ
  let y_k := loaModel θ I_k
  let B_k := genBFGSUpdate p.2.invHess (gradient f p.1 - p.2.gradPrev).ofLp
    (p.1 - p.2.xPrev).ofLp y_k
  (p.1 - γ • WithLp.toLp 2 (B_k *ᵥ (gradient f p.1).ofLp), ⟨p.1, gradient f p.1, B_k⟩)

lemma loaBfgsStep_def {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) × LoaBfgsState n) :
    loaBfgsStep θ γ f p =
      let I_k := loaBfgsOracle f p.1 p.2 γ
      let y_k := loaModel θ I_k
      let B_k := genBFGSUpdate p.2.invHess (gradient f p.1 - p.2.gradPrev).ofLp
        (p.1 - p.2.xPrev).ofLp y_k
      (p.1 - γ • WithLp.toLp 2 (B_k *ᵥ (gradient f p.1).ofLp), ⟨p.1, gradient f p.1, B_k⟩) := rfl

/-- Sequence of iterate-state pairs `(x_k, S_k)` generated by the learned quasi-Newton
algorithm. -/
noncomputable def loaBfgsPair {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    ℕ → EuclideanSpace ℝ (Fin n) × LoaBfgsState n
  | 0 => (x₀, s₀)
  | k + 1 => loaBfgsStep θ γ f (loaBfgsPair θ γ f x₀ s₀ k)

/-- Iterate `x_k` produced at step `k` of the learned quasi-Newton algorithm. -/
noncomputable def loaBfgsIter {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) : EuclideanSpace ℝ (Fin n) := (loaBfgsPair θ γ f x₀ s₀ k).1

/-- State `S_k` maintained before step `k` of the learned quasi-Newton algorithm. -/
noncomputable def loaBfgsStateAt {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) : LoaBfgsState n := (loaBfgsPair θ γ f x₀ s₀ k).2

/-- Inverse-Hessian approximation `B_k` computed at step `k` of the learned quasi-Newton
algorithm. -/
noncomputable def loaBfgsMatrix {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) : Matrix (Fin n) (Fin n) ℝ := (loaBfgsPair θ γ f x₀ s₀ (k + 1)).2.invHess

@[simp, grind =] theorem loaBfgsPair_zero {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    loaBfgsPair θ γ f x₀ s₀ 0 = (x₀, s₀) := rfl

theorem loaBfgsPair_succ {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    loaBfgsPair θ γ f x₀ s₀ (k + 1) = loaBfgsStep θ γ f (loaBfgsPair θ γ f x₀ s₀ k) := rfl

@[simp, grind =] theorem loaBfgsIter_zero {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    loaBfgsIter θ γ f x₀ s₀ 0 = x₀ := rfl

@[simp, grind =] theorem loaBfgsStateAt_zero {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    loaBfgsStateAt θ γ f x₀ s₀ 0 = s₀ := rfl

theorem loaBfgsMatrix_def {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    loaBfgsMatrix θ γ f x₀ s₀ k = (loaBfgsPair θ γ f x₀ s₀ (k + 1)).2.invHess := rfl

/-- Explicit generalized BFGS update expression for `loaBfgsMatrix θ γ f x₀ s₀ k`. -/
theorem loaBfgsMatrix_eq_genBFGSUpdate {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    loaBfgsMatrix θ γ f x₀ s₀ k =
      let x := loaBfgsIter θ γ f x₀ s₀ k
      let s := loaBfgsStateAt θ γ f x₀ s₀ k
      genBFGSUpdate s.invHess (gradient f x - s.gradPrev).ofLp (x - s.xPrev).ofLp
        (loaModel θ (loaBfgsOracle f x s γ)) := rfl

/-- Recurrence relation for the iterates `loaBfgsIter`. -/
theorem loaBfgsIter_succ {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    loaBfgsIter θ γ f x₀ s₀ (k + 1) =
      loaBfgsIter θ γ f x₀ s₀ k -
        γ • WithLp.toLp 2
          (loaBfgsMatrix θ γ f x₀ s₀ k *ᵥ (gradient f (loaBfgsIter θ γ f x₀ s₀ k)).ofLp) := rfl

/-- Recurrence relation for the states `loaBfgsStateAt`. -/
theorem loaBfgsStateAt_succ {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    loaBfgsStateAt θ γ f x₀ s₀ (k + 1) =
      ⟨loaBfgsIter θ γ f x₀ s₀ k, gradient f (loaBfgsIter θ γ f x₀ s₀ k),
        loaBfgsMatrix θ γ f x₀ s₀ k⟩ := rfl

/-- Symmetry of the stored inverse-Hessian approximation at every iteration `k` whenever
`s₀.invHess.IsSymm`. -/
theorem isSymm_loaBfgsStateAt {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {s₀ : LoaBfgsState n}
    (hs₀ : s₀.invHess.IsSymm) (k : ℕ) :
    (loaBfgsStateAt θ γ f x₀ s₀ k).invHess.IsSymm := by
  induction k with
  | zero => exact hs₀
  | succ k ih => rw [loaBfgsStateAt_succ]; exact isSymm_genBFGSUpdate ih _ _ _

/-- Symmetry of `loaBfgsMatrix θ γ f x₀ s₀ k` at every step `k` whenever `s₀.invHess.IsSymm`. -/
theorem isSymm_loaBfgsMatrix {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {s₀ : LoaBfgsState n}
    (hs₀ : s₀.invHess.IsSymm) (k : ℕ) :
    (loaBfgsMatrix θ γ f x₀ s₀ k).IsSymm :=
  isSymm_loaBfgsStateAt θ γ f x₀ hs₀ (k + 1)

end AlgorithmDef

/-! ### Vanilla BFGS Baseline and Coincidence at Initialization -/

section BfgsBaseline

/-- Single iteration of the vanilla inverse-BFGS baseline (`y_k = d_k`), returning
`(x_{k+1}, S_{k+1})`. -/
noncomputable def bfgsStep {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × LoaBfgsState n) :
    EuclideanSpace ℝ (Fin n) × LoaBfgsState n :=
  let dg := (gradient f p.1 - p.2.gradPrev).ofLp
  let d := (p.1 - p.2.xPrev).ofLp
  let B_k := genBFGSUpdate p.2.invHess dg d d
  (p.1 - γ • WithLp.toLp 2 (B_k *ᵥ (gradient f p.1).ofLp), ⟨p.1, gradient f p.1, B_k⟩)

lemma bfgsStep_def {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × LoaBfgsState n) :
    bfgsStep γ f p =
      let dg := (gradient f p.1 - p.2.gradPrev).ofLp
      let d := (p.1 - p.2.xPrev).ofLp
      let B_k := genBFGSUpdate p.2.invHess dg d d
      (p.1 - γ • WithLp.toLp 2 (B_k *ᵥ (gradient f p.1).ofLp), ⟨p.1, gradient f p.1, B_k⟩) := rfl

/-- Sequence of iterate-state pairs `(x_k, S_k)` generated by vanilla BFGS. -/
noncomputable def bfgsPair {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    ℕ → EuclideanSpace ℝ (Fin n) × LoaBfgsState n
  | 0 => (x₀, s₀)
  | k + 1 => bfgsStep γ f (bfgsPair γ f x₀ s₀ k)

/-- Iterate `x_k` produced at step `k` of vanilla BFGS. -/
noncomputable def bfgsIter {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) := (bfgsPair γ f x₀ s₀ k).1

/-- State `S_k` maintained before step `k` of vanilla BFGS. -/
noncomputable def bfgsStateAt {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) : LoaBfgsState n :=
  (bfgsPair γ f x₀ s₀ k).2

/-- Inverse-Hessian approximation `B_k` computed at step `k` of vanilla BFGS. -/
noncomputable def bfgsMatrix {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := (bfgsPair γ f x₀ s₀ (k + 1)).2.invHess

@[simp, grind =] theorem bfgsPair_zero {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    bfgsPair γ f x₀ s₀ 0 = (x₀, s₀) := rfl

theorem bfgsPair_succ {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    bfgsPair γ f x₀ s₀ (k + 1) = bfgsStep γ f (bfgsPair γ f x₀ s₀ k) := rfl

@[simp, grind =] theorem bfgsIter_zero {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    bfgsIter γ f x₀ s₀ 0 = x₀ := rfl

@[simp, grind =] theorem bfgsStateAt_zero {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) :
    bfgsStateAt γ f x₀ s₀ 0 = s₀ := rfl

theorem bfgsMatrix_def {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    bfgsMatrix γ f x₀ s₀ k = (bfgsPair γ f x₀ s₀ (k + 1)).2.invHess := rfl

/-- Explicit generalized BFGS update expression with `y = d` for `bfgsMatrix γ f x₀ s₀ k`. -/
theorem bfgsMatrix_eq_genBFGSUpdate {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    bfgsMatrix γ f x₀ s₀ k =
      let x := bfgsIter γ f x₀ s₀ k
      let s := bfgsStateAt γ f x₀ s₀ k
      let d := (x - s.xPrev).ofLp
      genBFGSUpdate s.invHess (gradient f x - s.gradPrev).ofLp d d := rfl

/-- Recurrence relation for the vanilla BFGS iterates `bfgsIter`. -/
theorem bfgsIter_succ {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    bfgsIter γ f x₀ s₀ (k + 1) =
      bfgsIter γ f x₀ s₀ k -
        γ • WithLp.toLp 2
          (bfgsMatrix γ f x₀ s₀ k *ᵥ (gradient f (bfgsIter γ f x₀ s₀ k)).ofLp) := rfl

/-- Recurrence relation for the vanilla BFGS states `bfgsStateAt`. -/
theorem bfgsStateAt_succ {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    bfgsStateAt γ f x₀ s₀ (k + 1) =
      ⟨bfgsIter γ f x₀ s₀ k, gradient f (bfgsIter γ f x₀ s₀ k), bfgsMatrix γ f x₀ s₀ k⟩ := rfl

/-- One-step coincidence between `loaBfgsStep` and `bfgsStep` under `IsBfgsInitWeights θ`. -/
theorem loaBfgsStep_eq_bfgsStep_of_isBfgsInit {n : ℕ} {θ : LoaWeights}
    (hθ : IsBfgsInitWeights θ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × LoaBfgsState n) :
    loaBfgsStep θ γ f p = bfgsStep γ f p := by
  have hy : loaModel θ (loaBfgsOracle f p.1 p.2 γ) = (p.1 - p.2.xPrev).ofLp := by
    ext i; rw [loaModel_eq_col_one_of_isBfgsInit hθ, loaBfgsOracle_col_one]
  simp only [loaBfgsStep_def, bfgsStep_def, hy]

/-- Coincidence of `(x_k, S_k)` pairs between LOA-BFGS and vanilla BFGS under
`IsBfgsInitWeights θ`. -/
theorem loaBfgsPair_eq_bfgsPair_of_isBfgsInit {n : ℕ} {θ : LoaWeights}
    (hθ : IsBfgsInitWeights θ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    loaBfgsPair θ γ f x₀ s₀ k = bfgsPair γ f x₀ s₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [loaBfgsPair_succ, bfgsPair_succ, ih, loaBfgsStep_eq_bfgsStep_of_isBfgsInit hθ]

/-- Coincidence of iterates `x_k` between LOA-BFGS and vanilla BFGS under
`IsBfgsInitWeights θ`. -/
theorem loaBfgsIter_eq_bfgsIter_of_isBfgsInit {n : ℕ} {θ : LoaWeights}
    (hθ : IsBfgsInitWeights θ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    loaBfgsIter θ γ f x₀ s₀ k = bfgsIter γ f x₀ s₀ k :=
  congrArg Prod.fst (loaBfgsPair_eq_bfgsPair_of_isBfgsInit hθ γ f x₀ s₀ k)

/-- Coincidence of states `S_k` between LOA-BFGS and vanilla BFGS under
`IsBfgsInitWeights θ`. -/
theorem loaBfgsStateAt_eq_bfgsStateAt_of_isBfgsInit {n : ℕ} {θ : LoaWeights}
    (hθ : IsBfgsInitWeights θ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    loaBfgsStateAt θ γ f x₀ s₀ k = bfgsStateAt γ f x₀ s₀ k :=
  congrArg Prod.snd (loaBfgsPair_eq_bfgsPair_of_isBfgsInit hθ γ f x₀ s₀ k)

/-- Coincidence of inverse-Hessian matrices `B_k` between LOA-BFGS and vanilla BFGS under
`IsBfgsInitWeights θ`. -/
theorem loaBfgsMatrix_eq_bfgsMatrix_of_isBfgsInit {n : ℕ} {θ : LoaWeights}
    (hθ : IsBfgsInitWeights θ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ) :
    loaBfgsMatrix θ γ f x₀ s₀ k = bfgsMatrix γ f x₀ s₀ k := by
  rw [loaBfgsMatrix_def, bfgsMatrix_def, loaBfgsPair_eq_bfgsPair_of_isBfgsInit hθ]

/-- Symmetry preservation of `bfgsStateAt`. -/
theorem isSymm_bfgsStateAt {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s₀ : LoaBfgsState n}
    (hs₀ : s₀.invHess.IsSymm) (k : ℕ) : (bfgsStateAt γ f x₀ s₀ k).invHess.IsSymm := by
  induction k with
  | zero => exact hs₀
  | succ k ih => rw [bfgsStateAt_succ]; exact isSymm_genBFGSUpdate ih _ _ _

/-- Symmetry preservation of `bfgsMatrix`. -/
theorem isSymm_bfgsMatrix {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s₀ : LoaBfgsState n}
    (hs₀ : s₀.invHess.IsSymm) (k : ℕ) : (bfgsMatrix γ f x₀ s₀ k).IsSymm :=
  isSymm_bfgsStateAt γ f x₀ hs₀ (k + 1)

/-- When `s₀.invHess.IsSymm`, the vanilla BFGS matrix update coincides with
`Optimization.bfgsInvUpdate` from `PaperLib.Optimization.FirstOrder.QuasiNewton`. -/
theorem bfgsMatrix_eq_bfgsInvUpdate {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s₀ : LoaBfgsState n}
    (hs₀ : s₀.invHess.IsSymm) (k : ℕ) :
    bfgsMatrix γ f x₀ s₀ k =
      let x := bfgsIter γ f x₀ s₀ k
      let s := bfgsStateAt γ f x₀ s₀ k
      Optimization.bfgsInvUpdate s.invHess (x - s.xPrev).ofLp (gradient f x - s.gradPrev).ofLp :=
  genBFGSUpdate_eq_bfgsInvUpdate (isSymm_bfgsStateAt γ f x₀ hs₀ k) _ _

/-- Single-step positive definiteness preservation for `bfgsMatrix` under positive curvature. -/
theorem posDef_bfgsMatrix_step {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n) (k : ℕ)
    (hB : (bfgsStateAt γ f x₀ s₀ k).invHess.PosDef)
    (hcurv : 0 < (gradient f (bfgsIter γ f x₀ s₀ k) -
        (bfgsStateAt γ f x₀ s₀ k).gradPrev).ofLp ⬝ᵥ
      (bfgsIter γ f x₀ s₀ k - (bfgsStateAt γ f x₀ s₀ k).xPrev).ofLp) :
    (bfgsMatrix γ f x₀ s₀ k).PosDef := by
  have hsym : (bfgsStateAt γ f x₀ s₀ k).invHess.IsSymm := hB.isHermitian.isSymm
  rw [bfgsMatrix_eq_genBFGSUpdate, genBFGSUpdate_eq_bfgsInvUpdate hsym]
  exact Optimization.posDef_bfgsInvUpdate hB hcurv

/-- Hereditary positive definiteness of `bfgsMatrix` up to step `k` when `s₀.invHess.PosDef` and
all curvature inner products through step `k` are strictly positive. -/
theorem posDef_bfgsMatrix {n : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s₀ : LoaBfgsState n}
    (hs₀ : s₀.invHess.PosDef) (k : ℕ)
    (hcurv : ∀ j ≤ k, 0 < (gradient f (bfgsIter γ f x₀ s₀ j) -
        (bfgsStateAt γ f x₀ s₀ j).gradPrev).ofLp ⬝ᵥ
      (bfgsIter γ f x₀ s₀ j - (bfgsStateAt γ f x₀ s₀ j).xPrev).ofLp) :
    (bfgsMatrix γ f x₀ s₀ k).PosDef := by
  have hstate : ∀ m ≤ k, (bfgsStateAt γ f x₀ s₀ m).invHess.PosDef := by
    intro m hm
    induction m with
    | zero => exact hs₀
    | succ m ih =>
      rw [bfgsStateAt_succ]
      exact posDef_bfgsMatrix_step γ f x₀ s₀ m (ih (Nat.le_of_succ_le hm))
        (hcurv m (Nat.le_of_succ_le hm))
  exact posDef_bfgsMatrix_step γ f x₀ s₀ k (hstate k le_rfl) (hcurv k le_rfl)

end BfgsBaseline

/-! ### Transformation Laws, Principles, Orthogonal Equivariance, and Counterexample -/

section Principles

private lemma orthMap_sub {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : orthMap P (x - y) = orthMap P x - orthMap P y := by
  ext i; simp [orthMap_apply, Matrix.mulVec_sub]

private lemma orthMap_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : orthMap P (c • x) = c • orthMap P x := by
  ext i; simp [orthMap_apply, Matrix.mulVec_smul]

private lemma orthMap_inner {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪orthMap P x, orthMap P y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨P, hP⟩
  have hx : U x = orthMap P x := Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨P, hP⟩ x
  have hy : U y = orthMap P y := Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨P, hP⟩ y
  rw [← hx, ← hy]
  exact U.inner_map_map x y

private lemma orthMap_norm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖orthMap P x‖ = ‖x‖ := by
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨P, hP⟩
  have hx : U x = orthMap P x := Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨P, hP⟩ x
  rw [← hx]
  exact U.norm_map x

private lemma orth_conj_mulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : (P * B * Pᵀ) *ᵥ (P *ᵥ v) = P *ᵥ (B *ᵥ v) := by
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hP
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * B) Pᵀ P, hPtP, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

private lemma orth_conj_smul_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (c : ℝ) :
    P * (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Pᵀ = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff _ _).1 hP]

private lemma initInvHess_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initInvHess (translateObj v f) (x₀ + v) (xNeg1 + v) = initInvHess f x₀ xNeg1 := by
  simp only [initInvHess_def, initBBGamma_def, gradient_translateObj, add_sub_add_right_eq_sub]

private lemma initInvHess_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initInvHess (orthObj P f) (orthMap P x₀) (orthMap P xNeg1) = initInvHess f x₀ xNeg1 := by
  simp only [initInvHess_def, initBBGamma_def, gradient_orthObj hP, ← orthMap_sub,
    orthMap_inner hP, orthMap_norm hP]

private lemma initInvHess_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initInvHess (geomScaleObj c f) (c • x₀) (c • xNeg1) =
      c ^ 2 • initInvHess f x₀ xNeg1 := by
  simp only [initInvHess_def, initBBGamma_def, gradient_geomScaleObj hc, ← smul_sub,
    real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul]
  congr 1
  have hc2 : (c⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  by_cases hnorm : ‖gradient f x₀ - gradient f xNeg1‖ ^ 2 = 0
  · simp [hnorm]
  · field_simp [hc, hc2, hnorm]

private lemma initInvHess_funcScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    initInvHess (funcScaleObj c f) x₀ xNeg1 = c⁻¹ • initInvHess f x₀ xNeg1 := by
  simp only [initInvHess_def, initBBGamma_def, gradient_funcScaleObj, ← smul_sub,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  by_cases hnorm : ‖gradient f x₀ - gradient f xNeg1‖ ^ 2 = 0
  · simp [hnorm]
  · field_simp [hc, hnorm]

private lemma loaBfgsOracle_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n)
    (γ : ℝ) :
    loaBfgsOracle (translateObj v f) (x + v) ⟨s.xPrev + v, s.gradPrev, s.invHess⟩ γ =
      loaBfgsOracle f x s γ := by
  ext i j; fin_cases j <;> simp [loaBfgsOracle_apply, gradient_translateObj]

private lemma loaBfgsOracle_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (γ : ℝ) :
    loaBfgsOracle (orthObj P f) (orthMap P x)
        ⟨orthMap P s.xPrev, orthMap P s.gradPrev, P * s.invHess * Pᵀ⟩ γ =
      P * loaBfgsOracle f x s γ := by
  have hsub1 : (gradient (orthObj P f) (orthMap P x) - orthMap P s.gradPrev).ofLp =
      P *ᵥ (gradient f x - s.gradPrev).ofLp := by
    rw [gradient_orthObj hP, ← orthMap_sub]; rfl
  have hsub2 : (orthMap P x - orthMap P s.xPrev).ofLp = P *ᵥ (x - s.xPrev).ofLp := by
    rw [← orthMap_sub]; rfl
  have hgrad : (gradient (orthObj P f) (orthMap P x)).ofLp = P *ᵥ (gradient f x).ofLp := by
    rw [gradient_orthObj hP]; rfl
  ext i j
  fin_cases j
  · change ((P * s.invHess * Pᵀ) *ᵥ
        (gradient (orthObj P f) (orthMap P x) - orthMap P s.gradPrev).ofLp) i =
      (P *ᵥ (fun k ↦ (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) k)) i
    rw [hsub1, orth_conj_mulVec hP]
  · change (orthMap P x - orthMap P s.xPrev).ofLp i = (P *ᵥ (x - s.xPrev).ofLp) i
    rw [hsub2]
  · change ((-γ) • ((P * s.invHess * Pᵀ) *ᵥ (gradient (orthObj P f) (orthMap P x)).ofLp)) i =
      (P *ᵥ ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp))) i
    rw [hgrad, orth_conj_mulVec hP, Matrix.mulVec_smul]

private lemma loaBfgsOracle_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n)
    (γ : ℝ) :
    loaBfgsOracle (geomScaleObj c f) (c • x)
        ⟨c • s.xPrev, c⁻¹ • s.gradPrev, c ^ 2 • s.invHess⟩ γ =
      c • loaBfgsOracle f x s γ := by
  have hdg : (gradient (geomScaleObj c f) (c • x) - c⁻¹ • s.gradPrev).ofLp =
      c⁻¹ • (gradient f x - s.gradPrev).ofLp := by
    rw [gradient_geomScaleObj hc, ← smul_sub]; rfl
  have hd : (c • x - c • s.xPrev).ofLp = c • (x - s.xPrev).ofLp := by
    rw [← smul_sub]; rfl
  have hg : (gradient (geomScaleObj c f) (c • x)).ofLp = c⁻¹ • (gradient f x).ofLp := by
    rw [gradient_geomScaleObj hc]; rfl
  ext i j
  fin_cases j
  · change ((c ^ 2 • s.invHess) *ᵥ
        (gradient (geomScaleObj c f) (c • x) - c⁻¹ • s.gradPrev).ofLp) i =
      c * (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) i
    rw [hdg, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      show c ^ 2 * c⁻¹ = c by field_simp [hc]]; rfl
  · change (c • x - c • s.xPrev).ofLp i = c * (x - s.xPrev).ofLp i
    rw [hd]; rfl
  · change ((-γ) • ((c ^ 2 • s.invHess) *ᵥ (gradient (geomScaleObj c f) (c • x)).ofLp)) i =
      c * ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp)) i
    rw [hg, Matrix.smul_mulVec, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hc]

private lemma loaBfgsOracle_funcScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n)
    (γ : ℝ) :
    loaBfgsOracle (funcScaleObj c f) x ⟨s.xPrev, c • s.gradPrev, c⁻¹ • s.invHess⟩ γ =
      loaBfgsOracle f x s γ := by
  have hdg : (gradient (funcScaleObj c f) x - c • s.gradPrev).ofLp =
      c • (gradient f x - s.gradPrev).ofLp := by
    rw [gradient_funcScaleObj, ← smul_sub]; rfl
  have hg : (gradient (funcScaleObj c f) x).ofLp = c • (gradient f x).ofLp := by
    rw [gradient_funcScaleObj]; rfl
  ext i j
  fin_cases j
  · change ((c⁻¹ • s.invHess) *ᵥ (gradient (funcScaleObj c f) x - c • s.gradPrev).ofLp) i =
      (s.invHess *ᵥ (gradient f x - s.gradPrev).ofLp) i
    rw [hdg, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rfl
  · change ((-γ) • ((c⁻¹ • s.invHess) *ᵥ (gradient (funcScaleObj c f) x).ofLp)) i =
      ((-γ) • (s.invHess *ᵥ (gradient f x).ofLp)) i
    rw [hg, Matrix.smul_mulVec, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hc]

private lemma loaBfgsPair_translateObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    loaBfgsPair θ γ (translateObj v f) (x₀ + v) ⟨s₀.xPrev + v, s₀.gradPrev, s₀.invHess⟩ k =
      ((loaBfgsPair θ γ f x₀ s₀ k).1 + v,
        ⟨(loaBfgsPair θ γ f x₀ s₀ k).2.xPrev + v, (loaBfgsPair θ γ f x₀ s₀ k).2.gradPrev,
          (loaBfgsPair θ γ f x₀ s₀ k).2.invHess⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loaBfgsPair_succ, loaBfgsPair_succ, ih]
    dsimp only [loaBfgsStep]
    rw [loaBfgsOracle_translateObj, gradient_translateObj, add_sub_add_right_eq_sub]
    ext <;> simp [sub_add_eq_add_sub]

/-- **Translation equivariance** of `loaBfgsIter` and translation invariance of
`loaBfgsMatrix` starting from `loaBfgsInitState`. -/
theorem loaBfgs_translateObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    loaBfgsIter θ γ (translateObj v f) (x₀ + v)
        (loaBfgsInitState (translateObj v f) (x₀ + v) (xNeg1 + v)) k =
      loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k + v ∧
    loaBfgsMatrix θ γ (translateObj v f) (x₀ + v)
        (loaBfgsInitState (translateObj v f) (x₀ + v) (xNeg1 + v)) k =
      loaBfgsMatrix θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k := by
  have hinit : loaBfgsInitState (translateObj v f) (x₀ + v) (xNeg1 + v) =
      ⟨(loaBfgsInitState f x₀ xNeg1).xPrev + v, (loaBfgsInitState f x₀ xNeg1).gradPrev,
        (loaBfgsInitState f x₀ xNeg1).invHess⟩ := by
    simp only [loaBfgsInitState_def, gradient_translateObj, initInvHess_translateObj]
  rw [hinit]
  exact ⟨congrArg Prod.fst (loaBfgsPair_translateObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) v k),
    congrArg (fun p ↦ p.2.invHess)
      (loaBfgsPair_translateObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) v (k + 1))⟩

private lemma loaBfgsPair_permObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    loaBfgsPair θ γ (permObj σ f) (permMap σ x₀)
        ⟨permMap σ s₀.xPrev, permMap σ s₀.gradPrev,
          σ.permMatrix ℝ * s₀.invHess * (σ.permMatrix ℝ)ᵀ⟩ k =
      (permMap σ (loaBfgsPair θ γ f x₀ s₀ k).1,
        ⟨permMap σ (loaBfgsPair θ γ f x₀ s₀ k).2.xPrev,
          permMap σ (loaBfgsPair θ γ f x₀ s₀ k).2.gradPrev,
          σ.permMatrix ℝ * (loaBfgsPair θ γ f x₀ s₀ k).2.invHess * (σ.permMatrix ℝ)ᵀ⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loaBfgsPair_succ, loaBfgsPair_succ, ih]; dsimp only [loaBfgsStep]
    set p := loaBfgsPair θ γ f x₀ s₀ k
    have hP : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      permMatrix_mem_orthogonalGroup σ
    have hOrac : loaBfgsOracle (permObj σ f) (permMap σ p.1)
        ⟨permMap σ p.2.xPrev, permMap σ p.2.gradPrev,
          σ.permMatrix ℝ * p.2.invHess * (σ.permMatrix ℝ)ᵀ⟩ γ =
        σ.permMatrix ℝ * loaBfgsOracle f p.1 p.2 γ := by
      rw [permObj_eq_orthObj, permMap_def]; exact loaBfgsOracle_orthObj hP f p.1 p.2 γ
    have hy : loaModel θ (loaBfgsOracle (permObj σ f) (permMap σ p.1)
        ⟨permMap σ p.2.xPrev, permMap σ p.2.gradPrev,
          σ.permMatrix ℝ * p.2.invHess * (σ.permMatrix ℝ)ᵀ⟩ γ) =
        σ.permMatrix ℝ *ᵥ loaModel θ (loaBfgsOracle f p.1 p.2 γ) := by
      rw [hOrac, loaModel_perm]
    have hdg : (gradient (permObj σ f) (permMap σ p.1) - permMap σ p.2.gradPrev).ofLp =
        σ.permMatrix ℝ *ᵥ (gradient f p.1 - p.2.gradPrev).ofLp := by
      rw [gradient_permObj]; simp only [permMap_def, ← orthMap_sub]; rfl
    have hd : (permMap σ p.1 - permMap σ p.2.xPrev).ofLp =
        σ.permMatrix ℝ *ᵥ (p.1 - p.2.xPrev).ofLp := by
      simp only [permMap_def, ← orthMap_sub]; rfl
    have hg : (gradient (permObj σ f) (permMap σ p.1)).ofLp =
        σ.permMatrix ℝ *ᵥ (gradient f p.1).ofLp := by rw [gradient_permObj]; rfl
    rw [hdg, hd, hy, genBFGSUpdate_perm_conj]
    refine Prod.ext ?_ (by simp [gradient_permObj])
    rw [hg, orth_conj_mulVec hP]
    change permMap σ p.1 - γ • permMap σ (WithLp.toLp 2 (_ *ᵥ (gradient f p.1).ofLp)) = _
    simp only [permMap_def, ← orthMap_smul, ← orthMap_sub]

/-- **Permutation equivariance** of `loaBfgsIter` and orthogonal-conjugation law for
`loaBfgsMatrix` starting from `loaBfgsInitState`. -/
theorem loaBfgs_permObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    loaBfgsIter θ γ (permObj σ f) (permMap σ x₀)
        (loaBfgsInitState (permObj σ f) (permMap σ x₀) (permMap σ xNeg1)) k =
      permMap σ (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k) ∧
    loaBfgsMatrix θ γ (permObj σ f) (permMap σ x₀)
        (loaBfgsInitState (permObj σ f) (permMap σ x₀) (permMap σ xNeg1)) k =
      σ.permMatrix ℝ * loaBfgsMatrix θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k *
        (σ.permMatrix ℝ)ᵀ := by
  have hP : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    permMatrix_mem_orthogonalGroup σ
  have hinit : loaBfgsInitState (permObj σ f) (permMap σ x₀) (permMap σ xNeg1) =
      ⟨permMap σ (loaBfgsInitState f x₀ xNeg1).xPrev,
        permMap σ (loaBfgsInitState f x₀ xNeg1).gradPrev,
        σ.permMatrix ℝ * (loaBfgsInitState f x₀ xNeg1).invHess * (σ.permMatrix ℝ)ᵀ⟩ := by
    simp only [loaBfgsInitState_def, permObj_eq_orthObj, permMap_def, gradient_orthObj hP,
      initInvHess_orthObj hP, initInvHess_def, orth_conj_smul_one hP]
  rw [hinit]
  exact ⟨congrArg Prod.fst (loaBfgsPair_permObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) σ k),
    congrArg (fun p ↦ p.2.invHess)
      (loaBfgsPair_permObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) σ (k + 1))⟩

private lemma loaBfgsPair_geomScaleObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    loaBfgsPair θ γ (geomScaleObj c f) (c • x₀)
        ⟨c • s₀.xPrev, c⁻¹ • s₀.gradPrev, c ^ 2 • s₀.invHess⟩ k =
      (c • (loaBfgsPair θ γ f x₀ s₀ k).1,
        ⟨c • (loaBfgsPair θ γ f x₀ s₀ k).2.xPrev,
          c⁻¹ • (loaBfgsPair θ γ f x₀ s₀ k).2.gradPrev,
          c ^ 2 • (loaBfgsPair θ γ f x₀ s₀ k).2.invHess⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loaBfgsPair_succ, loaBfgsPair_succ, ih]; dsimp only [loaBfgsStep]
    set p := loaBfgsPair θ γ f x₀ s₀ k
    have hy : loaModel θ (loaBfgsOracle (geomScaleObj c f) (c • p.1)
        ⟨c • p.2.xPrev, c⁻¹ • p.2.gradPrev, c ^ 2 • p.2.invHess⟩ γ) =
        c • loaModel θ (loaBfgsOracle f p.1 p.2 γ) := by
      rw [loaBfgsOracle_geomScaleObj hc.ne', loaModel_pos_smul θ hc.le]
    have hdg : (gradient (geomScaleObj c f) (c • p.1) - c⁻¹ • p.2.gradPrev).ofLp =
        c⁻¹ • (gradient f p.1 - p.2.gradPrev).ofLp := by
      rw [gradient_geomScaleObj hc.ne', ← smul_sub]; rfl
    have hd : (c • p.1 - c • p.2.xPrev).ofLp = c • (p.1 - p.2.xPrev).ofLp := by
      rw [← smul_sub]; rfl
    have hg : (gradient (geomScaleObj c f) (c • p.1)).ofLp = c⁻¹ • (gradient f p.1).ofLp := by
      rw [gradient_geomScaleObj hc.ne']; rfl
    rw [hdg, hd, hy, genBFGSUpdate_smul_geom hc.ne']
    refine Prod.ext ?_ (by simp [gradient_geomScaleObj hc.ne'])
    rw [hg, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      show c ^ 2 * c⁻¹ = c by field_simp [hc.ne']]
    change c • p.1 - γ • (c • WithLp.toLp 2 (_ *ᵥ (gradient f p.1).ofLp)) = _
    rw [smul_comm γ c, ← smul_sub]

/-- **Geometric rescaling equivariance** of `loaBfgsIter` and `c^2` scaling of `loaBfgsMatrix`
for `0 < c`. -/
theorem loaBfgs_geomScaleObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    loaBfgsIter θ γ (geomScaleObj c f) (c • x₀)
        (loaBfgsInitState (geomScaleObj c f) (c • x₀) (c • xNeg1)) k =
      c • loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k ∧
    loaBfgsMatrix θ γ (geomScaleObj c f) (c • x₀)
        (loaBfgsInitState (geomScaleObj c f) (c • x₀) (c • xNeg1)) k =
      c ^ 2 • loaBfgsMatrix θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k := by
  have hinit : loaBfgsInitState (geomScaleObj c f) (c • x₀) (c • xNeg1) =
      ⟨c • (loaBfgsInitState f x₀ xNeg1).xPrev, c⁻¹ • (loaBfgsInitState f x₀ xNeg1).gradPrev,
        c ^ 2 • (loaBfgsInitState f x₀ xNeg1).invHess⟩ := by
    simp only [loaBfgsInitState_def, gradient_geomScaleObj hc.ne', initInvHess_geomScaleObj hc.ne']
  rw [hinit]
  exact ⟨congrArg Prod.fst (loaBfgsPair_geomScaleObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) hc k),
    congrArg (fun p ↦ p.2.invHess)
      (loaBfgsPair_geomScaleObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) hc (k + 1))⟩

private lemma loaBfgsPair_funcScaleObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    loaBfgsPair θ γ (funcScaleObj c f) x₀ ⟨s₀.xPrev, c • s₀.gradPrev, c⁻¹ • s₀.invHess⟩ k =
      ((loaBfgsPair θ γ f x₀ s₀ k).1,
        ⟨(loaBfgsPair θ γ f x₀ s₀ k).2.xPrev,
          c • (loaBfgsPair θ γ f x₀ s₀ k).2.gradPrev,
          c⁻¹ • (loaBfgsPair θ γ f x₀ s₀ k).2.invHess⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loaBfgsPair_succ, loaBfgsPair_succ, ih]; dsimp only [loaBfgsStep]
    set p := loaBfgsPair θ γ f x₀ s₀ k
    have hOrac := loaBfgsOracle_funcScaleObj hc f p.1 p.2 γ
    have hdg : (gradient (funcScaleObj c f) p.1 - c • p.2.gradPrev).ofLp =
        c • (gradient f p.1 - p.2.gradPrev).ofLp := by
      rw [gradient_funcScaleObj, ← smul_sub]; rfl
    have hg : (gradient (funcScaleObj c f) p.1).ofLp = c • (gradient f p.1).ofLp := by
      rw [gradient_funcScaleObj]; rfl
    rw [hdg, hOrac, genBFGSUpdate_smul_func hc]
    refine Prod.ext ?_ (by simp [gradient_funcScaleObj])
    rw [hg, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Function rescaling invariance** of `loaBfgsIter` and `c⁻¹` scaling of `loaBfgsMatrix`
for `0 < c`. -/
theorem loaBfgs_funcScaleObj {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    loaBfgsIter θ γ (funcScaleObj c f) x₀
        (loaBfgsInitState (funcScaleObj c f) x₀ xNeg1) k =
      loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k ∧
    loaBfgsMatrix θ γ (funcScaleObj c f) x₀
        (loaBfgsInitState (funcScaleObj c f) x₀ xNeg1) k =
      c⁻¹ • loaBfgsMatrix θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k := by
  have hinit : loaBfgsInitState (funcScaleObj c f) x₀ xNeg1 =
      ⟨(loaBfgsInitState f x₀ xNeg1).xPrev, c • (loaBfgsInitState f x₀ xNeg1).gradPrev,
        c⁻¹ • (loaBfgsInitState f x₀ xNeg1).invHess⟩ := by
    simp only [loaBfgsInitState_def, gradient_funcScaleObj, initInvHess_funcScaleObj hc.ne']
  rw [hinit]
  refine ⟨?_, ?_⟩
  · simpa [loaBfgsIter] using congrArg Prod.fst
      (loaBfgsPair_funcScaleObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) hc.ne' k)
  · simpa [loaBfgsMatrix] using congrArg (fun p ↦ p.2.invHess)
      (loaBfgsPair_funcScaleObj θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) hc.ne' (k + 1))

/-- Objective-value invariance of `loaBfgsIter` under translation, coordinate permutation,
geometric rescaling, and function rescaling. -/
theorem loaBfgs_obj_invariance {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (∀ v : EuclideanSpace ℝ (Fin n),
      translateObj v f (loaBfgsIter θ γ (translateObj v f) (x₀ + v)
        (loaBfgsInitState (translateObj v f) (x₀ + v) (xNeg1 + v)) k) =
      f (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) ∧
    (∀ σ : Equiv.Perm (Fin n),
      permObj σ f (loaBfgsIter θ γ (permObj σ f) (permMap σ x₀)
        (loaBfgsInitState (permObj σ f) (permMap σ x₀) (permMap σ xNeg1)) k) =
      f (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) ∧
    (∀ {c : ℝ}, 0 < c →
      geomScaleObj c f (loaBfgsIter θ γ (geomScaleObj c f) (c • x₀)
        (loaBfgsInitState (geomScaleObj c f) (c • x₀) (c • xNeg1)) k) =
      f (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) ∧
    (∀ {c : ℝ}, 0 < c →
      funcScaleObj c f (loaBfgsIter θ γ (funcScaleObj c f) x₀
        (loaBfgsInitState (funcScaleObj c f) x₀ xNeg1) k) =
      c * f (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) :=
  ⟨fun v ↦ by rw [(loaBfgs_translateObj θ γ f x₀ xNeg1 v k).1, translateObj_apply_add],
    fun σ ↦ by rw [(loaBfgs_permObj θ γ f x₀ xNeg1 σ k).1, permObj_apply_permMap],
    fun hc ↦ by rw [(loaBfgs_geomScaleObj θ γ f x₀ xNeg1 hc k).1, geomScaleObj_apply_smul hc.ne'],
    fun hc ↦ by rw [(loaBfgs_funcScaleObj θ γ f x₀ xNeg1 hc k).1, funcScaleObj_apply]⟩

/-- **Main principles theorem** for the learned quasi-Newton algorithm: dimension-independent
architecture (`n_i = 3`, `p = 216`, `LoaWeights ≃ (Fin 216 → ℝ)`), translation equivariance,
permutation equivariance, geometric-rescaling equivariance, and function-rescaling invariance. -/
theorem thm_principles (θ : LoaWeights) (γ : ℝ) :
    loaModelInFeatures = 3 ∧
      loaModelParamCount = 216 ∧
      Nonempty (LoaWeights ≃ (Fin 216 → ℝ)) ∧
      (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 v : EuclideanSpace ℝ (Fin n))
        (k : ℕ),
        loaBfgsIter θ γ (translateObj v f) (x₀ + v)
            (loaBfgsInitState (translateObj v f) (x₀ + v) (xNeg1 + v)) k =
          loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k + v) ∧
      (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
        (σ : Equiv.Perm (Fin n)) (k : ℕ),
        loaBfgsIter θ γ (permObj σ f) (permMap σ x₀)
            (loaBfgsInitState (permObj σ f) (permMap σ x₀) (permMap σ xNeg1)) k =
          permMap σ (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) ∧
      (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
        {c : ℝ}, 0 < c → ∀ k : ℕ,
        loaBfgsIter θ γ (geomScaleObj c f) (c • x₀)
            (loaBfgsInitState (geomScaleObj c f) (c • x₀) (c • xNeg1)) k =
          c • loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k) ∧
      (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
        {c : ℝ}, 0 < c → ∀ k : ℕ,
        loaBfgsIter θ γ (funcScaleObj c f) x₀
            (loaBfgsInitState (funcScaleObj c f) x₀ xNeg1) k =
          loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k) := by
  refine ⟨rfl, rfl, ⟨loaWeightsEquivFin⟩, ?_, ?_, ?_, ?_⟩
  · intro n f x₀ xNeg1 v k; exact (loaBfgs_translateObj θ γ f x₀ xNeg1 v k).1
  · intro n f x₀ xNeg1 σ k; exact (loaBfgs_permObj θ γ f x₀ xNeg1 σ k).1
  · intro n f x₀ xNeg1 c hc k; exact (loaBfgs_geomScaleObj θ γ f x₀ xNeg1 hc k).1
  · intro n f x₀ xNeg1 c hc k; exact (loaBfgs_funcScaleObj θ γ f x₀ xNeg1 hc k).1

private lemma bfgsPair_orthObj {n : ℕ} (γ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    bfgsPair γ (orthObj P f) (orthMap P x₀)
        ⟨orthMap P s₀.xPrev, orthMap P s₀.gradPrev, P * s₀.invHess * Pᵀ⟩ k =
      (orthMap P (bfgsPair γ f x₀ s₀ k).1,
        ⟨orthMap P (bfgsPair γ f x₀ s₀ k).2.xPrev,
          orthMap P (bfgsPair γ f x₀ s₀ k).2.gradPrev,
          P * (bfgsPair γ f x₀ s₀ k).2.invHess * Pᵀ⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bfgsPair_succ, bfgsPair_succ, ih]
    dsimp only [bfgsStep]
    set p := bfgsPair γ f x₀ s₀ k
    have hdg : (gradient (orthObj P f) (orthMap P p.1) - orthMap P p.2.gradPrev).ofLp =
        P *ᵥ (gradient f p.1 - p.2.gradPrev).ofLp := by
      rw [gradient_orthObj hP, ← orthMap_sub]; rfl
    have hd : (orthMap P p.1 - orthMap P p.2.xPrev).ofLp =
        P *ᵥ (p.1 - p.2.xPrev).ofLp := by
      rw [← orthMap_sub]; rfl
    have hB : genBFGSUpdate (P * p.2.invHess * Pᵀ)
        (gradient (orthObj P f) (orthMap P p.1) - orthMap P p.2.gradPrev).ofLp
        (orthMap P p.1 - orthMap P p.2.xPrev).ofLp
        (orthMap P p.1 - orthMap P p.2.xPrev).ofLp =
        P * genBFGSUpdate p.2.invHess (gradient f p.1 - p.2.gradPrev).ofLp
            (p.1 - p.2.xPrev).ofLp (p.1 - p.2.xPrev).ofLp * Pᵀ := by
      rw [hdg, hd, genBFGSUpdate_orth_conj hP]
    have hg : (gradient (orthObj P f) (orthMap P p.1)).ofLp = P *ᵥ (gradient f p.1).ofLp := by
      rw [gradient_orthObj hP]; rfl
    rw [hB]
    refine Prod.ext ?_ (by simp [gradient_orthObj hP])
    rw [hg, orth_conj_mulVec hP]
    change orthMap P p.1 - γ • orthMap P (WithLp.toLp 2 (_ *ᵥ (gradient f p.1).ofLp)) = _
    rw [← orthMap_smul, ← orthMap_sub]

/-- **Full orthogonal equivariance of vanilla BFGS**: for every orthogonal matrix `P`,
`bfgsIter` transforms equivariantly via `orthMap P` and `bfgsMatrix` transforms by conjugation
`P * B_k * Pᵀ`. -/
theorem bfgs_orthObj {n : ℕ} (γ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    bfgsIter γ (orthObj P f) (orthMap P x₀)
        (loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1)) k =
      orthMap P (bfgsIter γ f x₀ (loaBfgsInitState f x₀ xNeg1) k) ∧
    bfgsMatrix γ (orthObj P f) (orthMap P x₀)
        (loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1)) k =
      P * bfgsMatrix γ f x₀ (loaBfgsInitState f x₀ xNeg1) k * Pᵀ := by
  have hinit : loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1) =
      ⟨orthMap P (loaBfgsInitState f x₀ xNeg1).xPrev,
        orthMap P (loaBfgsInitState f x₀ xNeg1).gradPrev,
        P * (loaBfgsInitState f x₀ xNeg1).invHess * Pᵀ⟩ := by
    simp only [loaBfgsInitState_def, gradient_orthObj hP, initInvHess_orthObj hP, initInvHess_def,
      orth_conj_smul_one hP]
  rw [hinit]
  exact ⟨congrArg Prod.fst (bfgsPair_orthObj γ hP f x₀ (loaBfgsInitState f x₀ xNeg1) k),
    congrArg (fun p ↦ p.2.invHess)
      (bfgsPair_orthObj γ hP f x₀ (loaBfgsInitState f x₀ xNeg1) (k + 1))⟩

/-- **All five optimization principles and full orthogonal equivariance for vanilla BFGS**. -/
theorem bfgs_principles (γ : ℝ) :
    (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 v : EuclideanSpace ℝ (Fin n))
      (k : ℕ), bfgsIter γ (translateObj v f) (x₀ + v)
        (loaBfgsInitState (translateObj v f) (x₀ + v) (xNeg1 + v)) k =
      bfgsIter γ f x₀ (loaBfgsInitState f x₀ xNeg1) k + v) ∧
    (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
      {P : Matrix (Fin n) (Fin n) ℝ}, P ∈ Matrix.orthogonalGroup (Fin n) ℝ → ∀ k : ℕ,
      bfgsIter γ (orthObj P f) (orthMap P x₀)
        (loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1)) k =
      orthMap P (bfgsIter γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) ∧
    (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
      (σ : Equiv.Perm (Fin n)) (k : ℕ), bfgsIter γ (permObj σ f) (permMap σ x₀)
        (loaBfgsInitState (permObj σ f) (permMap σ x₀) (permMap σ xNeg1)) k =
      permMap σ (bfgsIter γ f x₀ (loaBfgsInitState f x₀ xNeg1) k)) ∧
    (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
      {c : ℝ}, 0 < c → ∀ k : ℕ, bfgsIter γ (geomScaleObj c f) (c • x₀)
        (loaBfgsInitState (geomScaleObj c f) (c • x₀) (c • xNeg1)) k =
      c • bfgsIter γ f x₀ (loaBfgsInitState f x₀ xNeg1) k) ∧
    (∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
      {c : ℝ}, 0 < c → ∀ k : ℕ, bfgsIter γ (funcScaleObj c f) x₀
        (loaBfgsInitState (funcScaleObj c f) x₀ xNeg1) k =
      bfgsIter γ f x₀ (loaBfgsInitState f x₀ xNeg1) k) := by
  refine ⟨fun f x₀ xNeg1 v k ↦ ?_, fun f x₀ xNeg1 P hP k ↦ (bfgs_orthObj γ hP f x₀ xNeg1 k).1,
    fun f x₀ xNeg1 σ k ↦ ?_, fun f x₀ xNeg1 c hc k ↦ ?_, fun f x₀ xNeg1 c hc k ↦ ?_⟩ <;>
    simp only [← loaBfgsIter_eq_bfgsIter_of_isBfgsInit isBfgsInitWeights_loaWeightsInit]
  · exact (loaBfgs_translateObj loaWeightsInit γ f x₀ xNeg1 v k).1
  · exact (loaBfgs_permObj loaWeightsInit γ f x₀ xNeg1 σ k).1
  · exact (loaBfgs_geomScaleObj loaWeightsInit γ f x₀ xNeg1 hc k).1
  · exact (loaBfgs_funcScaleObj loaWeightsInit γ f x₀ xNeg1 hc k).1

private lemma gradient_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  simpa using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 1 0 x

private lemma initInvHess_finTwo_e0 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ xNeg1 : EuclideanSpace ℝ (Fin 2)}
    (hdg : gradient f x₀ - gradient f xNeg1 = WithLp.toLp 2 ![1, 0])
    (hd : x₀ - xNeg1 = WithLp.toLp 2 ![1, 0]) :
    initInvHess f x₀ xNeg1 = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hinner : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
      WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)⟫_ℝ = (1 : ℝ) := by
    rw [PiLp.inner_apply]; norm_num [Fin.sum_univ_two]
  have hnorm : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = (1 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hinner]
  simp only [initInvHess_def, initBBGamma_def, hdg, hd, hinner, hnorm, div_one, mul_one]

/-- **Failure of general orthogonal equivariance for `loaBfgsIter`**: there exist weights `θ`,
step size `γ`, objective `f ∈ IsObjFn`, initial points `(x₀, x_{-1})`, an orthogonal matrix `P`,
and iteration count `K` such that `loaBfgsIter` on the `P`-rotated problem differs from `orthMap P`
applied to `loaBfgsIter` on the original problem. -/
theorem not_orthEquiv_loaBfgs :
    ∃ (θ : LoaWeights) (γ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ xNeg1 : EuclideanSpace ℝ (Fin 2)) (P : Matrix (Fin 2) (Fin 2) ℝ) (K : ℕ),
      IsObjFn f ∧ P ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        loaBfgsIter θ γ (orthObj P f) (orthMap P x₀)
          (loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1)) K ≠
        orthMap P (loaBfgsIter θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) K) := by
  let θ : LoaWeights :=
    { w1 := 0, w2 := 0, w3 := 0
      w4 := Matrix.of fun i j ↦ if i = 0 ∧ j = 4 then (1 : ℝ) else 0
      w5 := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], wLin := ![0, 0, 0, 0, 1, 0] }
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let xNeg1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • Matrix.of ![ ![-3, 4], ![4, 3] ]
  have hP : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hModel : ∀ M : Matrix (Fin 2) (Fin 3) ℝ, ∀ i : Fin 2,
      loaModel θ M i = NeuralNetwork.relu (M i 1) + M i 1 := fun M i ↦ by
    have hAvg : loaAvgFeat θ M = 0 := by simp [loaAvgFeat_def, loaBlock1_def, θ]
    have hmul : θ.w4 *ᵥ loaConcat 0 (M i) =
        fun k : Fin 12 ↦ if k = 0 then M i 1 else 0 := by
      ext k; fin_cases k <;> simp [θ, Matrix.mulVec, dotProduct]
    have hB2 : loaBlock2 θ (loaConcat 0 (M i)) = NeuralNetwork.relu (M i 1) := by
      simp [loaBlock2_def, hmul, θ, dotProduct, Fin.sum_univ_succ, NeuralNetwork.relu_zero]
    have hSkip : loaSkipLin θ (loaConcat 0 (M i)) = M i 1 := by
      simp [loaSkipLin_def, θ, dotProduct, Fin.sum_univ_succ]
    simp only [loaModel_apply, hAvg, hB2, hSkip]
  have hgradf : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = x := gradient_half_norm_sq
  have hinit_orig : initInvHess f x₀ xNeg1 = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    initInvHess_finTwo_e0 (by ext i; fin_cases i <;> simp [hgradf, x₀, xNeg1])
      (by ext i; fin_cases i <;> simp [x₀, xNeg1])
  have hx1_orig : loaBfgsIter θ 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1 =
      WithLp.toLp 2 ![0, 1 / 5] := by
    rw [loaBfgsIter_succ, loaBfgsIter_zero, loaBfgsMatrix_eq_genBFGSUpdate]
    simp only [loaBfgsIter_zero, loaBfgsStateAt_zero, loaBfgsInitState_xPrev,
      loaBfgsInitState_gradPrev, loaBfgsInitState_invHess]
    have hy : loaModel θ (loaBfgsOracle f x₀ (loaBfgsInitState f x₀ xNeg1) 1) = ![2, 0] := by
      ext i; rw [hModel, loaBfgsOracle_col_one]; fin_cases i
      · simp [x₀, xNeg1, NeuralNetwork.relu_eq_self_of_nonneg]; norm_num
      · simp [x₀, xNeg1, NeuralNetwork.relu_zero]
    rw [hy, hinit_orig]; ext i; fin_cases i <;>
      norm_num [genBFGSUpdate_apply, hgradf, x₀, xNeg1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hx1_rot_zero :
      (loaBfgsIter θ 1 (orthObj P f) (orthMap P x₀)
        (loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1)) 1).ofLp 0 =
        (4 / 25 : ℝ) + 36 / 1025 - 36 / 1681 := by
    set s₀' := loaBfgsInitState (orthObj P f) (orthMap P x₀) (orthMap P xNeg1)
    have hx0' : orthMap P x₀ = WithLp.toLp 2 ![1 / 5, 7 / 5] := by
      ext i; fin_cases i <;>
        norm_num [P, x₀, orthMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hxNeg1' : orthMap P xNeg1 = WithLp.toLp 2 ![4 / 5, 3 / 5] := by
      ext i; fin_cases i <;>
        norm_num [P, xNeg1, orthMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hg0' : gradient (orthObj P f) (orthMap P x₀) = WithLp.toLp 2 ![1 / 5, 7 / 5] := by
      rw [gradient_orthObj hP, hgradf, hx0']
    have hgNeg1' : s₀'.gradPrev = WithLp.toLp 2 ![4 / 5, 3 / 5] := by
      change gradient (orthObj P f) (orthMap P xNeg1) = _; rw [gradient_orthObj hP, hgradf, hxNeg1']
    have hpx' : s₀'.xPrev = WithLp.toLp 2 ![4 / 5, 3 / 5] := hxNeg1'
    have hBprev' : s₀'.invHess = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      change initInvHess (orthObj P f) (orthMap P x₀) (orthMap P xNeg1) = _
      rw [initInvHess_orthObj hP, hinit_orig]
    have hy' : loaModel θ (loaBfgsOracle (orthObj P f) (orthMap P x₀) s₀' 1) =
        ![-3 / 5, 8 / 5] := by
      ext i; rw [hModel, loaBfgsOracle_col_one, hx0', hpx']; fin_cases i
      · norm_num [NeuralNetwork.relu_eq_zero_of_nonpos]
      · norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
    rw [loaBfgsIter_succ, loaBfgsIter_zero, loaBfgsMatrix_eq_genBFGSUpdate]
    simp only [loaBfgsIter_zero, loaBfgsStateAt_zero]
    rw [hy', hg0', hx0', hpx', hgNeg1', hBprev']
    norm_num [genBFGSUpdate_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrhs_zero : (orthMap P (loaBfgsIter θ 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1)).ofLp 0 =
      4 / 25 := by
    rw [hx1_orig]; norm_num [P, orthMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨θ, 1, f, x₀, xNeg1, P, 1, isObjFn_half_norm_sq, hP, fun hEq ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hEq
  rw [hx1_rot_zero, hrhs_zero] at h0; norm_num at h0

end Principles

/-! ### Training Loss, Invariances, and BFGS-Coinciding Initialization -/

section TrainingLoss

/-- A training problem in dimension `n`, consisting of an objective function `f`, starting point
`x₀`, and auxiliary previous point `x_{-1}`. -/
@[ext]
structure TrainProblem (n : ℕ) where
  /-- Objective function `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Starting point `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary previous point `x_{-1}` used to initialize `B_{-1}` and initial differences. -/
  xNeg1 : EuclideanSpace ℝ (Fin n)

/-- Suboptimality gap `f(x) - inf_{y} f(y)`. -/
noncomputable def optSuboptGap {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := f x - sInf (Set.range f)

lemma optSuboptGap_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : optSuboptGap f x = f x - sInf (Set.range f) := rfl

/-- Nonnegativity of `optSuboptGap f x` when `f` is bounded below. -/
theorem optSuboptGap_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : BddBelow (Set.range f)) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ optSuboptGap f x :=
  sub_nonneg.mpr (csInf_le hf ⟨x, rfl⟩)

/-- Relative suboptimality training loss averaged across `D` variable-dimension problems after
`K` steps of LOA-BFGS relative to vanilla BFGS. -/
noncomputable def trainLoss {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n) : ℝ :=
  (1 / (D : ℝ)) * ∑ j : Fin D,
    let p := probs j
    Real.log (1 + optSuboptGap p.2.f
        (loaBfgsIter θ γ p.2.f p.2.x₀ (loaBfgsInitState p.2.f p.2.x₀ p.2.xNeg1) K) /
      optSuboptGap p.2.f
        (bfgsIter γ p.2.f p.2.x₀ (loaBfgsInitState p.2.f p.2.x₀ p.2.xNeg1) K))

lemma trainLoss_def {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n) :
    trainLoss θ K γ probs =
      (1 / (D : ℝ)) * ∑ j : Fin D,
        let p := probs j
        Real.log (1 + optSuboptGap p.2.f
            (loaBfgsIter θ γ p.2.f p.2.x₀ (loaBfgsInitState p.2.f p.2.x₀ p.2.xNeg1) K) /
          optSuboptGap p.2.f
            (bfgsIter γ p.2.f p.2.x₀ (loaBfgsInitState p.2.f p.2.x₀ p.2.xNeg1) K)) := rfl

private lemma gradient_add_const {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gradient (fun y ↦ f y + c) x = gradient f x := by
  simp [gradient, fderiv_add_const]

private lemma loaBfgsPair_add_const {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    loaBfgsPair θ γ (fun y ↦ f y + c) x₀
        (loaBfgsInitState (fun y ↦ f y + c) x₀ xNeg1) k =
      loaBfgsPair θ γ f x₀ (loaBfgsInitState f x₀ xNeg1) k := by
  have hinit : loaBfgsInitState (fun y ↦ f y + c) x₀ xNeg1 = loaBfgsInitState f x₀ xNeg1 := by
    simp [loaBfgsInitState_def, initInvHess_def, initBBGamma_def]
  rw [hinit]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loaBfgsPair_succ, loaBfgsPair_succ, ih]
    simp [loaBfgsStep, loaBfgsOracle_def]

private lemma sInf_range_add_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : BddBelow (Set.range f)) (c : ℝ) :
    sInf (Set.range fun y ↦ f y + c) = sInf (Set.range f) + c := by
  have hbdd' : BddBelow (Set.range fun y ↦ f y + c) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨m + c, by rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, rfl⟩]⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨y, rfl⟩; linarith [csInf_le hf ⟨y, rfl⟩]))
  have h1 : sInf (Set.range fun y ↦ f y + c) - c ≤ sInf (Set.range f) :=
    le_csInf (Set.range_nonempty f) (by rintro _ ⟨y, rfl⟩; linarith [csInf_le hbdd' ⟨y, rfl⟩])
  linarith

private lemma optSuboptGap_add_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : BddBelow (Set.range f)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    optSuboptGap (fun y ↦ f y + c) x = optSuboptGap f x := by
  simp only [optSuboptGap_def, sInf_range_add_const hf]; ring

/-- Invariance of `trainLoss` under shifting each lower-bounded objective function `f_j` by an
arbitrary constant `c_j`. -/
theorem trainLoss_add_const {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (hbdd : ∀ j : Fin D, BddBelow (Set.range (probs j).2.f)) (c : Fin D → ℝ) :
    trainLoss θ K γ
        (fun j ↦ ⟨(probs j).1, ⟨fun y ↦ (probs j).2.f y + c j, (probs j).2.x₀,
          (probs j).2.xNeg1⟩⟩) =
      trainLoss θ K γ probs := by
  rw [trainLoss_def, trainLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
  have hloa : loaBfgsIter θ γ (fun y ↦ (probs j).2.f y + c j) (probs j).2.x₀
      (loaBfgsInitState (fun y ↦ (probs j).2.f y + c j) (probs j).2.x₀ (probs j).2.xNeg1) K =
      loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K :=
    congrArg Prod.fst (loaBfgsPair_add_const θ γ (probs j).2.f (c j)
      (probs j).2.x₀ (probs j).2.xNeg1 K)
  have hbfgs : bfgsIter γ (fun y ↦ (probs j).2.f y + c j) (probs j).2.x₀
      (loaBfgsInitState (fun y ↦ (probs j).2.f y + c j) (probs j).2.x₀ (probs j).2.xNeg1) K =
      bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K := by
    simp only [← loaBfgsIter_eq_bfgsIter_of_isBfgsInit isBfgsInitWeights_loaWeightsInit]
    exact congrArg Prod.fst (loaBfgsPair_add_const loaWeightsInit γ (probs j).2.f (c j)
      (probs j).2.x₀ (probs j).2.xNeg1 K)
  rw [hloa, hbfgs, optSuboptGap_add_const (hbdd j), optSuboptGap_add_const (hbdd j)]

private lemma range_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set.range (translateObj v f) = Set.range f := by
  ext r; exact ⟨fun ⟨y, hy⟩ ↦ ⟨y - v, hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨x + v, by rw [translateObj_apply_add, hx]⟩⟩

private lemma range_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set.range (permObj σ f) = Set.range f := by
  ext r; exact ⟨fun ⟨y, hy⟩ ↦ ⟨permMap σ⁻¹ y, hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨permMap σ x, by rw [permObj_apply_permMap, hx]⟩⟩

private lemma sInf_range_funcScaleObj {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : BddBelow (Set.range f)) {a : ℝ} (ha : 0 < a) :
    sInf (Set.range (funcScaleObj a f)) = a * sInf (Set.range f) := by
  have hbdd' : BddBelow (Set.range (funcScaleObj a f)) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨a * m, by rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨y, rfl⟩) ha.le⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hf ⟨y, rfl⟩) ha.le))
  exact (div_le_iff₀' ha).mp (le_csInf (Set.range_nonempty f)
    (by rintro _ ⟨y, rfl⟩; exact (div_le_iff₀' ha).mpr (csInf_le hbdd' ⟨y, rfl⟩)))

/-- Invariance of `trainLoss` under per-problem translations `v_j`. -/
theorem trainLoss_translateObj {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (v : ∀ j : Fin D, EuclideanSpace ℝ (Fin (probs j).1)) :
    trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨translateObj (v j) (probs j).2.f,
      (probs j).2.x₀ + v j, (probs j).2.xNeg1 + v j⟩⟩) = trainLoss θ K γ probs := by
  rw [trainLoss_def, trainLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
  rw [(loaBfgs_translateObj θ γ (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (v j) K).1,
    (bfgs_principles γ).1 (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (v j) K,
    optSuboptGap_def, optSuboptGap_def, translateObj_apply_add, translateObj_apply_add,
    range_translateObj]
  rfl

/-- Invariance of `trainLoss` under per-problem coordinate permutations `σ_j`. -/
theorem trainLoss_permObj {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (σ : ∀ j : Fin D, Equiv.Perm (Fin (probs j).1)) :
    trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨permObj (σ j) (probs j).2.f,
      permMap (σ j) (probs j).2.x₀, permMap (σ j) (probs j).2.xNeg1⟩⟩) =
      trainLoss θ K γ probs := by
  rw [trainLoss_def, trainLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
  rw [(loaBfgs_permObj θ γ (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (σ j) K).1,
    (bfgs_principles γ).2.2.1 (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (σ j) K,
    optSuboptGap_def, optSuboptGap_def, permObj_apply_permMap, permObj_apply_permMap,
    range_permObj]
  rfl

/-- Invariance of `trainLoss` under per-problem positive geometric rescalings `c_j > 0`. -/
theorem trainLoss_geomScaleObj {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    {c : Fin D → ℝ} (hc : ∀ j : Fin D, 0 < c j) :
    trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨geomScaleObj (c j) (probs j).2.f,
      c j • (probs j).2.x₀, c j • (probs j).2.xNeg1⟩⟩) = trainLoss θ K γ probs := by
  rw [trainLoss_def, trainLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
  rw [(loaBfgs_geomScaleObj θ γ (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (hc j) K).1,
    (bfgs_principles γ).2.2.2.1 (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (hc j) K,
    optSuboptGap_def, optSuboptGap_def, geomScaleObj_apply_smul (hc j).ne',
    geomScaleObj_apply_smul (hc j).ne', range_geomScaleObj (hc j).ne']
  rfl

/-- Invariance of `trainLoss` under per-problem positive function rescalings `a_j > 0` for
lower-bounded objectives. -/
theorem trainLoss_funcScaleObj {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (hbdd : ∀ j : Fin D, BddBelow (Set.range (probs j).2.f))
    {a : Fin D → ℝ} (ha : ∀ j : Fin D, 0 < a j) :
    trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨funcScaleObj (a j) (probs j).2.f,
      (probs j).2.x₀, (probs j).2.xNeg1⟩⟩) = trainLoss θ K γ probs := by
  rw [trainLoss_def, trainLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
  rw [(loaBfgs_funcScaleObj θ γ (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (ha j) K).1,
    (bfgs_principles γ).2.2.2.2 (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1 (ha j) K,
    optSuboptGap_def, optSuboptGap_def, funcScaleObj_apply, funcScaleObj_apply,
    sInf_range_funcScaleObj (hbdd j) (ha j), ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ (ha j).ne']
  rfl

/-- Combined invariance of `trainLoss` under per-problem translations, coordinate permutations,
positive geometric rescalings, and positive function rescalings. -/
theorem trainLoss_invariant_transforms {D : ℕ} (θ : LoaWeights) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (hbdd : ∀ j : Fin D, BddBelow (Set.range (probs j).2.f)) :
    (∀ v : ∀ j : Fin D, EuclideanSpace ℝ (Fin (probs j).1),
      trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨translateObj (v j) (probs j).2.f,
        (probs j).2.x₀ + v j, (probs j).2.xNeg1 + v j⟩⟩) = trainLoss θ K γ probs) ∧
    (∀ σ : ∀ j : Fin D, Equiv.Perm (Fin (probs j).1),
      trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨permObj (σ j) (probs j).2.f,
        permMap (σ j) (probs j).2.x₀, permMap (σ j) (probs j).2.xNeg1⟩⟩) =
        trainLoss θ K γ probs) ∧
    (∀ {c : Fin D → ℝ}, (∀ j : Fin D, 0 < c j) →
      trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨geomScaleObj (c j) (probs j).2.f,
        c j • (probs j).2.x₀, c j • (probs j).2.xNeg1⟩⟩) = trainLoss θ K γ probs) ∧
    (∀ {a : Fin D → ℝ}, (∀ j : Fin D, 0 < a j) →
      trainLoss θ K γ (fun j ↦ ⟨(probs j).1, ⟨funcScaleObj (a j) (probs j).2.f,
        (probs j).2.x₀, (probs j).2.xNeg1⟩⟩) = trainLoss θ K γ probs) :=
  ⟨fun v ↦ trainLoss_translateObj θ K γ probs v, fun σ ↦ trainLoss_permObj θ K γ probs σ,
    fun hc ↦ trainLoss_geomScaleObj θ K γ probs hc,
    fun ha ↦ trainLoss_funcScaleObj θ K γ probs hbdd ha⟩

/-- When `0 < D`, `IsBfgsInitWeights θ`, and every BFGS baseline suboptimality gap is nonzero,
the training loss equals `Real.log 2` regardless of the dimension and problem set. -/
theorem trainLoss_eq_log_two_of_isBfgsInit {D : ℕ} (hD : 0 < D) {θ : LoaWeights}
    (hθ : IsBfgsInitWeights θ) (K : ℕ) (γ : ℝ)
    (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (hgap : ∀ j : Fin D,
      optSuboptGap (probs j).2.f (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) ≠ 0) :
    trainLoss θ K γ probs = Real.log 2 := by
  rw [trainLoss_def]
  have hterm : ∀ j : Fin D, Real.log (1 + optSuboptGap (probs j).2.f
      (loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) /
      optSuboptGap (probs j).2.f (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K)) =
      Real.log 2 := fun j ↦ by
    rw [loaBfgsIter_eq_bfgsIter_of_isBfgsInit hθ, div_self (hgap j)]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hD0]

/-- If `0 < D`, every LOA-BFGS suboptimality gap is nonnegative, every BFGS baseline gap is
strictly positive, and `trainLoss θ K γ probs < Real.log 2`, then on at least one training problem
LOA-BFGS strictly improves upon vanilla BFGS at iteration `K`. -/
theorem exists_lt_bfgs_of_trainLoss_lt_log_two {D : ℕ} (hD : 0 < D) (θ : LoaWeights)
    (K : ℕ) (γ : ℝ) (probs : Fin D → Σ n : ℕ, TrainProblem n)
    (hnonneg : ∀ j : Fin D, 0 ≤ optSuboptGap (probs j).2.f
      (loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K))
    (hpos : ∀ j : Fin D, 0 < optSuboptGap (probs j).2.f
      (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K))
    (hloss : trainLoss θ K γ probs < Real.log 2) :
    ∃ j : Fin D,
      (probs j).2.f (loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) <
      (probs j).2.f (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) := by
  by_contra h; push Not at h
  have hterm : ∀ j : Fin D, Real.log 2 ≤ Real.log (1 + optSuboptGap (probs j).2.f
      (loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) /
      optSuboptGap (probs j).2.f (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K)) := fun j ↦ by
    have hgap_le : optSuboptGap (probs j).2.f (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) ≤
        optSuboptGap (probs j).2.f (loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
          (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) :=
      sub_le_sub_right (h j) _
    have h1_le := (one_le_div (hpos j)).2 hgap_le
    have hdiv_nn := div_nonneg (hnonneg j) (hpos j).le
    exact (Real.log_le_log_iff (by norm_num) (by linarith)).2 (by linarith)
  have hsum : (D : ℝ) * Real.log 2 ≤ ∑ j : Fin D, Real.log (1 + optSuboptGap (probs j).2.f
      (loaBfgsIter θ γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K) /
      optSuboptGap (probs j).2.f (bfgsIter γ (probs j).2.f (probs j).2.x₀
        (loaBfgsInitState (probs j).2.f (probs j).2.x₀ (probs j).2.xNeg1) K)) := by
    calc (D : ℝ) * Real.log 2 = ∑ _j : Fin D, Real.log 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hterm j
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hle : Real.log 2 ≤ trainLoss θ K γ probs := by
    rw [trainLoss_def, one_div, ← div_eq_inv_mul, le_div_iff₀' hDpos]; exact hsum
  linarith

private lemma hasGradientAt_anisotropicQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + 3 * y 1 ^ 2))
      (WithLp.toLp 2 ![x 0, 3 * x 1]) x := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hL0 : ∀ y : EuclideanSpace ℝ (Fin 2), L0 y = y 0 := fun y ↦ by
    simp [L0, PiLp.inner_apply, Fin.sum_univ_two]
  have hL1 : ∀ y : EuclideanSpace ℝ (Fin 2), L1 y = y 1 := fun y ↦ by
    simp [L1, PiLp.inner_apply, Fin.sum_univ_two]
  have hf : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + 3 * y 1 ^ 2)) =
      fun y ↦ (1 / 2 : ℝ) * (L0 y ^ 2 + 3 * L1 y ^ 2) := by ext y; simp [hL0, hL1]
  rw [hf, hasGradientAt_iff_hasFDerivAt]
  refine (((L0.hasFDerivAt.pow 2).add ((L1.hasFDerivAt.pow 2).const_mul 3)).const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext z; simp [L0, L1, hL0, hL1, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Concrete `Fin 2` non-vacuity witness for `trainLoss`: on an anisotropic quadratic objective
`f(x) = (1 / 2) * (x 0 ^ 2 + 3 * x 1 ^ 2)` (`IsObjFn f`), `loaWeightsInit` achieves
`trainLoss = Real.log 2`, while a concrete trained weight `θ` achieves `trainLoss θ 1 1 probs <
Real.log 2` and strictly improves the objective value over vanilla BFGS. -/
theorem exists_finTwo_trainLoss_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 3 * x 1 ^ 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xNeg1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let probs : Fin 1 → Σ n : ℕ, TrainProblem n := fun _ ↦ ⟨2, ⟨f, x₀, xNeg1⟩⟩
    let θ : LoaWeights :=
      { w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, wLin := ![0, 0, 0, 0, 1, -(5 / 8)] }
    IsObjFn f ∧ trainLoss loaWeightsInit 1 1 probs = Real.log 2 ∧
      0 < optSuboptGap f (bfgsIter 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) ∧
      trainLoss θ 1 1 probs < Real.log 2 ∧
      f (loaBfgsIter θ 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) <
        f (bfgsIter 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) := by
  intro f x₀ xNeg1 probs θ
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hf_obj : IsObjFn f := by
    refine ⟨⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩, ?_⟩
    have hf_eq : f = fun y ↦ (1 / 2 : ℝ) * (L0 y ^ 2 + 3 * L1 y ^ 2) := by
      ext y; simp [f, L0, L1, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hf_eq]
    exact contDiff_const.mul ((L0.contDiff.pow 2).add (contDiff_const.mul (L1.contDiff.pow 2)))
  have hgradf : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = WithLp.toLp 2 ![x 0, 3 * x 1] :=
    fun x ↦ (hasGradientAt_anisotropicQuad x).gradient
  have hsInf : sInf (Set.range f) = 0 := le_antisymm
    (csInf_le hf_obj.1 ⟨0, by simp [f]⟩)
    (le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; positivity))
  have hinit : initInvHess f x₀ xNeg1 = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    initInvHess_finTwo_e0 (by ext i; fin_cases i <;> simp [hgradf, x₀, xNeg1])
      (by ext i; fin_cases i <;> simp [x₀, xNeg1])
  have hx_bfgs : bfgsIter 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1 =
      WithLp.toLp 2 ![0, -(7 / 5)] := by
    rw [bfgsIter_succ, bfgsIter_zero, bfgsMatrix_eq_genBFGSUpdate]
    simp only [bfgsIter_zero, bfgsStateAt_zero, loaBfgsInitState_xPrev,
      loaBfgsInitState_gradPrev, loaBfgsInitState_invHess]
    rw [hinit]; ext i; fin_cases i <;>
      norm_num [genBFGSUpdate_apply, hgradf, x₀, xNeg1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hx_loa : loaBfgsIter θ 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1 =
      WithLp.toLp 2 ![0, -(4 / 5)] := by
    rw [loaBfgsIter_succ, loaBfgsIter_zero, loaBfgsMatrix_eq_genBFGSUpdate]
    simp only [loaBfgsIter_zero, loaBfgsStateAt_zero, loaBfgsInitState_xPrev,
      loaBfgsInitState_gradPrev, loaBfgsInitState_invHess]
    have hy : loaModel θ (loaBfgsOracle f x₀ (loaBfgsInitState f x₀ xNeg1) 1) =
        ![3 / 2, 3 / 2] := by
      ext i
      simp only [loaModel_apply, loaBlock2_def, loaSkipLin_def, θ, zero_dotProduct, zero_add,
        loaBfgsInitState_def, hinit]
      fin_cases i <;>
        norm_num [loaBfgsOracle_apply, hgradf, x₀, xNeg1, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two, Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_zero_eq_one]
    rw [hy, hinit]; ext i; fin_cases i <;>
      norm_num [genBFGSUpdate_apply, hgradf, x₀, xNeg1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hgap_bfgs : optSuboptGap f (bfgsIter 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) =
      147 / 50 := by rw [optSuboptGap_def, hsInf, sub_zero, hx_bfgs]; norm_num [f]
  have hgap_loa : optSuboptGap f (loaBfgsIter θ 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) =
      24 / 25 := by rw [optSuboptGap_def, hsInf, sub_zero, hx_loa]; norm_num [f]
  have hgap_bfgs_pos : 0 < optSuboptGap f (bfgsIter 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) := by
    rw [hgap_bfgs]; norm_num
  have hinit_loss : trainLoss loaWeightsInit 1 1 probs = Real.log 2 :=
    trainLoss_eq_log_two_of_isBfgsInit (by decide) isBfgsInitWeights_loaWeightsInit 1 1
      probs fun _ ↦ hgap_bfgs_pos.ne'
  have hloss_lt : trainLoss θ 1 1 probs < Real.log 2 := by
    rw [trainLoss_def]; dsimp only [probs]; rw [hgap_loa, hgap_bfgs]; norm_num
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hf_lt : f (loaBfgsIter θ 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) <
      f (bfgsIter 1 f x₀ (loaBfgsInitState f x₀ xNeg1) 1) := by
    rw [hx_loa, hx_bfgs]; norm_num [f]
  exact ⟨hf_obj, hinit_loss, hgap_bfgs_pos, hloss_lt, hf_lt⟩

end TrainingLoss

end Papers.arxiv_2405_18222
