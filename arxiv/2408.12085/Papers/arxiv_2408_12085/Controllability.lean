module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Analysis.Calculus.VectorField
public import Papers.arxiv_2408_12085.Preliminaries

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Controllability of Temporal Hypergraphs

Section III of *Controllability and Observability of Temporal Hypergraphs* by Anqi Dong, Xin Mao,
and Can Chen (`arXiv:2408.12085v1`) under standard Lean axioms.

## Main declarations

- **Lie brackets and drift brackets**: `vecFieldJacobian`, `vecFieldJacobian_mulVec`,
  `IsSymmetricTemporalFamily.vecFieldJacobian_temporalHypergraphDrift`, `vecLieBracket`,
  `vecLieBracket_eq_fderiv`, `vecLieBracket_eq_jacobian_sub`, `vecLieBracket_const_right`,
  `timeLieBracket`, `IsSymmetricTemporalFamily.timeLieBracket_temporalHypergraphDrift`.
- **Controllability recursion, homogeneous case, and linear case**: `CtrlColIdx`, `card_ctrlColIdx`,
  `paperDriftStep`, `lieDriftStep`, `inputBracketStep`, `paperCtrlCol`, `lieCtrlCol`,
  `paperCtrlBlock`, `lieCtrlBlock`, `paperControllabilityMatrix`, `lieControllabilityMatrix`,
  `homoPaperControllabilityMatrix`, `homoLieControllabilityMatrix`,
  `paperControllabilityMatrix_eq_homoPaperControllabilityMatrix`,
  `lieControllabilityMatrix_eq_homoLieControllabilityMatrix`, `linearCtrlBlock`,
  `linearControllabilityMatrix`, `lieControllabilityMatrix_two_eq_paperControllabilityMatrix_two`,
  `rank_paperControllabilityMatrix_two`, `rank_lieControllabilityMatrix_two`,
  `rank_linearControllabilityMatrix_const_eq_controllabilityRank`,
  `rank_linearControllabilityMatrix_const_eq_iff_isControllable`.
- **First-integral obstruction, Section III counterexamples, and driver nodes**:
  `rank_lt_of_vecMul_eq_zero`, `eq_of_hasDerivAt_zero_off_finset`,
  `conserved_of_isControlTrajectoryOn`,
  `not_isLocallyWeaklyControllableAt_of_conserved_invariant`, `errataThreeA`, `errataThreeB`,
  `errataThree_quadratic_invariant_conserved`, `not_isLocallyWeaklyControllableAt_errataThree`,
  `rank_lieControllabilityMatrix_errataThree_le_two`,
  `rank_paperControllabilityMatrix_errataThree_eq_three`, `errataLinearA`, `errataLinearB`,
  `rank_paperControllabilityMatrix_errataLinear_at_one`, `isWeaklyControllable_errataLinear`,
  `driverFullMatrix`, `driverBasisMatrix`, `driverControllabilityRank`, `driverDeltaRank`,
  `IsFullRankDriverSet`, `isFullRankDriverSet_univ`, `minDriverNodeCount`,
  `rank_lieControllabilityMatrix_eq_of_const_col_set`,
  `driverControllabilityRank_image_eq_rank_driverBasisMatrix`,
  `isFullRankDriverSet_image_iff_rank_driverBasisMatrix`, `minDriverNodeCount_pos`,
  `greedyDriverNextNode`, `greedyDriverSelection`.

## Source correspondence

- **Section III, Def. 5 (`manuscript.tex:183-189`), Prop. 1
  (`manuscript.tex:202-215`), Cor. 2
  (`manuscript.tex:260-267`), Cor. 3 (`manuscript.tex:274-281`), and Alg. 1
  (`manuscript.tex:324-344`)**:
  `vecLieBracket`, `timeLieBracket`, `paperControllabilityMatrix`, `lieControllabilityMatrix`,
  `homoPaperControllabilityMatrix`, `homoLieControllabilityMatrix`, `linearControllabilityMatrix`,
  `driverControllabilityRank`, `driverDeltaRank`, `minDriverNodeCount`, `greedyDriverSelection`.

## Formalization notes

1. **Proposition 1 (`\label{prop:ctrb}`, `manuscript.tex:202-215`) and Corollary 2
   (`\label{coro:homo}`, `manuscript.tex:260-267`) — omitted directional derivative
   `- (∂m_{i-1}^{(p)}/∂x) f(x, t)` in the drift bracket**: For `i ≥ 2` and `k ≥ 3`,
   lines 211–213 and 233 omit `- (∂m_{i-1}^{(p)}/∂x) f(x, t)`. On `(errataThreeA, errataThreeB)`,
   `paperControllabilityMatrix` has rank `3` at `![1, 1, 2]`
   (`rank_paperControllabilityMatrix_errataThree_eq_three`) while `(x_1)^2 - (x_2)^2` is conserved
   (`errataThree_quadratic_invariant_conserved`), `lieControllabilityMatrix` has rank `≤ 2`
   (`rank_lieControllabilityMatrix_errataThree_le_two`), and local weak controllability fails
   (`not_isLocallyWeaklyControllableAt_errataThree`).
2. **Proposition 1 and Corollary 3 (`manuscript.tex:274-281`) — isolated rank drop vs. weak
   controllability**: On `(errataLinearA, errataLinearB)`, the controllability matrix has rank `0`
   at `t₀ = 1` (`rank_paperControllabilityMatrix_errataLinear_at_one`) while the system is weakly
   controllable (`isWeaklyControllable_errataLinear`).
-/

@[expose] public section

open scoped Finset Matrix Topology

namespace Papers.arxiv_2408_12085
/-! ### Section 1: Lie Brackets and Time-Varying Drift Brackets -/
/-- State-space Jacobian matrix `∇f(x)` with `(i, j)`-entry `fderiv ℝ f x (Pi.single j 1) i`. -/
noncomputable def vecFieldJacobian {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Matrix
    (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i
lemma vecFieldJacobian_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecFieldJacobian f x = Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i := rfl
@[simp, grind =] theorem vecFieldJacobian_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n →
    ℝ) (i j : Fin n) : vecFieldJacobian f x i j = fderiv ℝ f x (Pi.single j 1) i := rfl
/-- Matrix-vector multiplication by `vecFieldJacobian f x` evaluates `fderiv ℝ f x` on `v`. -/
theorem vecFieldJacobian_mulVec {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ) :
    (vecFieldJacobian f x) *ᵥ v = fderiv ℝ f x v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, smul_eq_mul, mul_comm]
/-- The Jacobian matrix of a constant vector field vanishes identically. -/
@[simp] theorem vecFieldJacobian_const {n : ℕ} (b x : Fin n → ℝ) : vecFieldJacobian (fun _ ↦ b) x =
    0 := by ext i j; simp [vecFieldJacobian]
/-- For symmetric `A`, `vecFieldJacobian` of the drift equals `temporalDriftJacobian`. -/
theorem IsSymmetricTemporalFamily.vecFieldJacobian_temporalHypergraphDrift {n : ℕ} {A : (j : ℕ) → ℝ
    → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k) (x : Fin n → ℝ) (t : ℝ) :
    vecFieldJacobian (fun y ↦ temporalHypergraphDrift A k y t) x = temporalDriftJacobian A k x t :=
    by
  ext i j; rw [vecFieldJacobian_apply, hA.fderiv_temporalHypergraphDrift_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
/-- The Lie bracket `[f, g]_x = ∇g(x) f(x) - ∇f(x) g(x)` of two vector fields on `ℝ^n`, using
Mathlib's canonical `VectorField.lieBracket`. -/
noncomputable def vecLieBracket {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n →
    ℝ := VectorField.lieBracket ℝ f g x
lemma vecLieBracket_def {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : vecLieBracket f
    g x = VectorField.lieBracket ℝ f g x := rfl
/-- Fréchet-derivative characterization `[f, g]_x = Dg(x)[f(x)] - Df(x)[g(x)]`. -/
theorem vecLieBracket_eq_fderiv {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecLieBracket f g x = fderiv ℝ g x (f x) - fderiv ℝ f x (g x) := by
  rw [vecLieBracket_def, VectorField.lieBracket_eq]
/-- Jacobian-matrix characterization `[f, g]_x = ∇g(x) *ᵥ f(x) - ∇f(x) *ᵥ g(x)`. -/
theorem vecLieBracket_eq_jacobian_sub {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecLieBracket f g x = vecFieldJacobian g x *ᵥ f x - vecFieldJacobian f x *ᵥ g x := by
  rw [vecLieBracket_eq_fderiv, vecFieldJacobian_mulVec, vecFieldJacobian_mulVec]
/-- The Lie bracket of any vector field with itself vanishes: `[f, f]_x = 0`. -/
@[simp, grind =] theorem vecLieBracket_self {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    : vecLieBracket f f x = 0 := by
  rw [vecLieBracket_def, VectorField.lieBracket_self]; rfl
/-- Skew-symmetry of `vecLieBracket`: `[f, g]_x = - [g, f]_x`. -/
theorem vecLieBracket_skew {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : vecLieBracket
    f g x = - vecLieBracket g f x := VectorField.lieBracket_swap
/-- Lie bracket of `f` with a constant vector field `fun _ ↦ b`: `[f, b]_x = - (∇f(x) *ᵥ b)`. -/
theorem vecLieBracket_const_right {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (b x : Fin n → ℝ) :
    vecLieBracket f (fun _ ↦ b) x = - (vecFieldJacobian f x *ᵥ b) := by
  rw [vecLieBracket_eq_jacobian_sub, vecFieldJacobian_const, Matrix.zero_mulVec, zero_sub]
/-- Fréchet-derivative form `[f, b]_x = - Df(x)[b]` for constant right vector field `b`. -/
theorem vecLieBracket_const_right_eq_neg_fderiv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (b x : Fin n
    → ℝ) : vecLieBracket f (fun _ ↦ b) x = - fderiv ℝ f x b := by
  rw [vecLieBracket_const_right, vecFieldJacobian_mulVec]
/-- Time-varying drift bracket `⟨f, g⟩_x = [f, g]_x - ∂f/∂t` of time-dependent vector fields. -/
noncomputable def timeLieBracket {n : ℕ} (f g : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t :
    ℝ) : Fin n → ℝ := vecLieBracket (fun y ↦ f y t) (fun y ↦ g y t) x - deriv (fun s ↦ f x s) t
lemma timeLieBracket_def {n : ℕ} (f g : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) :
    timeLieBracket f g x t = vecLieBracket (fun y ↦ f y t) (fun y ↦ g y t) x - deriv (fun s ↦ f x s)
    t := rfl
/-- Exact expansion of `⟨m, temporalHypergraphDrift A k⟩_x` for a symmetric family `A`. -/
theorem IsSymmetricTemporalFamily.timeLieBracket_temporalHypergraphDrift {n : ℕ} {A : (j : ℕ) → ℝ →
    CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k) (m : (Fin n → ℝ) → ℝ → (Fin n →
    ℝ)) (x : Fin n → ℝ) (t : ℝ) : timeLieBracket m (temporalHypergraphDrift A k) x t =
    (temporalDriftJacobian A k x t) *ᵥ m x t - fderiv ℝ (fun y ↦ m y t) x (temporalHypergraphDrift A
    k x t) - deriv (fun s ↦ m x s) t := by
  rw [timeLieBracket_def, vecLieBracket_eq_fderiv, hA.fderiv_temporalHypergraphDrift_apply]
/-- When `m` is independent of `x`, `⟨m, temporalHypergraphDrift A k⟩_x` omits the `fderiv` term. -/
theorem IsSymmetricTemporalFamily.timeLieBracket_const_state {n : ℕ} {A : (j : ℕ) → ℝ → CubicTensor
    j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k) (m₀ : ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t :
    ℝ) : timeLieBracket (fun _ s ↦ m₀ s) (temporalHypergraphDrift A k) x t = (temporalDriftJacobian
    A k x t) *ᵥ m₀ t - deriv m₀ t := by rw [hA.timeLieBracket_temporalHypergraphDrift]; simp
/-! ### Section 2: Controllability Matrix Recursion, Homogeneous Case, and Linear Case -/
/-- Index type for the `m * (1 + m) ^ i` columns of the `i`-th controllability block `M_i`. -/
abbrev CtrlColIdx (m : ℕ) : ℕ → Type
  | 0 => Fin m
  | i + 1 => CtrlColIdx m i ⊕ (CtrlColIdx m i × Fin m)
/-- Recursive `DecidableEq` instance on `CtrlColIdx m i`. -/
instance instDecidableEqCtrlColIdx (m : ℕ) : (i : ℕ) → DecidableEq (CtrlColIdx m i)
  | 0 => inferInstanceAs (DecidableEq (Fin m))
  | i + 1 =>
    let _ : DecidableEq (CtrlColIdx m i) := instDecidableEqCtrlColIdx m i
    inferInstanceAs (DecidableEq (CtrlColIdx m i ⊕ (CtrlColIdx m i × Fin m)))
/-- Recursive `Fintype` instance on `CtrlColIdx m i`. -/
instance instFintypeCtrlColIdx (m : ℕ) : (i : ℕ) → Fintype (CtrlColIdx m i)
  | 0 => inferInstanceAs (Fintype (Fin m))
  | i + 1 =>
    let _ : Fintype (CtrlColIdx m i) := instFintypeCtrlColIdx m i
    inferInstanceAs (Fintype (CtrlColIdx m i ⊕ (CtrlColIdx m i × Fin m)))
/-- `CtrlColIdx m i` has cardinality `m * (1 + m) ^ i`. -/
theorem card_ctrlColIdx (m i : ℕ) : Fintype.card (CtrlColIdx m i) = m * (1 + m) ^ i := by
  induction i with
  | zero => change Fintype.card (Fin m) = m * (1 + m) ^ 0; simp
  | succ i ih =>
    change Fintype.card (CtrlColIdx m i ⊕ (CtrlColIdx m i × Fin m)) = m * (1 + m) ^ (i + 1)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ih, pow_succ]; ring
/-- The paper's stated drift-step operator `(∑_{j=2}^k (j - 1) 𝒜_j(t) x^{j-2}) m - ∂m/∂t`. -/
noncomputable def paperDriftStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (m : (Fin n →
    ℝ) → ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := (temporalDriftJacobian A k x t) *ᵥ
    m x t - deriv (fun s ↦ m x s) t
lemma paperDriftStep_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (m : (Fin n → ℝ) → ℝ
    → (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : paperDriftStep A k m x t = (temporalDriftJacobian A k x
    t) *ᵥ m x t - deriv (fun s ↦ m x s) t := rfl
/-- The full Lie-bracket drift-step operator `⟨m, f⟩_x` including `- (∂m/∂x) f(x, t)`. -/
noncomputable def lieDriftStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (m : (Fin n →
    ℝ) → ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := (temporalDriftJacobian A k x t) *ᵥ
    m x t - fderiv ℝ (fun y ↦ m y t) x (temporalHypergraphDrift A k x t) - deriv (fun s ↦ m x s) t
lemma lieDriftStep_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (m : (Fin n → ℝ) → ℝ →
    (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : lieDriftStep A k m x t = (temporalDriftJacobian A k x t)
    *ᵥ m x t - fderiv ℝ (fun y ↦ m y t) x (temporalHypergraphDrift A k x t) - deriv (fun s ↦ m x s)
    t := rfl
/-- The control-input Lie-bracket step `[m, b(t)]_x = - (∂m/∂x)(x, t) b(t)`. -/
noncomputable def inputBracketStep {n : ℕ} (b : ℝ → (Fin n → ℝ)) (m : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := - fderiv ℝ (fun y ↦ m y t) x (b t)
lemma inputBracketStep_def {n : ℕ} (b : ℝ → (Fin n → ℝ)) (m : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x :
    Fin n → ℝ) (t : ℝ) : inputBracketStep b m x t = - fderiv ℝ (fun y ↦ m y t) x (b t) := rfl
/-- For symmetric `A`, `lieDriftStep A k m x t` coincides with `timeLieBracket`. -/
theorem IsSymmetricTemporalFamily.lieDriftStep_eq_timeLieBracket {n : ℕ} {A : (j : ℕ) → ℝ →
    CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k) (m : (Fin n → ℝ) → ℝ → (Fin n →
    ℝ)) (x : Fin n → ℝ) (t : ℝ) : lieDriftStep A k m x t = timeLieBracket m (temporalHypergraphDrift
    A k) x t := (hA.timeLieBracket_temporalHypergraphDrift m x t).symm
/-- `inputBracketStep b m x t` coincides with `vecLieBracket (fun y ↦ m y t) (fun _ ↦ b t) x`. -/
theorem inputBracketStep_eq_vecLieBracket {n : ℕ} (b : ℝ → (Fin n → ℝ)) (m : (Fin n → ℝ) → ℝ →
    (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : inputBracketStep b m x t = vecLieBracket (fun y ↦ m y t)
    (fun _ ↦ b t) x := (vecLieBracket_const_right_eq_neg_fderiv (fun y ↦ m y t) (b t) x).symm
/-- When `m` is independent of `x`, `lieDriftStep` and `paperDriftStep` agree identically. -/
theorem lieDriftStep_const_state_eq_paperDriftStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (m₀ : ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : lieDriftStep A k (fun _ s ↦ m₀ s) x t =
    paperDriftStep A k (fun _ s ↦ m₀ s) x t := by simp [lieDriftStep, paperDriftStep]
/-- At `x = 0`, `lieDriftStep` and `paperDriftStep` agree for every column vector field `m`. -/
theorem lieDriftStep_at_zero_eq_paperDriftStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (m : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (t : ℝ) : lieDriftStep A k m 0 t = paperDriftStep A k m 0 t
    := by simp [lieDriftStep, paperDriftStep]
/-- On a state-independent column vector field `fun _ s ↦ m₀ s`, `inputBracketStep` vanishes. -/
@[simp] theorem inputBracketStep_const_state {n : ℕ} (b : ℝ → (Fin n → ℝ)) (m₀ : ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) (t : ℝ) : inputBracketStep b (fun _ s ↦ m₀ s) x t = 0 := by simp
    [inputBracketStep]
@[simp, grind =] theorem paperDriftStep_zero {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : paperDriftStep A k 0 x t = 0 := by simp [paperDriftStep]
@[simp, grind =] theorem lieDriftStep_zero {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : lieDriftStep A k 0 x t = 0 := by simp [lieDriftStep]
@[simp, grind =] theorem inputBracketStep_zero {n : ℕ} (b : ℝ → (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ)
    : inputBracketStep b 0 x t = 0 := by simp [inputBracketStep]
/-- Column vector fields of `M_i(x, t)` following the paper's stated recursion. -/
noncomputable def paperCtrlCol {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (k : ℕ) : (i : ℕ) → CtrlColIdx m i → (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  | 0, q => fun _ t r ↦ B t r q
  | i + 1, Sum.inl p => paperDriftStep A k (paperCtrlCol A B k i p)
  | i + 1, Sum.inr (p, q) => inputBracketStep (fun t r ↦ B t r q) (paperCtrlCol A B k i p)
/-- Column vector fields of `M_i(x, t)` following the full Lie-bracket recursion. -/
noncomputable def lieCtrlCol {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (k : ℕ) : (i : ℕ) → CtrlColIdx m i → (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  | 0, q => fun _ t r ↦ B t r q
  | i + 1, Sum.inl p => lieDriftStep A k (lieCtrlCol A B k i p)
  | i + 1, Sum.inr (p, q) => inputBracketStep (fun t r ↦ B t r q) (lieCtrlCol A B k i p)
@[simp, grind =] theorem paperCtrlCol_zero {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (q : CtrlColIdx m 0) (x : Fin n → ℝ) (t : ℝ) : paperCtrlCol A
    B k 0 q x t = fun r ↦ B t r q := rfl
@[simp, grind =] theorem lieCtrlCol_zero {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (q : CtrlColIdx m 0) (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol A B
    k 0 q x t = fun r ↦ B t r q := rfl
@[simp, grind =] theorem paperCtrlCol_succ_inl {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B :
    ℝ → Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) (p : CtrlColIdx m i) : paperCtrlCol A B k (i + 1)
    (Sum.inl p) = paperDriftStep A k (paperCtrlCol A B k i p) := rfl
@[simp, grind =] theorem paperCtrlCol_succ_inr {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B :
    ℝ → Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) (p : CtrlColIdx m i) (q : Fin m) : paperCtrlCol A B k (i
    + 1) (Sum.inr (p, q)) = inputBracketStep (fun t r ↦ B t r q) (paperCtrlCol A B k i p) := rfl
@[simp, grind =] theorem lieCtrlCol_succ_inl {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ
    → Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) (p : CtrlColIdx m i) : lieCtrlCol A B k (i + 1) (Sum.inl
    p) = lieDriftStep A k (lieCtrlCol A B k i p) := rfl
@[simp, grind =] theorem lieCtrlCol_succ_inr {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ
    → Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) (p : CtrlColIdx m i) (q : Fin m) : lieCtrlCol A B k (i +
    1) (Sum.inr (p, q)) = inputBracketStep (fun t r ↦ B t r q) (lieCtrlCol A B k i p) := rfl
/-- The `i`-th controllability block matrix `M_i(x, t)` under the paper's stated recursion. -/
noncomputable def paperCtrlBlock {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (k i : ℕ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (CtrlColIdx m i) ℝ :=
    Matrix.of fun r p ↦ paperCtrlCol A B k i p x t r
lemma paperCtrlBlock_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (k i : ℕ) (x : Fin n → ℝ) (t : ℝ) : paperCtrlBlock A B k i x t = Matrix.of fun r p ↦
    paperCtrlCol A B k i p x t r := rfl
@[simp, grind =] theorem paperCtrlBlock_apply {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ
    → Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) (x : Fin n → ℝ) (t : ℝ) (r : Fin n) (p : CtrlColIdx m i) :
    paperCtrlBlock A B k i x t r p = paperCtrlCol A B k i p x t r := rfl
/-- The `i`-th controllability block matrix `M_i(x, t)` under the full Lie-bracket recursion. -/
noncomputable def lieCtrlBlock {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (k i : ℕ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (CtrlColIdx m i) ℝ :=
    Matrix.of fun r p ↦ lieCtrlCol A B k i p x t r
lemma lieCtrlBlock_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (k i : ℕ) (x : Fin n → ℝ) (t : ℝ) : lieCtrlBlock A B k i x t = Matrix.of fun r p ↦
    lieCtrlCol A B k i p x t r := rfl
@[simp, grind =] theorem lieCtrlBlock_apply {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) (x : Fin n → ℝ) (t : ℝ) (r : Fin n) (p : CtrlColIdx m i) :
    lieCtrlBlock A B k i x t r p = lieCtrlCol A B k i p x t r := rfl
/-- The `n`-step controllability matrix `C(x, t)` under the paper's stated recursion. -/
noncomputable def paperControllabilityMatrix {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ
    → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Σ i : Fin n,
    CtrlColIdx m i.val) ℝ := Matrix.of fun r ⟨i, p⟩ ↦ paperCtrlCol A B k i.val p x t r
lemma paperControllabilityMatrix_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : paperControllabilityMatrix A B k x t =
    Matrix.of fun r ⟨i, p⟩ ↦ paperCtrlCol A B k i.val p x t r := rfl
@[simp, grind =] theorem paperControllabilityMatrix_apply {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j
    n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) (r : Fin n) (idx : Σ i :
    Fin n, CtrlColIdx m i.val) : paperControllabilityMatrix A B k x t r idx = paperCtrlCol A B k
    idx.1.val idx.2 x t r := rfl
/-- The `n`-step controllability matrix `C(x, t)` under the full Lie-bracket recursion. -/
noncomputable def lieControllabilityMatrix {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Σ i : Fin n,
    CtrlColIdx m i.val) ℝ := Matrix.of fun r ⟨i, p⟩ ↦ lieCtrlCol A B k i.val p x t r
lemma lieControllabilityMatrix_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : lieControllabilityMatrix A B k x t =
    Matrix.of fun r ⟨i, p⟩ ↦ lieCtrlCol A B k i.val p x t r := rfl
@[simp, grind =] theorem lieControllabilityMatrix_apply {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n
    ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) (r : Fin n) (idx : Σ i :
    Fin n, CtrlColIdx m i.val) : lieControllabilityMatrix A B k x t r idx = lieCtrlCol A B k
    idx.1.val idx.2 x t r := rfl
/-- At block `i = 0`, `paperCtrlBlock A B k 0 x t` is `B t`. -/
theorem paperCtrlBlock_zero {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : paperCtrlBlock A B k 0 x t = B t := rfl
/-- At block `i = 0`, `lieCtrlBlock A B k 0 x t` is `B t`. -/
theorem lieCtrlBlock_zero {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : lieCtrlBlock A B k 0 x t = B t := rfl
/-- At block `i = 0`, `lieCtrlBlock` and `paperCtrlBlock` coincide. -/
theorem lieCtrlBlock_zero_eq_paperCtrlBlock_zero {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B
    : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : lieCtrlBlock A B k 0 x t =
    paperCtrlBlock A B k 0 x t := rfl
/-- Since `M_0(x, t) = B(t)` is state-independent, `lieCtrlCol` and `paperCtrlCol` agree at `1`. -/
theorem lieCtrlCol_one_eq_paperCtrlCol_one {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (p : CtrlColIdx m 1) : lieCtrlCol A B k 1 p = paperCtrlCol A B
    k 1 p := by
  rcases p with q | ⟨q, q'⟩
  · funext x t; exact lieDriftStep_const_state_eq_paperDriftStep A k (fun s r ↦ B s r q) x t
  · rfl
/-- At block `i = 1`, `lieCtrlBlock` and `paperCtrlBlock` coincide for all `x` and `t`. -/
theorem lieCtrlBlock_one_eq_paperCtrlBlock_one {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B :
    ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : lieCtrlBlock A B k 1 x t =
    paperCtrlBlock A B k 1 x t := by
  ext r p
  simpa using congrFun (congrFun (congrFun (lieCtrlCol_one_eq_paperCtrlCol_one A B k p) x) t) r
/-- When `n ≤ 2`, `lieControllabilityMatrix` and `paperControllabilityMatrix` coincide. -/
theorem lieControllabilityMatrix_eq_paperControllabilityMatrix_of_le_two {n m : ℕ} (hn : n ≤ 2) (A :
    (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (t :
    ℝ) : lieControllabilityMatrix A B k x t = paperControllabilityMatrix A B k x t := by
  ext r ⟨⟨i, hi⟩, p⟩; have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · rfl
  · simpa using congrFun (congrFun (congrFun (lieCtrlCol_one_eq_paperCtrlCol_one A B k p) x) t) r
/-! #### Homogeneous case (`k`-uniform temporal hypergraphs) -/
/-- Homogeneous order-`k` drift-step operator under the paper's stated recursion. -/
noncomputable def homoPaperDriftStep {n k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (m : (Fin n → ℝ) → ℝ →
    (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := (((k : ℝ) - 1) • (A_k t).matContract x) *ᵥ m
    x t - deriv (fun s ↦ m x s) t
/-- Homogeneous order-`k` drift-step operator under the full Lie-bracket recursion. -/
noncomputable def homoLieDriftStep {n k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (m : (Fin n → ℝ) → ℝ →
    (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := (((k : ℝ) - 1) • (A_k t).matContract x) *ᵥ m
    x t - fderiv ℝ (fun y ↦ m y t) x ((A_k t).vecContract x) - deriv (fun s ↦ m x s) t
/-- Homogeneous column recursion under the paper's stated formula for a single order-`k` tensor. -/
noncomputable def homoPaperCtrlCol {n m k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) : (i : ℕ) → CtrlColIdx m i → (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  | 0, q => fun _ t r ↦ B t r q
  | i + 1, Sum.inl p => homoPaperDriftStep A_k (homoPaperCtrlCol A_k B i p)
  | i + 1, Sum.inr (p, q) => inputBracketStep (fun t r ↦ B t r q) (homoPaperCtrlCol A_k B i p)
/-- Homogeneous column recursion under the full Lie-bracket formula for an order-`k` tensor. -/
noncomputable def homoLieCtrlCol {n m k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) : (i : ℕ) → CtrlColIdx m i → (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  | 0, q => fun _ t r ↦ B t r q
  | i + 1, Sum.inl p => homoLieDriftStep A_k (homoLieCtrlCol A_k B i p)
  | i + 1, Sum.inr (p, q) => inputBracketStep (fun t r ↦ B t r q) (homoLieCtrlCol A_k B i p)
/-- Homogeneous `i`-th controllability block under the paper's stated recursion. -/
noncomputable def homoPaperCtrlBlock {n m k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (CtrlColIdx m i) ℝ :=
    Matrix.of fun r p ↦ homoPaperCtrlCol A_k B i p x t r
/-- Homogeneous `i`-th controllability block under the full Lie-bracket recursion. -/
noncomputable def homoLieCtrlBlock {n m k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (CtrlColIdx m i) ℝ := Matrix.of fun
    r p ↦ homoLieCtrlCol A_k B i p x t r
/-- Homogeneous `n`-step controllability matrix under the paper's stated recursion. -/
noncomputable def homoPaperControllabilityMatrix {n m k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Σ i : Fin n, CtrlColIdx m
    i.val) ℝ := Matrix.of fun r ⟨i, p⟩ ↦ homoPaperCtrlCol A_k B i.val p x t r
/-- Homogeneous `n`-step controllability matrix under the full Lie-bracket recursion. -/
noncomputable def homoLieControllabilityMatrix {n m k : ℕ} (A_k : ℝ → CubicTensor k n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Σ i : Fin n, CtrlColIdx m
    i.val) ℝ := Matrix.of fun r ⟨i, p⟩ ↦ homoLieCtrlCol A_k B i.val p x t r
/-- When `A j t = 0` for all `j ≠ k` (`2 ≤ k`), `paperCtrlCol` reduces to `homoPaperCtrlCol`. -/
theorem paperCtrlCol_eq_homoPaperCtrlCol {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t =
    0) : ∀ (i : ℕ) (p : CtrlColIdx m i), paperCtrlCol A B k i p = homoPaperCtrlCol (A k) B i p
  | 0, _ => rfl
  | i + 1, Sum.inl p => by
    funext x t
    rw [paperCtrlCol_succ_inl, homoPaperCtrlCol, paperCtrlCol_eq_homoPaperCtrlCol A B hk hA i p,
      paperDriftStep_def, homoPaperDriftStep,
      temporalDriftJacobian_eq_single_of_homogeneous A hk t (fun j hj hne ↦ hA j hj hne t)]
  | i + 1, Sum.inr (p, q) => by
    rw [paperCtrlCol_succ_inr, homoPaperCtrlCol, paperCtrlCol_eq_homoPaperCtrlCol A B hk hA i p]
/-- When `A j t = 0` for all `j ≠ k` (`2 ≤ k`), `lieCtrlCol` reduces to `homoLieCtrlCol`. -/
theorem lieCtrlCol_eq_homoLieCtrlCol {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0) : ∀
    (i : ℕ) (p : CtrlColIdx m i), lieCtrlCol A B k i p = homoLieCtrlCol (A k) B i p
  | 0, _ => rfl
  | i + 1, Sum.inl p => by
    funext x t
    rw [lieCtrlCol_succ_inl, homoLieCtrlCol, lieCtrlCol_eq_homoLieCtrlCol A B hk hA i p,
      lieDriftStep_def, homoLieDriftStep,
      temporalDriftJacobian_eq_single_of_homogeneous A hk t (fun j hj hne ↦ hA j hj hne t),
      temporalHypergraphDrift_eq_single_of_homogeneous A hk t (fun j hj hne ↦ hA j hj hne t)]
  | i + 1, Sum.inr (p, q) => by
    rw [lieCtrlCol_succ_inr, homoLieCtrlCol, lieCtrlCol_eq_homoLieCtrlCol A B hk hA i p]
/-- Homogeneous controllability matrix reduction under the paper's stated recursion. -/
theorem paperControllabilityMatrix_eq_homoPaperControllabilityMatrix {n m : ℕ} (A : (j : ℕ) → ℝ →
    CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈
    Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0) (x : Fin n → ℝ) (t : ℝ) : paperControllabilityMatrix A B
    k x t = homoPaperControllabilityMatrix (A k) B x t := by
  ext r ⟨i, p⟩
  simpa [paperControllabilityMatrix, homoPaperControllabilityMatrix] using
    congrFun (congrFun (congrFun (paperCtrlCol_eq_homoPaperCtrlCol A B hk hA i.val p) x) t) r
/-- Homogeneous controllability matrix reduction under the full Lie-bracket recursion. -/
theorem lieControllabilityMatrix_eq_homoLieControllabilityMatrix {n m : ℕ} (A : (j : ℕ) → ℝ →
    CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈
    Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0) (x : Fin n → ℝ) (t : ℝ) : lieControllabilityMatrix A B k
    x t = homoLieControllabilityMatrix (A k) B x t := by
  ext r ⟨i, p⟩
  simpa [lieControllabilityMatrix, homoLieControllabilityMatrix] using
    congrFun (congrFun (congrFun (lieCtrlCol_eq_homoLieCtrlCol A B hk hA i.val p) x) t) r
/-! #### Linear case (`k = 2`) and Kalman controllability bridge -/
/-- Linear controllability block recursion `M_{i+1}(t) = A_2(t) M_i(t) - dM_i/dt(t)`. -/
noncomputable def linearCtrlBlock {n m : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) : ℕ → ℝ → Matrix (Fin n) (Fin m) ℝ
  | 0, t => B t
  | i + 1, t =>
    (A₂ t).toMatrix * linearCtrlBlock A₂ B i t -
      Matrix.of fun r q ↦ deriv (fun s r' ↦ linearCtrlBlock A₂ B i s r' q) t r
@[simp, grind =] theorem linearCtrlBlock_zero {n m : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (t : ℝ) : linearCtrlBlock A₂ B 0 t = B t := rfl
@[simp, grind =] theorem linearCtrlBlock_succ {n m : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (i : ℕ) (t : ℝ) : linearCtrlBlock A₂ B (i + 1) t = (A₂ t).toMatrix *
    linearCtrlBlock A₂ B i t - Matrix.of fun r q ↦ deriv (fun s r' ↦ linearCtrlBlock A₂ B i s r' q)
    t r := rfl
/-- The `n`-step linear time-varying controllability matrix `[M_0(t), …, M_{n-1}(t)]`. -/
noncomputable def linearControllabilityMatrix {n m : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ) (B : ℝ → Matrix
    (Fin n) (Fin m) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n × Fin m) ℝ := Matrix.of fun r p ↦
    linearCtrlBlock A₂ B p.1.val t r p.2
lemma linearControllabilityMatrix_def {n m : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ) (B : ℝ → Matrix (Fin n)
    (Fin m) ℝ) (t : ℝ) : linearControllabilityMatrix A₂ B t = Matrix.of fun r p ↦ linearCtrlBlock A₂
    B p.1.val t r p.2 := rfl
@[simp, grind =] theorem linearControllabilityMatrix_apply {n m : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ) (B
    : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (r : Fin n) (p : Fin n × Fin m) :
    linearControllabilityMatrix A₂ B t r p = linearCtrlBlock A₂ B p.1.val t r p.2 := rfl
/-- Embedding of `Fin m` into `CtrlColIdx m i` taking the pure-drift (`Sum.inl`) branch. -/
def pureDriftIdx (m : ℕ) : (i : ℕ) → Fin m → CtrlColIdx m i
  | 0, q => q
  | i + 1, q => Sum.inl (pureDriftIdx m i q)
/-- Predicate identifying whether an index in `CtrlColIdx m i` lies in the pure-drift branch. -/
def IsPureDriftIdx {m : ℕ} : {i : ℕ} → CtrlColIdx m i → Prop
  | 0, _ => True
  | _ + 1, Sum.inl p => IsPureDriftIdx p
  | _ + 1, Sum.inr _ => False
/-- Every index in `CtrlColIdx m i` equals `pureDriftIdx m i q` or fails `IsPureDriftIdx`. -/
theorem eq_pureDriftIdx_or_not_isPureDriftIdx {m : ℕ} : ∀ {i : ℕ} (p : CtrlColIdx m i), (∃ q :
    Fin m, p = pureDriftIdx m i q) ∨ ¬ IsPureDriftIdx p
  | 0, q => Or.inl ⟨q, rfl⟩
  | _ + 1, Sum.inl p => by
    rcases eq_pureDriftIdx_or_not_isPureDriftIdx p with ⟨q, rfl⟩ | hnot
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr hnot
  | _ + 1, Sum.inr _ => Or.inr not_false
/-- For `k = 2`, the pure-drift columns of `paperCtrlCol A B 2 i` match `linearCtrlBlock`. -/
theorem paperCtrlCol_two_pureDriftIdx {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) : ∀ (i : ℕ) (q : Fin m), paperCtrlCol A B 2 i (pureDriftIdx m i q) =
    fun _ t r ↦ linearCtrlBlock (A 2) B i t r q
  | 0, _ => rfl
  | i + 1, q => by
    funext x t r
    rw [pureDriftIdx, paperCtrlCol_succ_inl, paperCtrlCol_two_pureDriftIdx A B i q,
      paperDriftStep_def, temporalDriftJacobian_two]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- For `k = 2`, every column of `paperCtrlCol A B 2 i` outside the pure-drift branch vanishes. -/
theorem paperCtrlCol_two_of_not_isPureDriftIdx {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B :
    ℝ → Matrix (Fin n) (Fin m) ℝ) : ∀ {i : ℕ} (p : CtrlColIdx m i), ¬ IsPureDriftIdx p →
    paperCtrlCol A B 2 i p = 0
  | 0, _, hnot => absurd trivial hnot
  | _ + 1, Sum.inl p, hnot => by
    rw [paperCtrlCol_succ_inl, paperCtrlCol_two_of_not_isPureDriftIdx A B p hnot]
    funext x t; exact paperDriftStep_zero A 2 x t
  | _ + 1, Sum.inr (p, _), _ => by
    rw [paperCtrlCol_succ_inr]
    rcases eq_pureDriftIdx_or_not_isPureDriftIdx p with ⟨q₀, rfl⟩ | hnot
    · rw [paperCtrlCol_two_pureDriftIdx]; funext x t; exact inputBracketStep_const_state _ _ x t
    · rw [paperCtrlCol_two_of_not_isPureDriftIdx A B p hnot]
      funext x t; exact inputBracketStep_zero _ x t
/-- For `k = 2`, `lieCtrlCol` and `paperCtrlCol` agree for all blocks `i` and column indices `p`. -/
theorem lieCtrlCol_two_eq_paperCtrlCol_two {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) : ∀ (i : ℕ) (p : CtrlColIdx m i), lieCtrlCol A B 2 i p = paperCtrlCol
    A B 2 i p
  | 0, _ => rfl
  | i + 1, Sum.inl p => by
    rw [lieCtrlCol_succ_inl, paperCtrlCol_succ_inl, lieCtrlCol_two_eq_paperCtrlCol_two A B i p]
    rcases eq_pureDriftIdx_or_not_isPureDriftIdx p with ⟨q, rfl⟩ | hnot
    · rw [paperCtrlCol_two_pureDriftIdx]
      funext x t; exact lieDriftStep_const_state_eq_paperDriftStep A 2 _ x t
    · rw [paperCtrlCol_two_of_not_isPureDriftIdx A B p hnot]
      funext x t; rw [lieDriftStep_zero, paperDriftStep_zero]
  | i + 1, Sum.inr (p, q) => by
    rw [lieCtrlCol_succ_inr, paperCtrlCol_succ_inr, lieCtrlCol_two_eq_paperCtrlCol_two A B i p]
/-- For `k = 2`, `lieControllabilityMatrix` and `paperControllabilityMatrix` coincide. -/
theorem lieControllabilityMatrix_two_eq_paperControllabilityMatrix_two {n m : ℕ} (A : (j : ℕ) → ℝ →
    CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    lieControllabilityMatrix A B 2 x t = paperControllabilityMatrix A B 2 x t := by
  ext r ⟨i, p⟩
  simpa using congrFun (congrFun (congrFun (lieCtrlCol_two_eq_paperCtrlCol_two A B i.val p) x) t) r
/-- For `k = 2`, `paperControllabilityMatrix` and `linearControllabilityMatrix` have equal range. -/
theorem range_paperControllabilityMatrix_two {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ
    → Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (t : ℝ) : LinearMap.range
    (paperControllabilityMatrix A B 2 x t).mulVecLin = LinearMap.range (linearControllabilityMatrix
    (A 2) B t).mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  have h1 : Set.range (paperControllabilityMatrix A B 2 x t)ᵀ ⊆ insert 0 (Set.range
      (linearControllabilityMatrix (A 2) B t)ᵀ) := by
    rintro _ ⟨⟨i, p⟩, rfl⟩
    rcases eq_pureDriftIdx_or_not_isPureDriftIdx p with ⟨q, rfl⟩ | hnot
    · right; refine ⟨(i, q), ?_⟩; ext r
      simpa [Matrix.transpose_apply] using
        (congrFun (congrFun (congrFun (paperCtrlCol_two_pureDriftIdx A B i.val q) x) t) r).symm
    · left; ext r
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (congrFun (paperCtrlCol_two_of_not_isPureDriftIdx A B p hnot) x) t) r
  have h2 : Set.range (linearControllabilityMatrix (A 2) B t)ᵀ ⊆ Set.range
      (paperControllabilityMatrix A B 2 x t)ᵀ := by
    rintro _ ⟨⟨i, q⟩, rfl⟩; refine ⟨⟨i, pureDriftIdx m i.val q⟩, ?_⟩; ext r
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (congrFun (paperCtrlCol_two_pureDriftIdx A B i.val q) x) t) r
  refine le_antisymm ?_ (Submodule.span_mono h2)
  calc Submodule.span ℝ (Set.range (paperControllabilityMatrix A B 2 x t)ᵀ)
      ≤ Submodule.span ℝ (insert 0 (Set.range (linearControllabilityMatrix (A 2) B t)ᵀ)) :=
        Submodule.span_mono h1
    _ = Submodule.span ℝ (Set.range (linearControllabilityMatrix (A 2) B t)ᵀ) :=
        Submodule.span_insert_zero
/-- For `k = 2`, `(paperControllabilityMatrix A B 2 x t).rank` equals the linear matrix rank. -/
theorem rank_paperControllabilityMatrix_two {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (t : ℝ) : (paperControllabilityMatrix A B 2 x t).rank
    = (linearControllabilityMatrix (A 2) B t).rank := by
  rw [Matrix.rank, Matrix.rank, range_paperControllabilityMatrix_two]
/-- For `k = 2`, `(lieControllabilityMatrix A B 2 x t).rank` equals the linear matrix rank. -/
theorem rank_lieControllabilityMatrix_two {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (t : ℝ) : (lieControllabilityMatrix A B 2 x t).rank =
    (linearControllabilityMatrix (A 2) B t).rank := by
  rw [lieControllabilityMatrix_two_eq_paperControllabilityMatrix_two,
    rank_paperControllabilityMatrix_two]
/-- For constant linear data, `linearCtrlBlock` equals `A₂₀.toMatrix ^ i * B₀`. -/
theorem linearCtrlBlock_const {n m : ℕ} (A₂₀ : CubicTensor 2 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (i
    : ℕ) (t : ℝ) : linearCtrlBlock (fun _ ↦ A₂₀) (fun _ ↦ B₀) i t = A₂₀.toMatrix ^ i * B₀ := by
    induction i generalizing t with
  | zero => simp
  | succ i ih =>
    ext r q
    have hconst : (fun s r' ↦ linearCtrlBlock (fun _ ↦ A₂₀) (fun _ ↦ B₀) i s r' q) = fun _ r' ↦
        (A₂₀.toMatrix ^ i * B₀) r' q :=
      by funext s r'; rw [ih s]
    rw [linearCtrlBlock_succ, Matrix.sub_apply, Matrix.of_apply, hconst, deriv_const, Pi.zero_apply,
      sub_zero, ih t, ← Matrix.mul_assoc, ← pow_succ']
/-- For constant linear data, `linearControllabilityMatrix` has rank `controllabilityRank`. -/
theorem rank_linearControllabilityMatrix_const_eq_controllabilityRank {n m : ℕ} (A₂₀ : CubicTensor 2
    n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) : (linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _
    ↦ B₀) t).rank = Matrix.controllabilityRank A₂₀.toMatrix B₀ := by
  let e : Fin n × Fin m ≃ Fin (Fintype.card (Fin n)) × Fin m :=
    Equiv.prodCongr (finCongr (Fintype.card_fin n)).symm (Equiv.refl (Fin m))
  have hsub : linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ B₀) t =
      (Matrix.controllabilityMatrix A₂₀.toMatrix B₀).submatrix id e := by
    ext r ⟨i, q⟩; simp [linearControllabilityMatrix, linearCtrlBlock_const, e]
  have hrng : LinearMap.range (linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ B₀) t).mulVecLin =
      LinearMap.range (Matrix.controllabilityMatrix A₂₀.toMatrix B₀).mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u ∘ e.symm, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u ∘ e, ?_⟩⟩
    · rw [← hu, hsub]; ext r; simp [Matrix.mulVec, dotProduct, ← e.sum_comp]
    · rw [← hu, hsub]; ext r; simp [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  rw [Matrix.controllabilityRank_eq_rank, Matrix.rank, Matrix.rank, hrng]
/-- For constant linear data, `linearControllabilityMatrix` has rank `n` iff `IsControllable`. -/
theorem rank_linearControllabilityMatrix_const_eq_iff_isControllable {n m : ℕ} (A₂₀ : CubicTensor 2
    n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) : (linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _
    ↦ B₀) t).rank = n ↔ Matrix.IsControllable A₂₀.toMatrix B₀ := by
  rw [rank_linearControllabilityMatrix_const_eq_controllabilityRank]
  simpa [Fintype.card_fin] using
    Matrix.controllabilityRank_eq_card_iff_isControllable A₂₀.toMatrix B₀
/-! ### Section 3: First-Integral Obstruction and Section III Counterexamples -/
/-- If a nonzero covector `w : Fin n → ℝ` satisfies `w ᵥ* C = 0`, then `C.rank < n`. -/
theorem rank_lt_of_vecMul_eq_zero {n : ℕ} {ι : Type*} [Fintype ι] (C : Matrix (Fin n) ι ℝ) {w :
    Fin n → ℝ} (hw : w ≠ 0) (hC : w ᵥ* C = 0) : C.rank < n := by
  have hsum := Matrix.rank_add_finrank_ker_vecMulLinear C; rw [Fintype.card_fin] at hsum
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker C.vecMulLinear) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨w, hC⟩, fun h0 ↦ hw (congrArg Subtype.val h0)⟩
  omega
/-- If a nonzero covector `w : Fin n → ℝ` satisfies `w ᵥ* C = 0`, then `C.rank ≤ n - 1`. -/
theorem rank_le_sub_one_of_vecMul_eq_zero {n : ℕ} {ι : Type*} [Fintype ι] (C : Matrix (Fin n) ι ℝ)
    {w : Fin n → ℝ} (hw : w ≠ 0) (hC : w ᵥ* C = 0) : C.rank ≤ n - 1 := by
  have hlt := rank_lt_of_vecMul_eq_zero C hw hC; omega
/-- Zero directional derivative along drift and columns of `B` gives `HasDerivAt (I ∘ x) 0 t`. -/
theorem hasDerivAt_comp_controlRHS_zero {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k : ℕ) {I : (Fin n → ℝ) → ℝ} {x : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m →
    ℝ)} {t : ℝ} (hI : DifferentiableAt ℝ I (x t)) (hx : HasDerivAt x (temporalControlRHS A B k (x t)
    (u t) t) t) (hdrift : fderiv ℝ I (x t) (temporalHypergraphDrift A k (x t) t) = 0) (hctrl : ∀ q :
    Fin m, fderiv ℝ I (x t) (fun r ↦ B t r q) = 0) : HasDerivAt (I ∘ x) 0 t := by
  have hcomp := hI.hasFDerivAt.comp_hasDerivAt t hx
  have hB : B t *ᵥ u t = ∑ q : Fin m, u t q • (fun r ↦ B t r q) := by
    ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]
  have hval : fderiv ℝ I (x t) (temporalControlRHS A B k (x t) (u t) t) = 0 := by
    rw [temporalControlRHS_def, map_add, hdrift, zero_add, hB, map_sum]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [map_smul, hctrl q, smul_zero]
  rwa [hval] at hcomp
/-- A function continuous on `[a, b]` with zero derivative on `(a, b) \ S` for a finite set `S`
is constant at the endpoints: `f b = f a`. -/
theorem eq_of_hasDerivAt_zero_off_finset (S : Finset ℝ) : ∀ {a b : ℝ} {f : ℝ → ℝ}, a ≤ b →
    ContinuousOn f (Set.Icc a b) → (∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f 0 t) → f b = f a
    := by induction S using Finset.induction_on with
  | empty =>
    intro a b f hab hfc hf'; rcases hab.lt_or_eq with hlt | rfl
    · let m := (f b - f a) / (b - a); let g : ℝ → ℝ := fun t ↦ f t - m * (t - a)
      have hgc : ContinuousOn g (Set.Icc a b) :=
        hfc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hgab : g a = g b := by
        dsimp [g, m]; rw [sub_self, mul_zero, sub_zero,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), sub_sub_cancel]
      have hg' : ∀ t ∈ Set.Ioo a b, HasDerivAt g (0 - m * (1 - 0)) t :=
        fun t ht ↦ (hf' t (by simpa using ht)).sub (((hasDerivAt_id t).sub (hasDerivAt_const t
          a)).const_mul m)
      obtain ⟨_, _, hm0⟩ := exists_hasDerivAt_eq_zero hlt hgc hgab hg'
      have hm : m = 0 := by linarith
      have hsub : f b - f a = 0 := (div_eq_zero_iff.mp hm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
    · rfl
  | @insert c S _ ih =>
    intro a b f hab hfc hf'; by_cases hc : c ∈ Set.Ioo a b
    · have h1 : f c = f a := ih hc.1.le (hfc.mono (Set.Icc_subset_Icc_right hc.2.le))
        fun t ht ↦ hf' t ⟨⟨ht.1.1, ht.1.2.trans hc.2⟩, by
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; exact ⟨ht.1.2.ne, ht.2⟩⟩
      have h2 : f b = f c :=
        ih hc.2.le (hfc.mono (Set.Icc_subset_Icc_left hc.1.le)) fun t ht ↦ hf' t ⟨⟨hc.1.trans
          ht.1.1, ht.1.2⟩, by simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; exact
          ⟨ht.1.1.ne', ht.2⟩⟩
      exact h2.trans h1
    · exact ih hab hfc fun t ht ↦ hf' t ⟨ht.1, by
        simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
        exact ⟨fun htc ↦ hc (htc ▸ ht.1), ht.2⟩⟩
/-- **First-integral conservation along piecewise smooth controlled trajectories.** -/
theorem conserved_of_isControlTrajectoryOn {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ →
    Matrix (Fin n) (Fin m) ℝ) (k : ℕ) {I : (Fin n → ℝ) → ℝ} (hI : Differentiable ℝ I) (hdrift : ∀ x
    t, fderiv ℝ I x (temporalHypergraphDrift A k x t) = 0) (hctrl : ∀ x t (q : Fin m), fderiv ℝ I x
    (fun r ↦ B t r q) = 0) {u : ℝ → (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ)} {t₀ t₁ : ℝ} (hx :
    IsControlTrajectoryOn A B k u x t₀ t₁) : I (x t₁) = I (x t₀) := by
  rcases hx with ⟨ht, hcont, S, hderiv⟩
  exact eq_of_hasDerivAt_zero_off_finset S ht (hI.continuous.comp_continuousOn hcont)
    fun t htS ↦ hasDerivAt_comp_controlRHS_zero A B k (hI (x t)) (hderiv t htS)
      (hdrift (x t) t) (hctrl (x t) t)
/-- **First-integral obstruction to local weak controllability.** -/
theorem not_isLocallyWeaklyControllableAt_of_conserved_invariant {n m : ℕ} (A : (j : ℕ) → ℝ →
    CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (I : (Fin n → ℝ) → ℝ) (x₀ : Fin n
    → ℝ) (t₀ : ℝ) (hcons : ∀ {t₁ : ℝ} {u : ℝ → (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ)},
    IsControlTrajectoryOn A B k u x t₀ t₁ → I (x t₁) = I (x t₀)) (hnonconst : ∀ U ∈ nhds x₀, ∃ x₁ ∈
    U, I x₁ ≠ I x₀) : ¬ IsLocallyWeaklyControllableAt A B k x₀ t₀ := by
  rintro ⟨U, hU, hreach⟩; obtain ⟨x₁, hx₁U, hne⟩ := hnonconst U hU
  obtain ⟨t₁, _, u, x, _, htraj, hx₀, hx₁⟩ := hreach x₁ hx₁U
  have heq := hcons htraj; rw [hx₀, hx₁] at heq; exact hne heq
/-! #### Compiling Counterexample 1: 3-node, 3-uniform single-hyperedge system -/
/-- Single 3-uniform hyperedge `{0, 1, 2}` on `Fin 3`. -/
def errataThreeEdge : Finset (Finset (Fin 3)) := {Finset.univ}
/-- Adjacency tensor of the 3-node, 3-uniform single-hyperedge hypergraph `{0, 1, 2}`. -/
def errataThreeTensor : CubicTensor 3 3 ℝ := edgeWeightedTensor errataThreeEdge 1
/-- Multi-order temporal tensor family on `Fin 3` with `errataThreeA 3 t = errataThreeTensor`. -/
def errataThreeA : (j : ℕ) → ℝ → CubicTensor j 3 ℝ
  | 3, _ => errataThreeTensor
  | _, _ => 0
/-- Single-input control matrix `B(t) = e_0 = ![1, 0, 0]ᵀ` actuating node `0` of `Fin 3`. -/
def errataThreeB (_ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
/-- `errataThreeTensor` is symmetric under all mode permutations. -/
theorem isSymmetric_errataThreeTensor : errataThreeTensor.IsSymmetric :=
    isSymmetric_edgeWeightedTensor errataThreeEdge 1
/-- `errataThreeA` is a symmetric temporal tensor family up to order `3`. -/
theorem isSymmetricTemporalFamily_errataThreeA : IsSymmetricTemporalFamily errataThreeA 3 := by
  intro j hj _; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
  have hj : j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl
  · intro _ _; rfl
  · exact isSymmetric_errataThreeTensor
private lemma errataThreeTensor_apply_eq (i j k : Fin 3) : errataThreeTensor ![i, j, k] = if i ≠ j ∧
    i ≠ k ∧ j ≠ k then 1 else 0 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
private lemma errataThreeTensor_matContract (x : Fin 3 → ℝ) : errataThreeTensor.matContract x =
    (!![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; rw [matContract_three_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, errataThreeTensor_apply_eq]
private lemma errataThreeTensor_vecContract (x : Fin 3 → ℝ) : errataThreeTensor.vecContract x = ![2
    * x 1 * x 2, 2 * x 0 * x 2, 2 * x 0 * x 1] := by
  rw [← CubicTensor.mulVec_matContract (by decide : 2 ≤ 3), errataThreeTensor_matContract]
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
/-- Explicit closed form of `temporalHypergraphDrift errataThreeA 3 x t`. -/
theorem temporalHypergraphDrift_errataThreeA (x : Fin 3 → ℝ) (t : ℝ) : temporalHypergraphDrift
    errataThreeA 3 x t = ![2 * x 1 * x 2, 2 * x 0 * x 2, 2 * x 0 * x 1] := by
  rw [temporalHypergraphDrift_eq_single_of_homogeneous errataThreeA (by decide) t]
  · exact errataThreeTensor_vecContract x
  · intro j hj hne; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; have hj2 : j = 2 := by omega
    subst hj2; rfl
/-- Explicit matrix formula for `temporalDriftJacobian errataThreeA 3 x t`. -/
theorem temporalDriftJacobian_errataThreeA (x : Fin 3 → ℝ) (t : ℝ) : temporalDriftJacobian
    errataThreeA 3 x t = (2 : ℝ) • (!![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] : Matrix (Fin 3)
    (Fin 3) ℝ) := by
  rw [temporalDriftJacobian_eq_single_of_homogeneous errataThreeA (by decide) t]
  · change ((3 : ℝ) - 1) • errataThreeTensor.matContract x = _
    rw [errataThreeTensor_matContract]; norm_num
  · intro l hl hne; rcases Finset.mem_Icc.mp hl with ⟨_, _⟩; have hl2 : l = 2 := by omega
    subst hl2; rfl
/-- Along `(errataThreeA, errataThreeB, 3)`, `(x t 1)^2 - (x t 2)^2` has time derivative `0`. -/
theorem hasDerivAt_errataThree_quadratic_invariant {x : ℝ → (Fin 3 → ℝ)} {u : ℝ → (Fin 1 → ℝ)} {t :
    ℝ} (hx : HasDerivAt x (temporalControlRHS errataThreeA errataThreeB 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ (x s 1) ^ 2 - (x s 2) ^ 2) 0 t := by
  have hx1 : HasDerivAt (fun s ↦ x s 1) (2 * x t 0 * x t 2) t := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hx
    change HasDerivAt (fun s ↦ x s 1)
      (temporalControlRHS errataThreeA errataThreeB 3 (x t) (u t) t 1) t at hp
    have hval : (temporalHypergraphDrift errataThreeA 3 (x t) t + errataThreeB t *ᵥ u t) 1 =
        2 * x t 0 * x t 2 := by
      rw [temporalHypergraphDrift_errataThreeA]; simp [errataThreeB, Matrix.mulVec, dotProduct]
    rwa [temporalControlRHS_def, hval] at hp
  have hx2 : HasDerivAt (fun s ↦ x s 2) (2 * x t 0 * x t 1) t := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hx
    change HasDerivAt (fun s ↦ x s 2)
      (temporalControlRHS errataThreeA errataThreeB 3 (x t) (u t) t 2) t at hp
    have hval : (temporalHypergraphDrift errataThreeA 3 (x t) t + errataThreeB t *ᵥ u t) 2 =
        2 * x t 0 * x t 1 := by
      rw [temporalHypergraphDrift_errataThreeA]; simp [errataThreeB, Matrix.mulVec, dotProduct]
    rwa [temporalControlRHS_def, hval] at hp
  convert (hx1.pow 2).sub (hx2.pow 2) using 1; ring
/-- **Quadratic conservation law for `(errataThreeA, errataThreeB, 3)`.** -/
theorem errataThree_quadratic_invariant_conserved {u : ℝ → (Fin 1 → ℝ)} {x : ℝ → (Fin 3 → ℝ)} {t₀ t₁
    : ℝ} (hx : IsControlTrajectoryOn errataThreeA errataThreeB 3 u x t₀ t₁) : (x t₁ 1) ^ 2 - (x t₁
    2) ^ 2 = (x t₀ 1) ^ 2 - (x t₀ 2) ^ 2 := by
  rcases hx with ⟨ht, hcont, S, hderiv⟩
  have hqcont : ContinuousOn (fun s ↦ (x s 1) ^ 2 - (x s 2) ^ 2) (Set.Icc t₀ t₁) :=
    (((continuous_apply 1).comp_continuousOn hcont).pow 2).sub (((continuous_apply
      2).comp_continuousOn hcont).pow 2)
  exact eq_of_hasDerivAt_zero_off_finset S ht hqcont fun t htS ↦
    hasDerivAt_errataThree_quadratic_invariant (hderiv t htS)
/-- The system `(errataThreeA, errataThreeB, 3)` is not locally weakly controllable. -/
theorem not_isLocallyWeaklyControllableAt_errataThree (x₀ : Fin 3 → ℝ) (t₀ : ℝ) : ¬
    IsLocallyWeaklyControllableAt errataThreeA errataThreeB 3 x₀ t₀ := by
  refine not_isLocallyWeaklyControllableAt_of_conserved_invariant errataThreeA errataThreeB 3
    (fun y ↦ (y 1) ^ 2 - (y 2) ^ 2) x₀ t₀
    (fun htraj ↦ errataThree_quadratic_invariant_conserved htraj) ?_
  intro U hU; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2; have hε : 0 < ε := half_pos hδ
  let s : ℝ := if 0 ≤ x₀ 1 then ε else -ε; let x₁ : Fin 3 → ℝ := Function.update x₀ 1 (x₀ 1 + s)
  have hdist : dist x₁ x₀ < δ := by
    rw [dist_pi_lt_iff hδ]; intro i; by_cases hi : i = 1
    · subst hi; simp only [x₁, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      by_cases h0 : 0 ≤ x₀ 1 <;> simp [s, h0, abs_of_pos hε, ε, half_lt_self hδ]
    · simp [x₁, Function.update_of_ne hi, hδ]
  refine ⟨x₁, hball hdist, ?_⟩
  simp only [x₁, Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hs2 : 0 < s ^ 2 := by dsimp [s]; split_ifs <;> nlinarith
  have hxs : 0 ≤ x₀ 1 * s := by dsimp [s]; split_ifs <;> nlinarith
  intro heq; linarith
/-- The 3-node, 3-uniform system `(errataThreeA, errataThreeB, 3)` is not weakly controllable. -/
theorem not_isWeaklyControllable_errataThree : ¬ IsWeaklyControllable errataThreeA errataThreeB 3 :=
    fun h ↦ not_isLocallyWeaklyControllableAt_errataThree 0 1 (h 0 1 zero_lt_one)
private noncomputable def errataThreeLinMap : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ![0, 2 * x 2, 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
private lemma fderiv_errataThreeLinMap (x v : Fin 3 → ℝ) : fderiv ℝ (fun y : Fin 3 → ℝ ↦ (![0, 2 * y
    2, 2 * y 1] : Fin 3 → ℝ)) x v = ![0, 2 * v 2, 2 * v 1] := by
  have h : (fun y : Fin 3 → ℝ ↦ (![0, 2 * y 2, 2 * y 1] : Fin 3 → ℝ)) = errataThreeLinMap := rfl
  rw [h, errataThreeLinMap.hasFDerivAt.fderiv]; rfl
private lemma errataThree_col1_inl : paperCtrlCol errataThreeA errataThreeB 3 1 (Sum.inl 0) = fun x
    _ ↦ ![0, 2 * x 2, 2 * x 1] := by
  funext x t r; rw [paperCtrlCol_succ_inl, paperDriftStep_def, temporalDriftJacobian_errataThreeA]
  have h0 : (fun s ↦ paperCtrlCol errataThreeA errataThreeB 3 0 (0 : Fin 1) x s) =
      fun _ r' ↦ errataThreeB 0 r' 0 := rfl
  rw [h0, deriv_const, sub_zero]; fin_cases r <;> simp [Matrix.mulVec, dotProduct, errataThreeB]
private lemma errataThree_col1_inr : paperCtrlCol errataThreeA errataThreeB 3 1 (Sum.inr (0, 0)) = 0
    := by funext x t; rw [paperCtrlCol_succ_inr]; exact inputBracketStep_const_state _ _ x t
private lemma errataThree_paperCol2_inl_inl (x : Fin 3 → ℝ) (t : ℝ) : paperCtrlCol errataThreeA
    errataThreeB 3 2 (Sum.inl (Sum.inl 0)) x t = ![4 * (x 2) ^ 2 + 4 * (x 1) ^ 2, 4 * x 0 * x 1, 4 *
    x 0 * x 2] := by
  rw [paperCtrlCol_succ_inl, errataThree_col1_inl, paperDriftStep_def, deriv_const, sub_zero,
    temporalDriftJacobian_errataThreeA]
  funext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
private lemma errataThree_lieCol2_inl_inl (x : Fin 3 → ℝ) (t : ℝ) : lieCtrlCol errataThreeA
    errataThreeB 3 2 (Sum.inl (Sum.inl 0)) x t = ![4 * (x 2) ^ 2 + 4 * (x 1) ^ 2, 0, 0] := by
  rw [lieCtrlCol_succ_inl, lieCtrlCol_one_eq_paperCtrlCol_one, errataThree_col1_inl,
    lieDriftStep_def, deriv_const, sub_zero, fderiv_errataThreeLinMap,
    temporalHypergraphDrift_errataThreeA, temporalDriftJacobian_errataThreeA]
  funext r; fin_cases r <;> simp <;> ring
private lemma errataThree_lieCol2_inr_inl (x : Fin 3 → ℝ) (t : ℝ) : lieCtrlCol errataThreeA
    errataThreeB 3 2 (Sum.inr (Sum.inl 0, 0)) x t = 0 := by
  rw [lieCtrlCol_succ_inr, lieCtrlCol_one_eq_paperCtrlCol_one, errataThree_col1_inl,
    inputBracketStep_def, fderiv_errataThreeLinMap]
  funext r; fin_cases r <;> simp [errataThreeB]
private lemma vecMul_lieControllabilityMatrix_errataThree_of_orth (x : Fin 3 → ℝ) (t : ℝ) {a b : ℝ}
    (hab : a * x 2 + b * x 1 = 0) : (![0, a, b] : Fin 3 → ℝ) ᵥ* lieControllabilityMatrix
    errataThreeA errataThreeB 3 x t = 0 := by
  ext ⟨i, p⟩; simp only [Matrix.vecMul, dotProduct, lieControllabilityMatrix_apply, Pi.zero_apply]
  fin_cases i
  · obtain rfl := Subsingleton.elim p 0; simp [errataThreeB]
  · change (![0, a, b] : Fin 3 → ℝ) ⬝ᵥ lieCtrlCol errataThreeA errataThreeB 3 1 p x t = 0
    rw [lieCtrlCol_one_eq_paperCtrlCol_one]; rcases p with q | ⟨q, q'⟩
    · obtain rfl := Subsingleton.elim q 0
      rw [errataThree_col1_inl]; simp [dotProduct, Fin.sum_univ_three]; linarith
    · obtain rfl := Subsingleton.elim q 0; obtain rfl := Subsingleton.elim q' 0
      rw [errataThree_col1_inr]; simp
  · change (![0, a, b] : Fin 3 → ℝ) ⬝ᵥ lieCtrlCol errataThreeA errataThreeB 3 2 p x t = 0
    rcases p with (q | ⟨q, q'⟩) | ⟨q | ⟨q, q'⟩, q''⟩ <;> obtain rfl := Subsingleton.elim q 0
    · rw [errataThree_lieCol2_inl_inl]; simp [dotProduct, Fin.sum_univ_three]
    · obtain rfl := Subsingleton.elim q' 0
      rw [lieCtrlCol_succ_inl, lieCtrlCol_one_eq_paperCtrlCol_one, errataThree_col1_inr,
        lieDriftStep_zero]; simp
    · obtain rfl := Subsingleton.elim q'' 0; rw [errataThree_lieCol2_inr_inl]; simp
    · obtain rfl := Subsingleton.elim q' 0; obtain rfl := Subsingleton.elim q'' 0
      rw [lieCtrlCol_succ_inr, lieCtrlCol_one_eq_paperCtrlCol_one, errataThree_col1_inr,
        inputBracketStep_zero]; simp
/-- Every column of `lieControllabilityMatrix errataThreeA errataThreeB 3 x t` is annihilated. -/
theorem vecMul_lieControllabilityMatrix_errataThree_eq_zero (x : Fin 3 → ℝ) (t : ℝ) : (![0, x 1, - x
    2] : Fin 3 → ℝ) ᵥ* lieControllabilityMatrix errataThreeA errataThreeB 3 x t = 0 :=
    vecMul_lieControllabilityMatrix_errataThree_of_orth x t (by ring)
/-- At every `(x, t)`, `lieControllabilityMatrix errataThreeA errataThreeB 3 x t` has rank `≤ 2`. -/
theorem rank_lieControllabilityMatrix_errataThree_le_two (x : Fin 3 → ℝ) (t : ℝ) :
    (lieControllabilityMatrix errataThreeA errataThreeB 3 x t).rank ≤ 2 := by
  by_cases hx : x 1 = 0 ∧ x 2 = 0
  · have hne : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
      have h1 := congrFun h 1; norm_num at h1
    exact rank_le_sub_one_of_vecMul_eq_zero _ hne
      (vecMul_lieControllabilityMatrix_errataThree_of_orth x t (by simp [hx.2]))
  · have hne : (![0, x 1, - x 2] : Fin 3 → ℝ) ≠ 0 := fun h ↦ hx
      ⟨by simpa using congrFun h 1, neg_eq_zero.mp (by simpa using congrFun h 2)⟩
    exact rank_le_sub_one_of_vecMul_eq_zero _ hne
      (vecMul_lieControllabilityMatrix_errataThree_eq_zero x t)
/-- At `![1, 1, 2]`, `paperControllabilityMatrix errataThreeA errataThreeB 3` has full rank `3`. -/
theorem rank_paperControllabilityMatrix_errataThree_eq_three (t₀ : ℝ) : (paperControllabilityMatrix
    errataThreeA errataThreeB 3 ![1, 1, 2] t₀).rank = 3 := by
  refine (Matrix.mulVec_surjective_iff_rank_eq_card.mp ?_).trans (Fintype.card_fin 3); intro y
  let idx₀ : Σ i : Fin 3, CtrlColIdx 1 i.val := ⟨0, 0⟩
  let idx₁ : Σ i : Fin 3, CtrlColIdx 1 i.val := ⟨1, Sum.inl 0⟩
  let idx₂ : Σ i : Fin 3, CtrlColIdx 1 i.val := ⟨2, Sum.inl (Sum.inl 0)⟩
  let c₁ : ℝ := (2 * y 1 - y 2) / 6; let c₂ : ℝ := (2 * y 2 - y 1) / 12; let c₀ : ℝ := y 0 - 20 * c₂
  refine ⟨fun idx ↦ (if idx = idx₀ then c₀ else 0) + (if idx = idx₁ then c₁ else 0) +
    (if idx = idx₂ then c₂ else 0), ?_⟩
  let C := paperControllabilityMatrix errataThreeA errataThreeB 3 ![1, 1, 2] t₀; ext r
  have hsum : (C *ᵥ fun idx ↦ (if idx = idx₀ then c₀ else 0) + (if idx = idx₁ then c₁ else 0) + (if
      idx = idx₂ then c₂ else 0)) r = C r idx₀ * c₀ + C r idx₁ * c₁ + C r idx₂ * c₂ := by
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  have hcol0 : C r idx₀ = (![1, 0, 0] : Fin 3 → ℝ) r := by fin_cases r <;> rfl
  have hcol1 : C r idx₁ = (![0, 4, 2] : Fin 3 → ℝ) r := by
    change paperCtrlCol errataThreeA errataThreeB 3 1 (Sum.inl 0) ![1, 1, 2] t₀ r = _
    rw [errataThree_col1_inl]; fin_cases r <;> norm_num
  have hcol2 : C r idx₂ = (![20, 4, 8] : Fin 3 → ℝ) r := by
    change paperCtrlCol errataThreeA errataThreeB 3 2 (Sum.inl (Sum.inl 0)) ![1, 1, 2] t₀ r = _
    rw [errataThree_paperCol2_inl_inl]; fin_cases r <;> norm_num
  rw [hcol0, hcol1, hcol2]; fin_cases r <;> dsimp [c₀, c₁, c₂] <;> ring
/-! #### Compiling Counterexample 2: 2-node linear time-varying system with rank drop at `t₀ = 1` -/
/-- Zero temporal tensor family on `Fin 2` (2-node empty temporal graph). -/
def errataLinearA : (j : ℕ) → ℝ → CubicTensor j 2 ℝ := fun _ _ ↦ 0
/-- Time-varying control matrix `B(t) = (t - 1) ^ 2 • 1` on `Fin 2`. -/
def errataLinearB (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (t - 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- `errataLinearA` is a symmetric temporal tensor family up to order `2`. -/
theorem isSymmetricTemporalFamily_errataLinearA : IsSymmetricTemporalFamily errataLinearA 2 := fun _
    _ _ _ _ ↦ rfl
private lemma linearCtrlBlock_errataLinear_one (t : ℝ) : linearCtrlBlock (errataLinearA 2)
    errataLinearB 1 t = - ((2 * (t - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [linearCtrlBlock_succ, linearCtrlBlock_zero]
  have hA0 : (errataLinearA 2 t).toMatrix = 0 := by ext i j; rfl
  rw [hA0, Matrix.zero_mul, zero_sub, neg_inj]
  have hderiv (q : Fin 2) : HasDerivAt (fun s r' ↦ errataLinearB s r' q) (fun r' ↦ ((2 * (t - 1)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) r' q) t := by
    have hfun : (fun s r' ↦ errataLinearB s r' q) = fun s ↦ (s - 1) ^ 2 • fun r' ↦ (1 : Matrix
        (Fin 2) (Fin 2) ℝ) r' q :=
      rfl
    rw [hfun]
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
      have hp := ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).pow 2
      change HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) ((2 : ℝ) * (t - 1) ^ (2 - 1) * (1 - 0)) t at hp
      convert hp using 1; ring
    exact hpow.smul_const (fun r' ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) r' q)
  ext r q; change deriv (fun s r' ↦ errataLinearB s r' q) t r = _; rw [(hderiv q).deriv]
/-- At `t₀ = 1`, `linearControllabilityMatrix (errataLinearA 2) errataLinearB 1` vanishes. -/
theorem linearControllabilityMatrix_errataLinear_at_one : linearControllabilityMatrix (errataLinearA
    2) errataLinearB 1 = 0 := by
  ext r ⟨i, q⟩; rw [linearControllabilityMatrix_apply]; fin_cases i
  · change errataLinearB 1 r q = 0; simp [errataLinearB]
  · change linearCtrlBlock (errataLinearA 2) errataLinearB 1 1 r q = 0
    rw [linearCtrlBlock_errataLinear_one]; simp
/-- At `t₀ = 1`, `paperControllabilityMatrix errataLinearA errataLinearB 2 x₀ 1 = 0`. -/
theorem paperControllabilityMatrix_errataLinear_at_one (x₀ : Fin 2 → ℝ) : paperControllabilityMatrix
    errataLinearA errataLinearB 2 x₀ 1 = 0 := by
  ext r ⟨i, p⟩; rw [paperControllabilityMatrix_apply]
  rcases eq_pureDriftIdx_or_not_isPureDriftIdx p with ⟨q, rfl⟩ | hnot
  · rw [paperCtrlCol_two_pureDriftIdx]
    exact congrFun (congrFun linearControllabilityMatrix_errataLinear_at_one r) (i, q)
  · rw [paperCtrlCol_two_of_not_isPureDriftIdx _ _ p hnot]; rfl
/-- At `t₀ = 1`, `lieControllabilityMatrix errataLinearA errataLinearB 2 x₀ 1 = 0`. -/
theorem lieControllabilityMatrix_errataLinear_at_one (x₀ : Fin 2 → ℝ) : lieControllabilityMatrix
    errataLinearA errataLinearB 2 x₀ 1 = 0 := by
  rw [lieControllabilityMatrix_two_eq_paperControllabilityMatrix_two,
    paperControllabilityMatrix_errataLinear_at_one]
/-- At `t₀ = 1`, the controllability matrix of `(errataLinearA, errataLinearB, 2)` has rank `0`. -/
theorem rank_paperControllabilityMatrix_errataLinear_at_one (x₀ : Fin 2 → ℝ) :
    (paperControllabilityMatrix errataLinearA errataLinearB 2 x₀ 1).rank = 0 := by
  rw [paperControllabilityMatrix_errataLinear_at_one, Matrix.rank_zero]
/-- Despite rank 0 at `t₀ = 1`, `(errataLinearA, errataLinearB, 2)` is weakly controllable. -/
theorem isWeaklyControllable_errataLinear : IsWeaklyControllable errataLinearA errataLinearB 2 := by
  intro x₀ t₀ _; refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ ↦ ?_⟩
  let J : ℝ := t₀ ^ 3 - (t₀ - 1) ^ 3
  have hJpos : 0 < J := by
    have hsq : 0 ≤ (t₀ - 1 / 2) ^ 2 := sq_nonneg (t₀ - 1 / 2)
    have hid : J = 3 * (t₀ - 1 / 2) ^ 2 + 1 / 4 := by dsimp [J]; ring
    linarith
  have hJne : J ≠ 0 := hJpos.ne'; let u₀ : Fin 2 → ℝ := (3 / J) • (x₁ - x₀)
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ x₀ + (((t - 1) ^ 3 - (t₀ - 1) ^ 3) / J) • (x₁ - x₀)
  refine ⟨t₀ + 1, by linarith, fun _ ↦ u₀, x, isPiecewiseContinuousOn_const u₀ t₀ (t₀ + 1),
    IsSmoothControlTrajectoryOn.isControlTrajectoryOn ⟨by linarith, fun t _ ↦ ?_⟩,
    by ext i; simp [x], ?_⟩
  · have hdrift : temporalHypergraphDrift errataLinearA 2 (x t) t = 0 := by
      rw [temporalHypergraphDrift_two]
      have h0 : (errataLinearA 2 t).toMatrix = 0 := by ext i j; rfl
      rw [h0, Matrix.zero_mulVec]
    rw [temporalControlRHS_def, hdrift, zero_add]
    have hBu : errataLinearB t *ᵥ u₀ = ((3 * (t - 1) ^ 2) / J) • (x₁ - x₀) := by
      ext i
      simp only [errataLinearB, u₀, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hBu]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3 - (t₀ - 1) ^ 3) (3 * (t - 1) ^ 2) t := by
      have hp :=
        (((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).pow 3).sub (hasDerivAt_const t ((t₀ -
          1) ^ 3))
      change HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3 - (t₀ - 1) ^ 3)
        ((3 : ℝ) * (t - 1) ^ (3 - 1) * (1 - 0) - 0) t at hp
      convert hp using 1; ring
    have hscalar := h1.div_const J
    have hadd := (hasDerivAt_const t x₀).add (hscalar.smul_const (x₁ - x₀))
    change HasDerivAt x (0 + ((3 * (t - 1) ^ 2) / J) • (x₁ - x₀)) t at hadd; simpa using hadd
  · ext i; change x₀ i + (((t₀ + 1 - 1) ^ 3 - (t₀ - 1) ^ 3) / J) * (x₁ i - x₀ i) = x₁ i
    rw [add_sub_cancel_right, div_self hJne, one_mul, add_sub_cancel]
/-! ### Section 4: Driver Nodes, MNDN, and Greedy Selection -/
/-- Diagonal driver-node control matrix `B_D ∈ ℝ^{n × n}` for driver node subset `D`. -/
def driverFullMatrix {n : ℕ} (D : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun
    i ↦ if i ∈ D then 1 else 0
lemma driverFullMatrix_def {n : ℕ} (D : Finset (Fin n)) : driverFullMatrix D = Matrix.diagonal fun i
    ↦ if i ∈ D then 1 else 0 := rfl
@[simp, grind =] theorem driverFullMatrix_apply {n : ℕ} (D : Finset (Fin n)) (i j : Fin n) :
    driverFullMatrix D i j = if i = j then (if i ∈ D then 1 else 0) else 0 := by
  simp [driverFullMatrix, Matrix.diagonal_apply]
@[simp, grind =] theorem driverFullMatrix_empty {n : ℕ} : driverFullMatrix (∅ : Finset (Fin n)) = 0
    := by ext i j; simp
@[simp, grind =] theorem driverFullMatrix_univ {n : ℕ} : driverFullMatrix (Finset.univ : Finset
    (Fin n)) = 1 := by ext i j; simp [driverFullMatrix, Matrix.diagonal_apply, Matrix.one_apply]
/-- Control matrix `B ∈ ℝ^{n × m}` whose `q`-th column is the standard basis vector `e_{v_q}`. -/
def driverBasisMatrix {n m : ℕ} (v : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r q
    ↦ if r = v q then 1 else 0
lemma driverBasisMatrix_def {n m : ℕ} (v : Fin m → Fin n) : driverBasisMatrix v = Matrix.of fun r q
    ↦ if r = v q then 1 else 0 := rfl
@[simp, grind =] theorem driverBasisMatrix_apply {n m : ℕ} (v : Fin m → Fin n) (r : Fin n) (q :
    Fin m) : driverBasisMatrix v r q = if r = v q then 1 else 0 := rfl
/-- Multiplying `driverBasisMatrix v` by `Pi.single q 1` yields `Pi.single (v q) 1`. -/
theorem driverBasisMatrix_mulVec_single {n m : ℕ} (v : Fin m → Fin n) (q : Fin m) :
    driverBasisMatrix v *ᵥ Pi.single q 1 = Pi.single (v q) 1 := by
  ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm]
/-- Controllability rank `rank(C_D(x, t))` for `D` under `lieControllabilityMatrix`. -/
noncomputable def driverControllabilityRank {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D
    : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : ℕ := (lieControllabilityMatrix A (fun _ ↦
    driverFullMatrix D) k x t).rank
lemma driverControllabilityRank_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D :
    Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : driverControllabilityRank A k D x t =
    (lieControllabilityMatrix A (fun _ ↦ driverFullMatrix D) k x t).rank := rfl
/-- Controllability rank `rank(C_D(x, t))` for `D` under `paperControllabilityMatrix`. -/
noncomputable def paperDriverControllabilityRank {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k :
    ℕ) (D : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : ℕ := (paperControllabilityMatrix A (fun _ ↦
    driverFullMatrix D) k x t).rank
lemma paperDriverControllabilityRank_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D :
    Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : paperDriverControllabilityRank A k D x t =
    (paperControllabilityMatrix A (fun _ ↦ driverFullMatrix D) k x t).rank := rfl
/-- `driverControllabilityRank` is bounded above by `n`. -/
theorem driverControllabilityRank_le {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D :
    Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : driverControllabilityRank A k D x t ≤ n := by
  simpa [driverControllabilityRank] using
    (lieControllabilityMatrix A (fun _ ↦ driverFullMatrix D) k x t).rank_le_card_height
/-- `paperDriverControllabilityRank` is bounded above by `n`. -/
theorem paperDriverControllabilityRank_le {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (D : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : paperDriverControllabilityRank A k D x t ≤ n :=
    by
  simpa [paperDriverControllabilityRank] using
    (paperControllabilityMatrix A (fun _ ↦ driverFullMatrix D) k x t).rank_le_card_height
/-- Marginal controllability rank increment `Δ(v) = rank(C_{D ∪ {v}}(x, t)) - rank(C_D(x, t))`. -/
noncomputable def driverDeltaRank {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset
    (Fin n)) (v : Fin n) (x : Fin n → ℝ) (t : ℝ) : ℕ := driverControllabilityRank A k (insert v D) x
    t - driverControllabilityRank A k D x t
lemma driverDeltaRank_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset (Fin n))
    (v : Fin n) (x : Fin n → ℝ) (t : ℝ) : driverDeltaRank A k D v x t = driverControllabilityRank A
    k (insert v D) x t - driverControllabilityRank A k D x t := rfl
/-- Adding a node `v ∈ D` yields zero marginal rank increment. -/
theorem driverDeltaRank_of_mem {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    {D : Finset (Fin n)} {v : Fin n} (hv : v ∈ D) (x : Fin n → ℝ) (t : ℝ) : driverDeltaRank A k D v
    x t = 0 := by rw [driverDeltaRank_def, Finset.insert_eq_of_mem hv, Nat.sub_self]
/-- A driver node subset `D` achieves full controllability rank at `(x, t)` if its rank is `n`. -/
def IsFullRankDriverSet {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset (Fin n))
    (x : Fin n → ℝ) (t : ℝ) : Prop := driverControllabilityRank A k D x t = n
lemma isFullRankDriverSet_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset
    (Fin n)) (x : Fin n → ℝ) (t : ℝ) : IsFullRankDriverSet A k D x t = (driverControllabilityRank A
    k D x t = n) := rfl
@[simp, grind =] theorem isFullRankDriverSet_iff {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k :
    ℕ) (D : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : IsFullRankDriverSet A k D x t ↔
    driverControllabilityRank A k D x t = n := Iff.rfl
/-- When `0 < n`, actuating all nodes `D = Finset.univ` achieves full controllability rank `n`. -/
theorem isFullRankDriverSet_univ {n : ℕ} (hn : 0 < n) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : IsFullRankDriverSet A k Finset.univ x t := by
  rw [isFullRankDriverSet_iff, driverControllabilityRank_def]
  have hsurj : Function.Surjective (lieControllabilityMatrix A (fun _ ↦ driverFullMatrix
      Finset.univ) k x t).mulVec := by
    intro y; let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨fun idx ↦ if h : idx.1 = i₀ then y (cast (by rw [h]) idx.2) else 0, ?_⟩
    ext r; simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_sigma,
      Finset.sum_eq_single i₀ (fun i _ hne ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    change ∑ q : Fin n,
      lieCtrlCol A (fun _ ↦ driverFullMatrix Finset.univ) k 0 q x t r * y q = y r
    simp [Matrix.one_apply]
  simpa [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
/-- Minimum number of driver nodes (MNDN) at `(x, t)`. -/
noncomputable def minDriverNodeCount {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  sInf {c : ℕ | ∃ D : Finset (Fin n), D.card = c ∧ IsFullRankDriverSet A k D x t}
lemma minDriverNodeCount_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ)
    (t : ℝ) : minDriverNodeCount A k x t = sInf {c : ℕ | ∃ D : Finset (Fin n), D.card = c ∧
    IsFullRankDriverSet A k D x t} := rfl
/-- Any full-rank driver node subset `D` upper-bounds `minDriverNodeCount A k x t ≤ D.card`. -/
theorem minDriverNodeCount_le_of_isFullRankDriverSet {n : ℕ} {A : (j : ℕ) → ℝ → CubicTensor j n ℝ}
    {k : ℕ} {D : Finset (Fin n)} {x : Fin n → ℝ} {t : ℝ} (hD : IsFullRankDriverSet A k D x t) :
    minDriverNodeCount A k x t ≤ D.card := Nat.sInf_le ⟨D, rfl, hD⟩
/-- When `0 < n`, `minDriverNodeCount A k x t ≤ n`. -/
theorem minDriverNodeCount_le_card {n : ℕ} (hn : 0 < n) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k :
    ℕ) (x : Fin n → ℝ) (t : ℝ) : minDriverNodeCount A k x t ≤ n := by
  simpa using minDriverNodeCount_le_of_isFullRankDriverSet (isFullRankDriverSet_univ hn A k x t)

private lemma lieCtrlCol_const_eq_or_zero {n m₁ m₂ : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B₁ : Matrix (Fin n) (Fin m₁) ℝ) (B₂ : Matrix (Fin n) (Fin m₂) ℝ) (k : ℕ)
    (h₁₂ : ∀ q₁ : Fin m₁, (∃ q₂ : Fin m₂, (fun r ↦ B₁ r q₁) = fun r ↦ B₂ r q₂) ∨
      (fun r ↦ B₁ r q₁) = 0) :
    ∀ (i : ℕ) (p₁ : CtrlColIdx m₁ i),
      (∃ p₂ : CtrlColIdx m₂ i,
        lieCtrlCol A (fun _ ↦ B₁) k i p₁ = lieCtrlCol A (fun _ ↦ B₂) k i p₂) ∨
      lieCtrlCol A (fun _ ↦ B₁) k i p₁ = 0
  | 0, q₁ => by
    rcases h₁₂ q₁ with ⟨q₂, hq⟩ | hzero
    · left; refine ⟨q₂, ?_⟩; funext x t r; exact congrFun hq r
    · right; funext x t r; exact congrFun hzero r
  | i + 1, Sum.inl p₁ => by
    rcases lieCtrlCol_const_eq_or_zero A B₁ B₂ k h₁₂ i p₁ with ⟨p₂, hp⟩ | hzero
    · left; refine ⟨Sum.inl p₂, ?_⟩
      rw [lieCtrlCol_succ_inl, lieCtrlCol_succ_inl, hp]
    · right; rw [lieCtrlCol_succ_inl, hzero]
      funext x t; exact lieDriftStep_zero A k x t
  | i + 1, Sum.inr (p₁, q₁) => by
    rcases lieCtrlCol_const_eq_or_zero A B₁ B₂ k h₁₂ i p₁ with ⟨p₂, hp⟩ | hzero
    · rcases h₁₂ q₁ with ⟨q₂, hq⟩ | hq0
      · left; refine ⟨Sum.inr (p₂, q₂), ?_⟩
        rw [lieCtrlCol_succ_inr, lieCtrlCol_succ_inr, hp]
        have hcol : (fun (_ : ℝ) r ↦ B₁ r q₁) = fun _ r ↦ B₂ r q₂ := funext fun _ ↦ hq
        rw [hcol]
      · right; rw [lieCtrlCol_succ_inr]
        funext x t
        change - fderiv ℝ (fun y ↦ lieCtrlCol A (fun _ ↦ B₁) k i p₁ y t) x
          (fun r ↦ B₁ r q₁) = 0
        rw [hq0, map_zero, neg_zero]
    · right; rw [lieCtrlCol_succ_inr, hzero]
      funext x t; exact inputBracketStep_zero _ x t

private lemma range_lieControllabilityMatrix_le_of_const_col_subset {n m₁ m₂ : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B₁ : Matrix (Fin n) (Fin m₁) ℝ) (B₂ : Matrix (Fin n) (Fin m₂) ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ)
    (h₁₂ : ∀ q₁ : Fin m₁, (∃ q₂ : Fin m₂, (fun r ↦ B₁ r q₁) = fun r ↦ B₂ r q₂) ∨
      (fun r ↦ B₁ r q₁) = 0) :
    LinearMap.range (lieControllabilityMatrix A (fun _ ↦ B₁) k x t).mulVecLin ≤
      LinearMap.range (lieControllabilityMatrix A (fun _ ↦ B₂) k x t).mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  have hsub : Set.range (lieControllabilityMatrix A (fun _ ↦ B₁) k x t)ᵀ ⊆
      insert 0 (Set.range (lieControllabilityMatrix A (fun _ ↦ B₂) k x t)ᵀ) := by
    rintro _ ⟨⟨i, p₁⟩, rfl⟩
    rcases lieCtrlCol_const_eq_or_zero A B₁ B₂ k h₁₂ i.val p₁ with ⟨p₂, hp⟩ | hzero
    · right; refine ⟨⟨i, p₂⟩, ?_⟩; ext r
      rw [Matrix.transpose_apply, Matrix.transpose_apply,
        lieControllabilityMatrix_apply, lieControllabilityMatrix_apply]
      exact (congrFun (congrFun (congrFun hp x) t) r).symm
    · left; ext r
      rw [Matrix.transpose_apply, lieControllabilityMatrix_apply, hzero]; rfl
  calc Submodule.span ℝ (Set.range (lieControllabilityMatrix A (fun _ ↦ B₁) k x t)ᵀ)
      ≤ Submodule.span ℝ
          (insert 0 (Set.range (lieControllabilityMatrix A (fun _ ↦ B₂) k x t)ᵀ)) :=
        Submodule.span_mono hsub
    _ = Submodule.span ℝ (Set.range (lieControllabilityMatrix A (fun _ ↦ B₂) k x t)ᵀ) :=
        Submodule.span_insert_zero

/-- If two time-invariant control matrices `B₁` and `B₂` have the same nonzero column set, then
their Lie-bracket controllability matrices have equal rank at every `(x, t)`. -/
theorem rank_lieControllabilityMatrix_eq_of_const_col_set {n m₁ m₂ : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B₁ : Matrix (Fin n) (Fin m₁) ℝ) (B₂ : Matrix (Fin n) (Fin m₂) ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ)
    (h₁₂ : ∀ q₁ : Fin m₁, (∃ q₂ : Fin m₂, (fun r ↦ B₁ r q₁) = fun r ↦ B₂ r q₂) ∨
      (fun r ↦ B₁ r q₁) = 0)
    (h₂₁ : ∀ q₂ : Fin m₂, (∃ q₁ : Fin m₁, (fun r ↦ B₂ r q₂) = fun r ↦ B₁ r q₁) ∨
      (fun r ↦ B₂ r q₂) = 0) :
    (lieControllabilityMatrix A (fun _ ↦ B₁) k x t).rank =
      (lieControllabilityMatrix A (fun _ ↦ B₂) k x t).rank := by
  have hrng : LinearMap.range (lieControllabilityMatrix A (fun _ ↦ B₁) k x t).mulVecLin =
      LinearMap.range (lieControllabilityMatrix A (fun _ ↦ B₂) k x t).mulVecLin :=
    le_antisymm
      (range_lieControllabilityMatrix_le_of_const_col_subset A B₁ B₂ k x t h₁₂)
      (range_lieControllabilityMatrix_le_of_const_col_subset A B₂ B₁ k x t h₂₁)
  rw [Matrix.rank, Matrix.rank, hrng]

/-- For any tuple of actuated nodes `v : Fin m → Fin n`, the driver-set controllability rank of
`Finset.univ.image v` equals the rank of `lieControllabilityMatrix` with `driverBasisMatrix v`. -/
theorem driverControllabilityRank_image_eq_rank_driverBasisMatrix {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (v : Fin m → Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    driverControllabilityRank A k (Finset.univ.image v) x t =
      (lieControllabilityMatrix A (fun _ ↦ driverBasisMatrix v) k x t).rank := by
  rw [driverControllabilityRank_def]
  refine rank_lieControllabilityMatrix_eq_of_const_col_set A
    (driverFullMatrix (Finset.univ.image v)) (driverBasisMatrix v) k x t ?_ ?_
  · intro q₁
    by_cases hq₁ : q₁ ∈ Finset.univ.image v
    · obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hq₁
      left; refine ⟨q₂, funext fun r ↦ ?_⟩
      by_cases hr : r = q₁
      · subst hr; simp [hq₁, hq₂]
      · have hr' : r ≠ v q₂ := hq₂ ▸ hr
        simp [hr, hr']
    · right; funext r
      by_cases hr : r = q₁
      · subst hr; simp [hq₁]
      · simp [hr]
  · intro q₂; left; refine ⟨v q₂, funext fun r ↦ ?_⟩
    have hv : v q₂ ∈ Finset.univ.image v := Finset.mem_image_of_mem v (Finset.mem_univ q₂)
    by_cases hr : r = v q₂
    · subst hr; simp [hv]
    · simp [hr]

/-- A tuple `v : Fin m → Fin n` yields a full-rank driver set `Finset.univ.image v` iff
`lieControllabilityMatrix A (fun _ ↦ driverBasisMatrix v) k x t` has rank `n`. -/
theorem isFullRankDriverSet_image_iff_rank_driverBasisMatrix {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (v : Fin m → Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    IsFullRankDriverSet A k (Finset.univ.image v) x t ↔
      (lieControllabilityMatrix A (fun _ ↦ driverBasisMatrix v) k x t).rank = n := by
  rw [isFullRankDriverSet_iff, driverControllabilityRank_image_eq_rank_driverBasisMatrix]

private lemma lieCtrlCol_zero_input {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) :
    ∀ (i : ℕ) (p : CtrlColIdx m i),
      lieCtrlCol A (fun _ ↦ (0 : Matrix (Fin n) (Fin m) ℝ)) k i p = 0
  | 0, _ => rfl
  | i + 1, Sum.inl p => by
    rw [lieCtrlCol_succ_inl, lieCtrlCol_zero_input A k i p]
    funext x t; exact lieDriftStep_zero A k x t
  | i + 1, Sum.inr (p, _) => by
    rw [lieCtrlCol_succ_inr, lieCtrlCol_zero_input A k i p]
    funext x t; exact inputBracketStep_zero _ x t

/-- When `0 < n`, every full-rank driver set is nonempty, so `0 < minDriverNodeCount A k x t`. -/
theorem minDriverNodeCount_pos {n : ℕ} (hn : 0 < n) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : 0 < minDriverNodeCount A k x t := by
  rw [minDriverNodeCount_def]
  have hne :
      {c : ℕ | ∃ D : Finset (Fin n), D.card = c ∧ IsFullRankDriverSet A k D x t}.Nonempty :=
    ⟨n, Finset.univ, by simp, isFullRankDriverSet_univ hn A k x t⟩
  by_contra hnpos
  have h0 :
      sInf {c : ℕ | ∃ D : Finset (Fin n), D.card = c ∧ IsFullRankDriverSet A k D x t} = 0 := by
    omega
  obtain ⟨D, hDcard, hDfull⟩ := Nat.sInf_mem hne
  rw [h0] at hDcard
  have hDempty : D = ∅ := Finset.card_eq_zero.mp hDcard
  rw [hDempty, isFullRankDriverSet_iff, driverControllabilityRank_def] at hDfull
  rw [driverFullMatrix_empty] at hDfull
  have hmat0 : lieControllabilityMatrix A (fun _ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) k x t = 0 := by
    ext r ⟨i, p⟩
    rw [lieControllabilityMatrix_apply, lieCtrlCol_zero_input]
    rfl
  rw [hmat0, Matrix.rank_zero] at hDfull
  omega

/-- One step of greedy driver-node selection maximizing `driverDeltaRank`. -/
noncomputable def greedyDriverNextNode {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (D : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : Option (Fin n) :=
  if driverControllabilityRank A k D x t < n then
    if h : (Finset.univ \ D).Nonempty then
      Option.some (Classical.choose
        (Finset.exists_max_image (Finset.univ \ D) (fun v ↦ driverDeltaRank A k D v x t) h))
    else Option.none
  else Option.none
/-- Whenever `greedyDriverNextNode A k D x t = some v`, `v ∉ D` maximizes `driverDeltaRank`. -/
theorem greedyDriverNextNode_maximizes {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D :
    Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) {v : Fin n} (hv : greedyDriverNextNode A k D x t =
    Option.some v) : v ∉ D ∧ ∀ w ∈ Finset.univ \ D, driverDeltaRank A k D w x t ≤ driverDeltaRank A
    k D v x t := by
  unfold greedyDriverNextNode at hv; split_ifs at hv with hlt hne; injection hv with hv'
  have hspec :=
    Classical.choose_spec (Finset.exists_max_image (Finset.univ \ D) (fun w ↦ driverDeltaRank A k D
      w x t) hne)
  rw [hv'] at hspec; exact ⟨(Finset.mem_sdiff.mp hspec.1).2, hspec.2⟩
/-- Single greedy driver-node update step `D ↦ D ∪ {v*}`. -/
noncomputable def greedyDriverStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset
    (Fin n)) (x : Fin n → ℝ) (t : ℝ) : Finset (Fin n) := match greedyDriverNextNode A k D x t with
  | Option.some v => insert v D
  | Option.none => D
/-- Iterated greedy driver-node selection starting from `D = ∅`. -/
noncomputable def greedyDriverSelection {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x :
    Fin n → ℝ) (t : ℝ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | steps + 1 => greedyDriverStep A k (greedyDriverSelection A k x t steps) x t
/-- Each greedy update step is monotone: `D ⊆ greedyDriverStep A k D x t`. -/
theorem subset_greedyDriverStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset
    (Fin n)) (x : Fin n → ℝ) (t : ℝ) : D ⊆ greedyDriverStep A k D x t := by
  unfold greedyDriverStep
  cases greedyDriverNextNode A k D x t with
  | none => exact Finset.Subset.refl D
  | some v => exact Finset.subset_insert v D
/-- Each greedy update step adds at most one node. -/
theorem card_greedyDriverStep_le {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (D : Finset
    (Fin n)) (x : Fin n → ℝ) (t : ℝ) : (greedyDriverStep A k D x t).card ≤ D.card + 1 := by
  unfold greedyDriverStep
  cases greedyDriverNextNode A k D x t with
  | none => exact Nat.le_succ D.card
  | some v => exact Finset.card_insert_le v D
/-- The greedy driver-node sequence `steps ↦ greedyDriverSelection A k x t steps` is monotone. -/
theorem greedyDriverSelection_mono {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n
    → ℝ) (t : ℝ) : Monotone (greedyDriverSelection A k x t) := monotone_nat_of_le_succ fun steps ↦
    subset_greedyDriverStep A k (greedyDriverSelection A k x t steps) x t
/-- After `steps` greedy iterations from `∅`, at most `steps` driver nodes have been selected. -/
theorem card_greedyDriverSelection_le {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x :
    Fin n → ℝ) (t : ℝ) (steps : ℕ) : (greedyDriverSelection A k x t steps).card ≤ steps := by
  induction steps with
  | zero => simp [greedyDriverSelection]
  | succ steps ih => exact (card_greedyDriverStep_le A k _ x t).trans (Nat.add_le_add_right ih 1)

private lemma greedyDriverSelection_card_eq_or_fullRank {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    ∀ steps : ℕ, steps ≤ n →
      (greedyDriverSelection A k x t steps).card = steps ∨
        IsFullRankDriverSet A k (greedyDriverSelection A k x t steps) x t
  | 0, _ => Or.inl rfl
  | steps + 1, hle => by
    rcases greedyDriverSelection_card_eq_or_fullRank A k x t steps (Nat.le_of_succ_le hle) with
      hcard | hfull
    · by_cases hr : driverControllabilityRank A k (greedyDriverSelection A k x t steps) x t < n
      · have hne : (Finset.univ \ greedyDriverSelection A k x t steps).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have huniv : greedyDriverSelection A k x t steps = Finset.univ :=
            Finset.eq_univ_of_forall fun v ↦
              by_contra fun hv ↦ absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
                (hemp ▸ Finset.notMem_empty v)
          have hcard_univ : (greedyDriverSelection A k x t steps).card = n := by
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          omega
        set v := Classical.choose
          (Finset.exists_max_image (Finset.univ \ greedyDriverSelection A k x t steps)
            (fun w ↦ driverDeltaRank A k (greedyDriverSelection A k x t steps) w x t) hne)
        have hv_mem : v ∈ Finset.univ \ greedyDriverSelection A k x t steps :=
          (Classical.choose_spec
            (Finset.exists_max_image (Finset.univ \ greedyDriverSelection A k x t steps)
              (fun w ↦ driverDeltaRank A k (greedyDriverSelection A k x t steps) w x t) hne)).1
        have hnext : greedyDriverNextNode A k (greedyDriverSelection A k x t steps) x t =
            Option.some v := by
          simp only [greedyDriverNextNode, hr, ↓reduceIte, hne, ↓reduceDIte, v]
        left
        change (greedyDriverStep A k (greedyDriverSelection A k x t steps) x t).card = steps + 1
        rw [greedyDriverStep, hnext, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv_mem).2,
          hcard]
      · have hfull' : IsFullRankDriverSet A k (greedyDriverSelection A k x t steps) x t :=
          le_antisymm (driverControllabilityRank_le A k _ x t) (Nat.not_lt.mp hr)
        have hnext : greedyDriverNextNode A k (greedyDriverSelection A k x t steps) x t =
            Option.none := by
          simp only [greedyDriverNextNode, hr, ↓reduceIte]
        right
        change IsFullRankDriverSet A k
          (greedyDriverStep A k (greedyDriverSelection A k x t steps) x t) x t
        rw [greedyDriverStep, hnext]
        exact hfull'
    · have hnext : greedyDriverNextNode A k (greedyDriverSelection A k x t steps) x t =
          Option.none := by
        have hr : ¬ driverControllabilityRank A k (greedyDriverSelection A k x t steps) x t < n :=
          by rw [hfull]; exact Nat.lt_irrefl n
        simp only [greedyDriverNextNode, hr, ↓reduceIte]
      right
      change IsFullRankDriverSet A k
        (greedyDriverStep A k (greedyDriverSelection A k x t steps) x t) x t
      rw [greedyDriverStep, hnext]
      exact hfull

/-- **Termination of Algorithm 1**: when `0 < n`, after `n` greedy iterations starting from `∅`,
`greedyDriverSelection A k x t n` achieves full controllability rank `n`. -/
theorem isFullRankDriverSet_greedyDriverSelection {n : ℕ} (hn : 0 < n)
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    IsFullRankDriverSet A k (greedyDriverSelection A k x t n) x t := by
  rcases greedyDriverSelection_card_eq_or_fullRank A k x t n le_rfl with hcard | hfull
  · have huniv : greedyDriverSelection A k x t n = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    rw [huniv]
    exact isFullRankDriverSet_univ hn A k x t
  · exact hfull

end Papers.arxiv_2408_12085
