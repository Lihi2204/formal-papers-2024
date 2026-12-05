module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Matrix Completion Formulations and Nonsmooth Proximal Operators

This module formalizes the matrix completion formulations from Section I and the nonsmooth
proximal operator theory from Section II (Definitions 1–2 and Lemmas 1–3) of `arXiv:2403.10232v1`
under standard Lean axioms:

1. **Matrix completion formulations**: exact rank minimization (`IsRankCompletionMinimizer` via
   `Matrix.AgreesOnMask`), nuclear-norm minimization (`Matrix.IsNuclearCompletionMinimizer`), and
   bilinear matrix factorization completion loss and optimality (`mfCompletionLoss`,
   `IsMFCompletionMinimizer`).
2. **Proximal operators and Moreau–Yosida resolvent bridge**: scaled and real-valued proximal
   objectives (`proxScaledObjective`, `realProxObjective`), global proximal minimizer predicate
   (`IsProxOperatorPoint`), and `isProxOperatorPoint_iff_mem_moreauYosidaResolvent`.
3. **$\ell_1$ soft-thresholding**: coordinatewise Euclidean $\ell_1$ proximal map (`l1ProxVec`),
   piecewise branch evaluations, three-point strong-convexity gap, and unique global optimality.
4. **Singular value shrinkage and nuclear-norm proximal operator**: compact-SVD representations of
   `Matrix.singularValueThreshold` and unique global optimality for unit-step and $\mu$-scaled
   nuclear-norm proximal objectives.
5. **$\ell_\infty$-ball indicator and clamping proximal operator**: Euclidean $\ell_\infty$ norm
   (`linfNorm`), indicator regularizer (`linfBallIndicator`), repaired clamping proximal operator
   (`Optimization.projLinfBall`) with variational projection inequality and unique proximal
   optimality, and counterexample (`not_isProxOperatorPoint_linfBallProxLiteral`) refuting the
   un-barred literal branch formula printed in `arXiv:2403.10232v1`.

## Source correspondence

Read against `main.tex` (Sections I–II, lines 108–231):
- Section I:
  `IsRankCompletionMinimizer`, `Matrix.AgreesOnMask`, `Matrix.IsNuclearCompletionMinimizer`,
  `mfCompletionLoss`, `IsMFCompletionMinimizer`.
- Section II, Definition 1: `proxScaledObjective`,
  `realProxObjective`, `IsProxOperatorPoint`, `isProxOperatorPoint_iff_mem_moreauYosidaResolvent`.
- Section II, Lemma 1: `l1ProxVec`,
  `isMinOn_weightedL1_prox_iff_eq_l1ProxVec`, `isMinOn_weightedL1_scaled_prox_iff_eq_l1ProxVec`,
  `isProxOperatorPoint_weightedL1_iff`.
- Section II, Definition 2 & Lemma 2: `singularValueThreshold_eq_mul_diagonal_max_mul_transpose`,
  `singularValueThreshold_eq_of_compactSVD`, `isProxOperatorPoint_nuclearNorm_iff`.
- Section II, Lemma 3: `linfNorm`,
  `linfBallIndicator`, `Optimization.projLinfBall`, `isProxOperatorPoint_linfBallIndicator_iff`,
  `linfBallProxLiteral`, `not_isProxOperatorPoint_linfBallProxLiteral`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Matrix Optimization
open scoped Topology NNReal ENNReal Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Matrix Completion Problem Formulations -/

section CompletionFormulations

/-- A matrix `M` is an exact rank-minimization completion of `X` over `Ω ⊆ m × n` if `M` agrees
with `X` on `Ω` and has minimal rank among all matrices agreeing with `X` on `Ω`. -/
def IsRankCompletionMinimizer {m n : Type*} [Fintype n] (Ω : Set (m × n)) (X M : Matrix m n ℝ) :
    Prop :=
  Matrix.AgreesOnMask Ω M X ∧
    ∀ N : Matrix m n ℝ, Matrix.AgreesOnMask Ω N X → M.rank ≤ N.rank

/-- Definitional expansion of `IsRankCompletionMinimizer`. -/
theorem isRankCompletionMinimizer_def {m n : Type*} [Fintype n] (Ω : Set (m × n))
    (X M : Matrix m n ℝ) :
    IsRankCompletionMinimizer Ω X M = (Matrix.AgreesOnMask Ω M X ∧
      ∀ N : Matrix m n ℝ, Matrix.AgreesOnMask Ω N X → M.rank ≤ N.rank) := by rfl

/-- Simplification equivalence for `IsRankCompletionMinimizer`. -/
@[simp, grind =]
theorem isRankCompletionMinimizer_iff {m n : Type*} [Fintype n] {Ω : Set (m × n)}
    {X M : Matrix m n ℝ} :
    IsRankCompletionMinimizer Ω X M ↔ Matrix.AgreesOnMask Ω M X ∧
      ∀ N : Matrix m n ℝ, Matrix.AgreesOnMask Ω N X → M.rank ≤ N.rank := Iff.rfl

/-- If `X` has rank `0`, then `X` itself is a rank-minimization completion of `X` on `Ω`. -/
theorem isRankCompletionMinimizer_self_of_rank_eq_zero {m n : Type*} [Fintype n]
    (Ω : Set (m × n)) {X : Matrix m n ℝ} (hX : X.rank = 0) : IsRankCompletionMinimizer Ω X X :=
  ⟨Matrix.agreesOnMask_refl Ω X, fun N _ ↦ by rw [hX]; exact Nat.zero_le N.rank⟩

/-- If `X` vanishes on `Ω`, the zero matrix is a rank-minimization completion of `X`. -/
theorem isRankCompletionMinimizer_zero_of_eq_zero_on {m n : Type*} [Fintype n] {Ω : Set (m × n)}
    {X : Matrix m n ℝ} (hX : ∀ i j, (i, j) ∈ Ω → X i j = 0) : IsRankCompletionMinimizer Ω X 0 :=
  ⟨(Matrix.agreesOnMask_iff Ω 0 X).mpr fun i j hij ↦ (hX i j hij).symm, fun _ _ ↦ by simp⟩

/-- If `X` vanishes on `Ω`, the zero matrix is a nuclear-norm completion minimizer for `X`. -/
theorem isNuclearNormCompletionMinimizer_zero_of_eq_zero_on {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Ω : Set (m × n)} {X : Matrix m n ℝ} (hX : ∀ i j, (i, j) ∈ Ω → X i j = 0) :
    Matrix.IsNuclearCompletionMinimizer Ω X 0 := by
  rw [Matrix.isNuclearCompletionMinimizer_iff]
  refine ⟨(Matrix.agreesOnMask_iff Ω 0 X).mpr fun i j hij ↦ (hX i j hij).symm, fun N _ ↦ ?_⟩
  rw [nuclearNorm_zero]
  exact nuclearNorm_nonneg N

/-- The squared Frobenius matrix-factorization completion loss `∑ i, ∑ j, ((A * B - M) i j) ^ 2`. -/
def mfCompletionLoss {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, ((A * B - M) i j) ^ 2

/-- Definitional expansion of `mfCompletionLoss`. -/
theorem mfCompletionLoss_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (M : Matrix m n ℝ) :
    mfCompletionLoss A B M = ∑ i : m, ∑ j : n, ((A * B - M) i j) ^ 2 := by rfl

/-- Evaluation formula for `mfCompletionLoss`. -/
theorem mfCompletionLoss_apply {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (M : Matrix m n ℝ) :
    mfCompletionLoss A B M = ∑ i : m, ∑ j : n, ((A * B - M) i j) ^ 2 := by rfl

/-- The matrix-factorization completion loss is always nonnegative. -/
theorem mfCompletionLoss_nonneg {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (M : Matrix m n ℝ) : 0 ≤ mfCompletionLoss A B M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `mfCompletionLoss` vanishes when `M = A * B`. -/
@[simp, grind =]
theorem mfCompletionLoss_self {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) : mfCompletionLoss A B (A * B) = 0 := by
  simp [mfCompletionLoss_def]

open scoped Matrix.Norms.Frobenius in
/-- `mfCompletionLoss A B M` equals the squared Frobenius norm `‖A * B - M‖ ^ 2`. -/
theorem mfCompletionLoss_eq_norm_sq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (M : Matrix m n ℝ) :
    mfCompletionLoss A B M = ‖A * B - M‖ ^ 2 := by
  rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply, mfCompletionLoss_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq ((A * B - M) i j)

/-- A triple `(A, B, M)` is a global minimizer of the matrix-factorization completion problem for
`X` over `Ω` if `M` agrees with `X` on `Ω` and minimizes `mfCompletionLoss`. -/
def IsMFCompletionMinimizer {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (Ω : Set (m × n)) (X : Matrix m n ℝ) (A : Matrix m r ℝ) (B : Matrix r n ℝ)
    (M : Matrix m n ℝ) : Prop :=
  (∀ i j, (i, j) ∈ Ω → M i j = X i j) ∧
    ∀ (A' : Matrix m r ℝ) (B' : Matrix r n ℝ) (M' : Matrix m n ℝ),
      (∀ i j, (i, j) ∈ Ω → M' i j = X i j) → mfCompletionLoss A B M ≤ mfCompletionLoss A' B' M'

/-- Definitional expansion of `IsMFCompletionMinimizer`. -/
theorem isMFCompletionMinimizer_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (Ω : Set (m × n)) (X : Matrix m n ℝ) (A : Matrix m r ℝ) (B : Matrix r n ℝ)
    (M : Matrix m n ℝ) :
    IsMFCompletionMinimizer Ω X A B M = ((∀ i j, (i, j) ∈ Ω → M i j = X i j) ∧
      ∀ (A' : Matrix m r ℝ) (B' : Matrix r n ℝ) (M' : Matrix m n ℝ),
        (∀ i j, (i, j) ∈ Ω → M' i j = X i j) →
          mfCompletionLoss A B M ≤ mfCompletionLoss A' B' M') := by rfl

/-- Simplification equivalence for `IsMFCompletionMinimizer`. -/
@[simp, grind =]
theorem isMFCompletionMinimizer_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {Ω : Set (m × n)} {X : Matrix m n ℝ} {A : Matrix m r ℝ} {B : Matrix r n ℝ}
    {M : Matrix m n ℝ} :
    IsMFCompletionMinimizer Ω X A B M ↔ (∀ i j, (i, j) ∈ Ω → M i j = X i j) ∧
      ∀ (A' : Matrix m r ℝ) (B' : Matrix r n ℝ) (M' : Matrix m n ℝ),
        (∀ i j, (i, j) ∈ Ω → M' i j = X i j) →
          mfCompletionLoss A B M ≤ mfCompletionLoss A' B' M' := Iff.rfl

/-- Any exact factor pair `(A, B)` whose product `A * B` agrees with `X` on `Ω` yields a global
minimizer `(A, B, A * B)` of the matrix-factorization completion problem with zero loss. -/
theorem isMFCompletionMinimizer_of_mul_eq_on {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {Ω : Set (m × n)} {X : Matrix m n ℝ} {A : Matrix m r ℝ} {B : Matrix r n ℝ}
    (hAB : ∀ i j, (i, j) ∈ Ω → (A * B) i j = X i j) :
    IsMFCompletionMinimizer Ω X A B (A * B) :=
  ⟨hAB, fun A' B' M' _ ↦ by rw [mfCompletionLoss_self]; exact mfCompletionLoss_nonneg A' B' M'⟩

end CompletionFormulations

/-! ### 2. Proximal Operator and Moreau–Yosida Resolvent Bridge -/

section ProximalOperator

variable {E : Type*} [NormedAddCommGroup E]

/-- The scaled extended-real proximal objective
`y ↦ (α : EReal) * f y + ((1 / (2 * μ)) * ‖y - x‖ ^ 2 : EReal)` at center `x`. -/
noncomputable def proxScaledObjective (α μ : ℝ) (f : E → EReal) (x y : E) : EReal :=
  (α : EReal) * f y + (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal)

/-- Definitional expansion of `proxScaledObjective`. -/
theorem proxScaledObjective_def (α μ : ℝ) (f : E → EReal) (x y : E) :
    proxScaledObjective α μ f x y =
      (α : EReal) * f y + (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Evaluation formula for `proxScaledObjective`. -/
@[simp, grind =]
theorem proxScaledObjective_apply (α μ : ℝ) (f : E → EReal) (x y : E) :
    proxScaledObjective α μ f x y =
      (α : EReal) * f y + (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by rfl

/-- The real-valued proximal objective `y ↦ g y + (1 / (2 * μ)) * ‖y - x‖ ^ 2` at center `x`. -/
noncomputable def realProxObjective (μ : ℝ) (g : E → ℝ) (x y : E) : ℝ :=
  g y + (1 / (2 * μ)) * ‖y - x‖ ^ 2

/-- Definitional expansion of `realProxObjective`. -/
theorem realProxObjective_def (μ : ℝ) (g : E → ℝ) (x y : E) :
    realProxObjective μ g x y = g y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by rfl

/-- Evaluation formula for `realProxObjective`. -/
@[simp, grind =]
theorem realProxObjective_apply (μ : ℝ) (g : E → ℝ) (x y : E) :
    realProxObjective μ g x y = g y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by rfl

/-- A point `p : E` is a proximal operator evaluation point of `g : E → EReal` at center `x` with
step size `μ` if `p` globally minimizes `y ↦ g y + ((1 / (2 * μ)) * ‖y - x‖ ^ 2 : EReal)`. -/
def IsProxOperatorPoint (μ : ℝ) (g : E → EReal) (x p : E) : Prop :=
  IsMinOn (fun y ↦ g y + (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal)) Set.univ p

/-- Definitional expansion of `IsProxOperatorPoint`. -/
theorem isProxOperatorPoint_def (μ : ℝ) (g : E → EReal) (x p : E) :
    IsProxOperatorPoint μ g x p =
      IsMinOn (fun y ↦ g y + (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal)) Set.univ p := by rfl

/-- Simplification equivalence for `IsProxOperatorPoint`. -/
@[simp, grind =]
theorem isProxOperatorPoint_iff {μ : ℝ} {g : E → EReal} {x p : E} :
    IsProxOperatorPoint μ g x p ↔
      IsMinOn (fun y ↦ g y + (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal)) Set.univ p := Iff.rfl

/-- For `g : E → ℝ`, `IsProxOperatorPoint` of its `EReal` coercion is equivalent to global
minimization of `realProxObjective μ g x`. -/
theorem isProxOperatorPoint_coe_iff {μ : ℝ} {g : E → ℝ} {x p : E} :
    IsProxOperatorPoint μ (fun y ↦ (g y : EReal)) x p ↔
      IsMinOn (realProxObjective μ g x) Set.univ p := by
  rw [isProxOperatorPoint_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, realProxObjective_def,
    realProxObjective_def]

/-- For positive step size `0 < μ`, `IsProxOperatorPoint μ g x p` is equivalent to membership in
the Moreau–Yosida resolvent `TauCeti.moreauYosidaResolvent g (Real.toNNReal μ) x`. -/
theorem isProxOperatorPoint_iff_mem_moreauYosidaResolvent {μ : ℝ} (hμ : 0 < μ) (g : E → EReal)
    (x p : E) :
    IsProxOperatorPoint μ g x p ↔ p ∈ TauCeti.moreauYosidaResolvent g (Real.toNNReal μ) x := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  rw [isProxOperatorPoint_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  have hpen : ∀ z : E, (((1 / (2 * μ)) * ‖z - x‖ ^ 2 : ℝ) : EReal) =
      ((edist x z ^ 2 / (2 * ↑(Real.toNNReal μ)) : ℝ≥0∞) : EReal) := fun z ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, Real.coe_toNNReal μ hμ.le,
      dist_eq_norm, norm_sub_rev, one_div_mul_eq_div]
  rw [hpen p, hpen y]

private lemma ereal_mul_le_mul_iff_of_pos {α : ℝ} (hα : 0 < α) (u v : EReal) :
    (α : EReal) * u ≤ (α : EReal) * v ↔ u ≤ v := by
  have hα' : (0 : EReal) < (α : EReal) := EReal.coe_pos.mpr hα
  cases u using EReal.rec with
  | bot => simp [EReal.mul_bot_of_pos hα']
  | top =>
    cases v using EReal.rec with
    | bot => simp [EReal.mul_top_of_pos hα', EReal.mul_bot_of_pos hα']
    | coe s => simp [EReal.mul_top_of_pos hα', ← EReal.coe_mul]
    | top => simp [EReal.mul_top_of_pos hα']
  | coe r =>
    cases v using EReal.rec with
    | bot => simp [EReal.mul_bot_of_pos hα', ← EReal.coe_mul]
    | coe s => simp [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_le_mul_iff_of_pos_left hα]
    | top => simp [EReal.mul_top_of_pos hα']

/-- For `0 < α`, the scaled proximal objective `proxScaledObjective α μ f x` equals `(α : EReal)`
times the unscaled proximal objective with effective step size `α * μ` (Definition 1). -/
theorem proxScaledObjective_eq_mul {α μ : ℝ} (hα : 0 < α) (f : E → EReal) (x y : E) :
    proxScaledObjective α μ f x y =
      (α : EReal) * (f y + (((1 / (2 * (α * μ))) * ‖y - x‖ ^ 2 : ℝ) : EReal)) := by
  have hα' : (0 : EReal) < (α : EReal) := EReal.coe_pos.mpr hα
  cases hfy : f y using EReal.rec with
  | bot => simp [proxScaledObjective, hfy, EReal.mul_bot_of_pos hα', EReal.bot_add]
  | top =>
    simp only [proxScaledObjective, hfy, EReal.mul_top_of_pos hα', EReal.top_add_coe]
  | coe r =>
    simp only [proxScaledObjective, hfy, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp [hα_ne]

/-- **Definition 1**: for `0 < α`, global minimization of
`proxScaledObjective α μ f x` characterizes `IsProxOperatorPoint (α * μ) f x`. -/
theorem isMinOn_proxScaledObjective_iff {α μ : ℝ} (hα : 0 < α) (f : E → EReal) (x p : E) :
    IsMinOn (proxScaledObjective α μ f x) Set.univ p ↔ IsProxOperatorPoint (α * μ) f x p := by
  rw [isProxOperatorPoint_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [proxScaledObjective_eq_mul hα f x p, proxScaledObjective_eq_mul hα f x y,
    ereal_mul_le_mul_iff_of_pos hα]

end ProximalOperator

/-! ### 3. $\ell_1$ Soft-Thresholding Proximal Operator -/

section L1Prox

variable {ι : Type*}

/-- Coordinatewise soft-thresholding operator on `EuclideanSpace ℝ ι` representing the proximal
operator of the $\ell_1$ regularizer with threshold `α`. -/
noncomputable def l1ProxVec (α : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ Real.softThreshold α (x i))

/-- Definitional expansion of `l1ProxVec`. -/
theorem l1ProxVec_def (α : ℝ) (x : EuclideanSpace ℝ ι) :
    l1ProxVec α x = WithLp.toLp 2 (fun i ↦ Real.softThreshold α (x i)) := by rfl

/-- Coordinate evaluation of `l1ProxVec`. -/
@[simp, grind =]
theorem l1ProxVec_apply (α : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    l1ProxVec α x i = Real.softThreshold α (x i) := by rfl

/-- `l1ProxVec` agrees with `EuclideanSpace.softThreshold`. -/
theorem l1ProxVec_eq_softThreshold (α : ℝ) (x : EuclideanSpace ℝ ι) :
    l1ProxVec α x = EuclideanSpace.softThreshold α x := by rfl

/-- Upper active branch of `l1ProxVec`: for `0 ≤ α ≤ x i`, `l1ProxVec α x i = x i - α`. -/
theorem l1ProxVec_apply_of_ge {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ ι} {i : ι}
    (h : α ≤ x i) : l1ProxVec α x i = x i - α := by
  rw [l1ProxVec_apply]; exact Real.softThreshold_of_ge hα h

/-- Strict upper active branch of `l1ProxVec`: for `0 ≤ α` and `α < x i`,
`l1ProxVec α x i = x i - α`. -/
theorem l1ProxVec_apply_of_gt {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ ι} {i : ι}
    (h : α < x i) : l1ProxVec α x i = x i - α := l1ProxVec_apply_of_ge hα h.le

/-- Closed deadzone branch of `l1ProxVec`: whenever `|x i| ≤ α`, `l1ProxVec α x i = 0`. -/
theorem l1ProxVec_apply_of_abs_le {α : ℝ} {x : EuclideanSpace ℝ ι} {i : ι} (h : |x i| ≤ α) :
    l1ProxVec α x i = 0 := by rw [l1ProxVec_apply]; exact Real.softThreshold_of_abs_le h

/-- Strict deadzone branch of `l1ProxVec`: whenever `|x i| < α`, `l1ProxVec α x i = 0`. -/
theorem l1ProxVec_apply_of_abs_lt {α : ℝ} {x : EuclideanSpace ℝ ι} {i : ι} (h : |x i| < α) :
    l1ProxVec α x i = 0 := l1ProxVec_apply_of_abs_le h.le

/-- Lower active branch of `l1ProxVec`: for `0 ≤ α` and `x i ≤ -α`, `l1ProxVec α x i = x i + α`. -/
theorem l1ProxVec_apply_of_le_neg {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ ι} {i : ι}
    (h : x i ≤ -α) : l1ProxVec α x i = x i + α := by
  rw [l1ProxVec_apply]; exact Real.softThreshold_of_le_neg hα h

/-- Strict lower active branch of `l1ProxVec`: for `0 ≤ α` and `x i < -α`,
`l1ProxVec α x i = x i + α`. -/
theorem l1ProxVec_apply_of_lt_neg {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ ι} {i : ι}
    (h : x i < -α) : l1ProxVec α x i = x i + α := l1ProxVec_apply_of_le_neg hα h.le

variable [Fintype ι]

/-- Three-point strong-convexity inequality for `l1ProxVec` and `Optimization.weightedL1`. -/
theorem weightedL1_prox_gap_l1ProxVec {α : ℝ} (hα : 0 ≤ α) (x y : EuclideanSpace ℝ ι) :
    weightedL1 α (l1ProxVec α x) + (1 / 2) * ‖l1ProxVec α x - x‖ ^ 2 +
      (1 / 2) * ‖y - l1ProxVec α x‖ ^ 2 ≤ weightedL1 α y + (1 / 2) * ‖y - x‖ ^ 2 := by
  have hgap := EuclideanSpace.proximal_gap_softThreshold hα x y
  rw [← l1ProxVec_eq_softThreshold, ← weightedL1_def, ← weightedL1_def,
    norm_sub_rev x (l1ProxVec α x), norm_sub_rev x y] at hgap
  linarith

/-- Unique global optimality of `l1ProxVec α x` for the unit-step $\ell_1$ proximal objective
`y ↦ weightedL1 α y + (1 / 2) * ‖y - x‖ ^ 2` when `0 ≤ α`. -/
theorem isMinOn_weightedL1_prox_iff_eq_l1ProxVec {α : ℝ} (hα : 0 ≤ α) (x p : EuclideanSpace ℝ ι) :
    IsMinOn (fun y ↦ weightedL1 α y + (1 / 2) * ‖y - x‖ ^ 2) Set.univ p ↔ p = l1ProxVec α x := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (l1ProxVec α x)
    have hgap := weightedL1_prox_gap_l1ProxVec hα x p
    have hsq : ‖p - l1ProxVec α x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl y
    have hgap := weightedL1_prox_gap_l1ProxVec hα x y
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - l1ProxVec α x‖ ^ 2 := by positivity
    linarith

/-- Scaled three-point strong-convexity inequality for `l1ProxVec (μ * α) x` with `0 < μ` and
`0 ≤ α`. -/
theorem weightedL1_scaled_prox_gap_l1ProxVec {μ α : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (x y : EuclideanSpace ℝ ι) :
    weightedL1 α (l1ProxVec (μ * α) x) + (1 / (2 * μ)) * ‖l1ProxVec (μ * α) x - x‖ ^ 2 +
      (1 / (2 * μ)) * ‖y - l1ProxVec (μ * α) x‖ ^ 2 ≤
        weightedL1 α y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by
  have hgap := weightedL1_prox_gap_l1ProxVec (mul_nonneg hμ.le hα) x y
  have hscale : ∀ z : EuclideanSpace ℝ ι, weightedL1 (μ * α) z = μ * weightedL1 α z :=
    fun z ↦ by simp only [weightedL1_def, mul_assoc]
  rw [hscale, hscale] at hgap
  have hmul := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr hμ.le)
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have h1 : μ⁻¹ * (μ * weightedL1 α (l1ProxVec (μ * α) x) +
      1 / 2 * ‖l1ProxVec (μ * α) x - x‖ ^ 2 + 1 / 2 * ‖y - l1ProxVec (μ * α) x‖ ^ 2) =
      weightedL1 α (l1ProxVec (μ * α) x) + (1 / (2 * μ)) * ‖l1ProxVec (μ * α) x - x‖ ^ 2 +
        (1 / (2 * μ)) * ‖y - l1ProxVec (μ * α) x‖ ^ 2 := by field_simp [hμ_ne]
  have h2 : μ⁻¹ * (μ * weightedL1 α y + 1 / 2 * ‖y - x‖ ^ 2) =
      weightedL1 α y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by field_simp [hμ_ne]
  linarith

/-- Unique global optimality of `l1ProxVec (μ * α) x` for the $\mu$-scaled $\ell_1$ proximal
objective `y ↦ weightedL1 α y + (1 / (2 * μ)) * ‖y - x‖ ^ 2` when `0 < μ` and `0 ≤ α`. -/
theorem isMinOn_weightedL1_scaled_prox_iff_eq_l1ProxVec {μ α : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (x p : EuclideanSpace ℝ ι) :
    IsMinOn (fun y ↦ weightedL1 α y + (1 / (2 * μ)) * ‖y - x‖ ^ 2) Set.univ p ↔
      p = l1ProxVec (μ * α) x := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (l1ProxVec (μ * α) x)
    have hgap := weightedL1_scaled_prox_gap_l1ProxVec hμ hα x p
    have hpos : 0 < 1 / (2 * μ) := by positivity
    have hsq : ‖p - l1ProxVec (μ * α) x‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hpos
    have h0 : ‖p - l1ProxVec (μ * α) x‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl y
    have hgap := weightedL1_scaled_prox_gap_l1ProxVec hμ hα x y
    have hsq : 0 ≤ (1 / (2 * μ)) * ‖y - l1ProxVec (μ * α) x‖ ^ 2 := by positivity
    linarith

/-- Characterization of `IsProxOperatorPoint` for the extended-real coercion of `weightedL1 α`
when `0 < μ` and `0 ≤ α`. -/
theorem isProxOperatorPoint_weightedL1_iff {μ α : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (x p : EuclideanSpace ℝ ι) :
    IsProxOperatorPoint μ (fun y ↦ (weightedL1 α y : EReal)) x p ↔ p = l1ProxVec (μ * α) x := by
  rw [isProxOperatorPoint_coe_iff]
  exact isMinOn_weightedL1_scaled_prox_iff_eq_l1ProxVec hμ hα x p

end L1Prox

/-! ### 4. Singular Value Shrinkage and Nuclear-Norm Proximal Operator -/

section NuclearNormProx

/-- For any compact SVD `X = U * diagonal σ * Vᵀ` with orthonormal columns `Uᵀ * U = 1`,
`Vᵀ * V = 1`, nonnegative singular values `0 ≤ σ i`, and threshold `0 ≤ τ`, the singular value
shrinkage operator evaluates to `U * diagonal (fun i ↦ max (σ i - τ) 0) * Vᵀ`. -/
theorem singularValueThreshold_eq_mul_diagonal_max_mul_transpose
    {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {X : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hX : X = U * diagonal σ * Vᵀ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ X = U * diagonal (fun i ↦ max (σ i - τ) 0) * Vᵀ := by
  rw [singularValueThreshold_eq_of_svd hU hV hσ hX hτ, nonnegVecShrinkage_def]

/-- Compact-SVD representation of `Matrix.singularValueThreshold τ X` as
`D.U * diagonal (fun i ↦ max (D.s i - τ) 0) * D.Vᵀ` for `0 ≤ τ`. -/
theorem singularValueThreshold_eq_of_compactSVD {p q r : ℕ} {D : CompactSVD p q r}
    {X : Matrix (Fin p) (Fin q) ℝ} (h : D.IsCompactSVD X) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ X = D.U * diagonal (fun i ↦ max (D.s i - τ) 0) * D.Vᵀ := by
  rw [h.singularValueThreshold_eq hτ, nonnegVecShrinkage_def]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- Unique global optimality of `Matrix.singularValueThreshold β X` for the unit-step nuclear-norm
proximal objective `Y ↦ β * nuclearNorm Y + (1 / 2) * ‖Y - X‖ ^ 2` when `0 ≤ β`. -/
theorem isMinOn_nuclearNorm_prox_iff_eq_singularValueThreshold {β : ℝ} (hβ : 0 ≤ β)
    (X P : Matrix m n ℝ) :
    IsMinOn (fun Y : Matrix m n ℝ ↦ β * nuclearNorm Y + (1 / 2) * ‖Y - X‖ ^ 2) Set.univ P ↔
      P = singularValueThreshold β X := by
  rw [isMinOn_univ_iff]; exact isMin_nuclearProxObj_iff_eq_singularValueThreshold hβ X P

open scoped Matrix.Norms.Frobenius in
/-- Scaled three-point strong-convexity inequality for `Matrix.singularValueThreshold (μ * β) X`
with step size `0 < μ` and weight `0 ≤ β`. -/
theorem nuclearNorm_scaled_prox_gap_singularValueThreshold {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (X Y : Matrix m n ℝ) :
    β * nuclearNorm (singularValueThreshold (μ * β) X) +
      (1 / (2 * μ)) * ‖singularValueThreshold (μ * β) X - X‖ ^ 2 +
      (1 / (2 * μ)) * ‖Y - singularValueThreshold (μ * β) X‖ ^ 2 ≤
        β * nuclearNorm Y + (1 / (2 * μ)) * ‖Y - X‖ ^ 2 := by
  have hgap := nuclearProxObj_gap_singularValueThreshold (mul_nonneg hμ.le hβ) X Y
  simp only [nuclearProxObj_def] at hgap
  have hmul := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr hμ.le)
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have h1 : μ⁻¹ * (μ * β * nuclearNorm (singularValueThreshold (μ * β) X) +
      1 / 2 * ‖singularValueThreshold (μ * β) X - X‖ ^ 2 +
      1 / 2 * ‖Y - singularValueThreshold (μ * β) X‖ ^ 2) =
      β * nuclearNorm (singularValueThreshold (μ * β) X) +
        (1 / (2 * μ)) * ‖singularValueThreshold (μ * β) X - X‖ ^ 2 +
        (1 / (2 * μ)) * ‖Y - singularValueThreshold (μ * β) X‖ ^ 2 := by field_simp [hμ_ne]
  have h2 : μ⁻¹ * (μ * β * nuclearNorm Y + 1 / 2 * ‖Y - X‖ ^ 2) =
      β * nuclearNorm Y + (1 / (2 * μ)) * ‖Y - X‖ ^ 2 := by field_simp [hμ_ne]
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Unique global optimality of `Matrix.singularValueThreshold (μ * β) X` for the $\mu$-scaled
nuclear-norm proximal objective `Y ↦ β * nuclearNorm Y + (1 / (2 * μ)) * ‖Y - X‖ ^ 2` when
`0 < μ` and `0 ≤ β`. -/
theorem isMinOn_nuclearNorm_scaled_prox_iff_eq_singularValueThreshold {μ β : ℝ} (hμ : 0 < μ)
    (hβ : 0 ≤ β) (X P : Matrix m n ℝ) :
    IsMinOn (fun Y : Matrix m n ℝ ↦ β * nuclearNorm Y + (1 / (2 * μ)) * ‖Y - X‖ ^ 2) Set.univ P ↔
      P = singularValueThreshold (μ * β) X := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (singularValueThreshold (μ * β) X)
    have hgap := nuclearNorm_scaled_prox_gap_singularValueThreshold hμ hβ X P
    have hpos : 0 < 1 / (2 * μ) := by positivity
    have hsq : ‖P - singularValueThreshold (μ * β) X‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hpos
    have h0 : ‖P - singularValueThreshold (μ * β) X‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl Y
    have hgap := nuclearNorm_scaled_prox_gap_singularValueThreshold hμ hβ X Y
    have hsq : 0 ≤ (1 / (2 * μ)) * ‖Y - singularValueThreshold (μ * β) X‖ ^ 2 := by positivity
    linarith

open scoped Matrix.Norms.Frobenius in
/-- Characterization of `IsProxOperatorPoint` for the extended-real coercion of
`Y ↦ β * nuclearNorm Y` when `0 < μ` and `0 ≤ β`. -/
theorem isProxOperatorPoint_nuclearNorm_iff {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (X P : Matrix m n ℝ) :
    IsProxOperatorPoint μ (fun Y : Matrix m n ℝ ↦ ((β * nuclearNorm Y : ℝ) : EReal)) X P ↔
      P = singularValueThreshold (μ * β) X := by
  rw [isProxOperatorPoint_coe_iff]
  exact isMinOn_nuclearNorm_scaled_prox_iff_eq_singularValueThreshold hμ hβ X P

end NuclearNormProx

/-! ### 5. $\ell_\infty$-Ball Indicator Regularizer and Proximal Operator -/

section LinfBallProx

variable {ι : Type*}

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ ι`, defined as `‖WithLp.ofLp θ‖`. -/
noncomputable def linfNorm [Fintype ι] (θ : EuclideanSpace ℝ ι) : ℝ := ‖WithLp.ofLp θ‖

/-- Definitional expansion of `linfNorm`. -/
theorem linfNorm_def [Fintype ι] (θ : EuclideanSpace ℝ ι) : linfNorm θ = ‖WithLp.ofLp θ‖ := by rfl

/-- `linfNorm` is always nonnegative. -/
theorem linfNorm_nonneg [Fintype ι] (θ : EuclideanSpace ℝ ι) : 0 ≤ linfNorm θ := by
  rw [linfNorm_def]; exact norm_nonneg (WithLp.ofLp θ)

/-- Every coordinate magnitude `|θ i|` is bounded above by `linfNorm θ`. -/
theorem abs_apply_le_linfNorm [Fintype ι] (θ : EuclideanSpace ℝ ι) (i : ι) :
    |θ i| ≤ linfNorm θ := by
  simpa only [linfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp θ) i

/-- For `0 ≤ M`, `linfNorm θ ≤ M` holds if and only if `|θ i| ≤ M` for every coordinate `i : ι`. -/
theorem linfNorm_le_iff [Fintype ι] {M : ℝ} (hM : 0 ≤ M) {θ : EuclideanSpace ℝ ι} :
    linfNorm θ ≤ M ↔ ∀ i : ι, |θ i| ≤ M := by
  simpa only [linfNorm_def, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := WithLp.ofLp θ) hM)

/-- The extended-real indicator regularizer of the closed $\ell_\infty$ ball of radius `M`. -/
noncomputable def linfBallIndicator [Fintype ι] (M : ℝ) (θ : EuclideanSpace ℝ ι) : EReal :=
  if linfNorm θ ≤ M then 0 else ⊤

/-- Definitional expansion of `linfBallIndicator`. -/
theorem linfBallIndicator_def [Fintype ι] (M : ℝ) (θ : EuclideanSpace ℝ ι) :
    linfBallIndicator M θ = if linfNorm θ ≤ M then 0 else ⊤ := by rfl

/-- On the closed $\ell_\infty$ ball `linfNorm θ ≤ M`, `linfBallIndicator M θ = 0`. -/
@[simp, grind =]
theorem linfBallIndicator_of_le [Fintype ι] {M : ℝ} {θ : EuclideanSpace ℝ ι}
    (h : linfNorm θ ≤ M) : linfBallIndicator M θ = 0 := by
  rw [linfBallIndicator_def]; exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Outside the closed $\ell_\infty$ ball (`M < linfNorm θ`), `linfBallIndicator M θ = ⊤`. -/
@[simp, grind =]
theorem linfBallIndicator_of_gt [Fintype ι] {M : ℝ} {θ : EuclideanSpace ℝ ι}
    (h : M < linfNorm θ) : linfBallIndicator M θ = ⊤ := by
  rw [linfBallIndicator_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

/-- `linfBallIndicator` never takes the value `⊥`. -/
theorem linfBallIndicator_ne_bot [Fintype ι] (M : ℝ) (θ : EuclideanSpace ℝ ι) :
    linfBallIndicator M θ ≠ ⊥ := by rw [linfBallIndicator_def]; split_ifs <;> simp

/-- `linfBallIndicator M` coincides with `VariationalAnalysis.charIndicator` of the closed
$\ell_\infty$ ball `{θ | linfNorm θ ≤ M}`. -/
theorem linfBallIndicator_eq_charIndicator [Fintype ι] (M : ℝ) (θ : EuclideanSpace ℝ ι) :
    linfBallIndicator M θ =
      VariationalAnalysis.charIndicator {y : EuclideanSpace ℝ ι | linfNorm y ≤ M} θ := by
  by_cases h : linfNorm θ ≤ M
  · rw [linfBallIndicator_of_le h, VariationalAnalysis.charIndicator_of_mem h]
  · rw [linfBallIndicator_of_gt (not_le.mp h), VariationalAnalysis.charIndicator_of_notMem h]

/-- Interior/boundary branch of `Optimization.projLinfBall`: whenever `|θ i| ≤ M`,
`Optimization.projLinfBall M θ i = θ i`. -/
theorem projLinfBall_apply_of_abs_le {M : ℝ} {θ : EuclideanSpace ℝ ι} {i : ι} (h : |θ i| ≤ M) :
    Optimization.projLinfBall M θ i = θ i := by
  obtain ⟨hlow, hhigh⟩ := abs_le.mp h
  have happly : Optimization.projLinfBall M θ i = max (-M) (min M (θ i)) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) θ i
  rw [happly, min_eq_right hhigh, max_eq_right hlow]

/-- Exterior branch of `Optimization.projLinfBall`: whenever `0 ≤ M` and `M < |θ i|`,
`Optimization.projLinfBall M θ i = M * Real.sign (θ i)`. -/
theorem projLinfBall_apply_of_abs_gt {M : ℝ} (hM : 0 ≤ M) {θ : EuclideanSpace ℝ ι} {i : ι}
    (h : M < |θ i|) : Optimization.projLinfBall M θ i = M * Real.sign (θ i) := by
  have happly : Optimization.projLinfBall M θ i = max (-M) (min M (θ i)) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) θ i
  rw [happly]
  rcases lt_abs.mp h with hpos | hneg
  · have hθ_pos : 0 < θ i := by linarith
    rw [min_eq_left hpos.le, max_eq_right (by linarith), Real.sign_of_pos hθ_pos, mul_one]
  · have hθ_lt : θ i < -M := by linarith
    have hθ_neg : θ i < 0 := by linarith
    rw [min_eq_right (by linarith), max_eq_left hθ_lt.le, Real.sign_of_neg hθ_neg, mul_neg_one]

/-- Every coordinate of `Optimization.projLinfBall M θ` has absolute value at most `M` when
`0 ≤ M`. -/
theorem abs_projLinfBall_apply_le {M : ℝ} (hM : 0 ≤ M) (θ : EuclideanSpace ℝ ι) (i : ι) :
    |Optimization.projLinfBall M θ i| ≤ M := by
  have happly : Optimization.projLinfBall M θ i = max (-M) (min M (θ i)) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) θ i
  rw [happly, abs_le]
  exact ⟨le_max_left (-M) (min M (θ i)), max_le (by linarith) (min_le_left M (θ i))⟩

/-- `Optimization.projLinfBall M θ` lies in the closed $\ell_\infty$ ball of radius `M` when
`0 ≤ M`. -/
theorem linfNorm_projLinfBall_le [Fintype ι] {M : ℝ} (hM : 0 ≤ M) (θ : EuclideanSpace ℝ ι) :
    linfNorm (Optimization.projLinfBall M θ) ≤ M :=
  (linfNorm_le_iff hM).mpr (abs_projLinfBall_apply_le hM θ)

/-- Evaluating `linfBallIndicator M` at `Optimization.projLinfBall M θ` gives `0` when
`0 ≤ M`. -/
@[simp, grind =]
theorem linfBallIndicator_projLinfBall [Fintype ι] {M : ℝ} (hM : 0 ≤ M)
    (θ : EuclideanSpace ℝ ι) : linfBallIndicator M (Optimization.projLinfBall M θ) = 0 :=
  linfBallIndicator_of_le (linfNorm_projLinfBall_le hM θ)

/-- Coordinatewise variational inequality for clamping onto `[-M, M]`. -/
theorem mul_sub_projLinfBall_apply_nonpos {M : ℝ} (hM : 0 ≤ M)
    (θ y : EuclideanSpace ℝ ι) (i : ι) (hy : |y i| ≤ M) :
    (θ i - Optimization.projLinfBall M θ i) * (y i - Optimization.projLinfBall M θ i) ≤ 0 := by
  obtain ⟨hy_low, hy_high⟩ := abs_le.mp hy
  have happly : Optimization.projLinfBall M θ i = max (-M) (min M (θ i)) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) θ i
  rcases le_or_gt |θ i| M with hθ | hθ
  · rw [projLinfBall_apply_of_abs_le hθ, sub_self, zero_mul]
  · rcases lt_abs.mp hθ with hpos | hneg
    · have hu : Optimization.projLinfBall M θ i = M := by
        rw [happly, min_eq_left hpos.le, max_eq_right (by linarith)]
      rw [hu]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · have hlt : θ i < -M := by linarith
      have hu : Optimization.projLinfBall M θ i = -M := by
        rw [happly, min_eq_right (by linarith), max_eq_left hlt.le]
      rw [hu]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Variational projection inequality for `Optimization.projLinfBall` on the closed
$\ell_\infty$ ball. -/
theorem inner_sub_projLinfBall_nonpos [Fintype ι] {M : ℝ} (hM : 0 ≤ M)
    (θ : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : linfNorm y ≤ M) :
    ⟪θ - Optimization.projLinfBall M θ, y - Optimization.projLinfBall M θ⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
  rw [mul_comm]
  exact mul_sub_projLinfBall_apply_nonpos hM θ y i ((linfNorm_le_iff hM).mp hy i)

/-- Three-point squared Euclidean distance inequality for `Optimization.projLinfBall`. -/
theorem norm_projLinfBall_sub_sq_add_norm_sub_sq_le [Fintype ι] {M : ℝ} (hM : 0 ≤ M)
    (θ : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : linfNorm y ≤ M) :
    ‖Optimization.projLinfBall M θ - θ‖ ^ 2 + ‖y - Optimization.projLinfBall M θ‖ ^ 2 ≤
      ‖y - θ‖ ^ 2 := by
  set u := Optimization.projLinfBall M θ
  have hdecomp : y - θ = (y - u) - (θ - u) := by abel
  have hsq : ‖y - θ‖ ^ 2 = ‖y - u‖ ^ 2 - 2 * ⟪y - u, θ - u⟫_ℝ + ‖θ - u‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real]
  rw [real_inner_comm (θ - u) (y - u), norm_sub_rev θ u] at hsq
  have hinner := inner_sub_projLinfBall_nonpos hM θ hy
  linarith

/-- Unique global proximal optimality of `Optimization.projLinfBall M θ` for
`linfBallIndicator M` with step size `0 < μ` and radius `0 ≤ M`. -/
theorem isProxOperatorPoint_linfBallIndicator_iff [Fintype ι] {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (θ u : EuclideanSpace ℝ ι) :
    IsProxOperatorPoint μ (linfBallIndicator M) θ u ↔ u = Optimization.projLinfBall M θ := by
  rw [isProxOperatorPoint_iff, isMinOn_univ_iff]
  have hcoeff_pos : 0 < 1 / (2 * μ) := by positivity
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (Optimization.projLinfBall M θ)
    rw [linfBallIndicator_projLinfBall hM θ, zero_add] at hle
    have hu_le : linfNorm u ≤ M := by
      by_contra hgt; rw [not_le] at hgt
      rw [linfBallIndicator_of_gt hgt, EReal.top_add_coe] at hle
      exact absurd hle (not_le.mpr (EReal.coe_lt_top _))
    rw [linfBallIndicator_of_le hu_le, zero_add, EReal.coe_le_coe_iff] at hle
    have hnorm_le : ‖u - θ‖ ^ 2 ≤ ‖Optimization.projLinfBall M θ - θ‖ ^ 2 :=
      le_of_mul_le_mul_left hle hcoeff_pos
    have h3 := norm_projLinfBall_sub_sq_add_norm_sub_sq_le hM θ hu_le
    have h0 : ‖u - Optimization.projLinfBall M θ‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl y
    rw [linfBallIndicator_projLinfBall hM θ, zero_add]
    by_cases hy : linfNorm y ≤ M
    · rw [linfBallIndicator_of_le hy, zero_add, EReal.coe_le_coe_iff]
      have h3 := norm_projLinfBall_sub_sq_add_norm_sub_sq_le hM θ hy
      have hsq : 0 ≤ ‖y - Optimization.projLinfBall M θ‖ ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_left (by linarith) hcoeff_pos.le
    · rw [not_le] at hy; rw [linfBallIndicator_of_gt hy, EReal.top_add_coe]; exact le_top

/-- The literal un-barred coordinatewise formula printed in the source paper for the
$\ell_\infty$-ball proximal operator (`if θ i ≤ M then θ i else M * Real.sign (θ i)`). -/
noncomputable def linfBallProxLiteral (M : ℝ) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if θ i ≤ M then θ i else M * Real.sign (θ i))

/-- Definitional expansion of `linfBallProxLiteral`. -/
theorem linfBallProxLiteral_def (M : ℝ) (θ : EuclideanSpace ℝ ι) :
    linfBallProxLiteral M θ =
      WithLp.toLp 2 (fun i ↦ if θ i ≤ M then θ i else M * Real.sign (θ i)) := by rfl

/-- Coordinate evaluation of `linfBallProxLiteral`. -/
@[simp, grind =]
theorem linfBallProxLiteral_apply (M : ℝ) (θ : EuclideanSpace ℝ ι) (i : ι) :
    linfBallProxLiteral M θ i = if θ i ≤ M then θ i else M * Real.sign (θ i) := by rfl

/-- Counterexample refuting `linfBallProxLiteral`: for `ι = Fin 1`, `M = 1`, `μ = 1`, and
`θ = (-2)`, `linfBallProxLiteral 1 θ` leaves `-2` unclamped and fails proximal optimality. -/
theorem not_isProxOperatorPoint_linfBallProxLiteral :
    let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))
    let u : EuclideanSpace ℝ (Fin 1) := linfBallProxLiteral 1 θ
    u 0 = -2 ∧ 1 < linfNorm u ∧ linfBallIndicator 1 u = ⊤ ∧
      ¬ IsProxOperatorPoint 1 (linfBallIndicator 1) θ u := by
  intro θ u
  have hu0 : u 0 = -2 := by simp only [u, linfBallProxLiteral_apply, θ]; norm_num
  have hnorm : 1 < linfNorm u := by
    have hle := abs_apply_le_linfNorm u 0; rw [hu0] at hle; norm_num at hle; linarith
  have hind : linfBallIndicator 1 u = ⊤ := linfBallIndicator_of_gt hnorm
  refine ⟨hu0, hnorm, hind, fun hprox ↦ ?_⟩
  have heq := (isProxOperatorPoint_linfBallIndicator_iff
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) θ u).mp hprox
  have hclamp : Optimization.projLinfBall 1 θ 0 = -1 := by
    have happly : Optimization.projLinfBall 1 θ 0 = max (-1 : ℝ) (min 1 (θ 0)) :=
      Optimization.projBox_apply (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) θ 0
    have hθ0 : θ 0 = -2 := rfl
    rw [happly, hθ0]; norm_num
  have hcon := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  linarith

end LinfBallProx

end Papers.arxiv_2403_10232
