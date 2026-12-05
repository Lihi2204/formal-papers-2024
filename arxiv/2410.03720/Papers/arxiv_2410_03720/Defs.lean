module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Optimization.CrossEntropy.Bernoulli
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Foundational QCQP, QP, Loss, and Hypergraph Carriers

This module formalizes the foundational optimization structures, hypergraph neighborhoods, star
expansion bridge, quadratic programming instances, benchmark families, and binary cross-entropy
loss from `arXiv:2410.03720v1` (`main.tex`) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».ObjectiveSense`, `Papers.«arxiv-2410.03720».QCQP`: quadratically
  constrained quadratic program instances (supporting finite or extended real bounds via
  `WithBot ℝ` / `WithTop ℝ`), evaluation forms, box/integrality/feasibility/optimality predicates,
  PSD convexity theorems, MIQCP/BQCP specializations, and benchmark families `qmkpQCQP` and
  `randQCP`.
- `Papers.«arxiv-2410.03720».QPInstance`: inequality-form quadratic program instances `(Q, c, A, b)`
  and feasibility-preserving canonical embedding `QPInstance.toQCQP`.
- `Papers.«arxiv-2410.03720».bceWithLogitsSample`, `Papers.«arxiv-2410.03720».bceWithLogitsLoss`:
  binary cross-entropy loss with logits built on `Real.sigmoid` and
  `Optimization.CrossEntropy.bernoulliCoordLogLik`, with nonnegativity guarantees.
- `Papers.«arxiv-2410.03720».incidenceMatrix`, `Papers.«arxiv-2410.03720».IsBipartiteHypergraph`,
  `Papers.«arxiv-2410.03720».interNeighborRel`, `Papers.«arxiv-2410.03720».hyperedgeNeighborhood`,
  `Papers.«arxiv-2410.03720».vertexNeighborhood`: hypergraph incidence matrices, bipartite
  hypergraphs, inter-neighbor neighborhoods, and the `Hypergraph.leviGraph` star-expansion bridge.

## Source correspondence

- Section 2.1 (`main.tex:103-115`, Eq. `\ref{eq:qp}`): `ObjectiveSense`, `QCQP`, `QCQP.evalObj`,
  `QCQP.evalCon`, `QCQP.IsSymmetric`, `QCQP.InBox`, `QCQP.HasFiniteBox`, `QCQP.lowerVal`,
  `QCQP.upperVal`, `QCQP.IsIntegralOn`, `QCQP.IsContFeasible`, `QCQP.IsFeasible`,
  `QCQP.contFeasibleSet`, `QCQP.feasibleSet`, `QCQP.IsBetterOrEqual`, `QCQP.IsOptimal`.
- Section 2.4 (`main.tex:157-176`, Definitions 1–3): `incidenceMatrix`, `IsBipartiteHypergraph`,
  `interNeighborRel`, `hyperedgeNeighborhood`, `vertexNeighborhood`,
  `leviGraph_adj_inl_inr_iff_mem_interNeighborRel`.
- Appendix A.1–A.2 (`main.tex:443-450`): `QCQP.IsPSDConvexQCQP`,
  `QCQP.convexOn_evalObj_of_posSemidef`, `QCQP.convex_contFeasibleSet_of_posSemidef`,
  `QCQP.IsMIQCP`, `QCQP.IsBQCP`, `QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP`.
- Appendix B.2 (`main.tex:612-632`): `QPInstance`, `QPInstance.evalObj`, `QPInstance.IsFeasible`,
  `QPInstance.toQCQP`, `QPInstance.isContFeasible_toQCQP_iff`, `QPInstance.isFeasible_toQCQP_iff`.
- Appendix C.1–C.2 (`main.tex:883-914`): `qmkpQCQP`, `qmkpBalancedRhs`, `randQCP`,
  `isFeasible_zero_qmkpQCQP_balanced`, `isFeasible_zero_randQCP`, `isFeasible_single_randQCP`.
- Appendix D.2 (`main.tex:970-981`, Eq. `\ref{eq:neural_network}`): `bceWithLogitsSample`,
  `bceWithLogitsLoss`, `bceWithLogitsSample_nonneg`.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix
open scoped Hypergraph

/-! ### Quadratically-constrained quadratic programs -/

/-- Optimization direction (`min` or `max`) of a quadratically-constrained quadratic program. -/
inductive ObjectiveSense : Type
  | min
  | max
  deriving DecidableEq, Repr

/-- Default `Inhabited` instance selecting minimization. -/
instance instInhabitedObjectiveSense : Inhabited ObjectiveSense := ⟨.min⟩

/-- Finite enumeration of `ObjectiveSense`. -/
instance instFintypeObjectiveSense : Fintype ObjectiveSense where
  elems := {.min, .max}
  complete s := by cases s <;> simp

/-- Quadratically-constrained quadratic program on `n` variables and `m` inequality constraints. -/
@[ext]
structure QCQP (n m : ℕ) : Type where
  /-- Optimization sense (`min` or `max`). -/
  sense : ObjectiveSense
  /-- Quadratic objective matrix. -/
  Q0 : Matrix (Fin n) (Fin n) ℝ
  /-- Linear objective vector. -/
  r0 : Fin n → ℝ
  /-- Quadratic constraint matrices. -/
  Q : Fin m → Matrix (Fin n) (Fin n) ℝ
  /-- Linear constraint vectors. -/
  r : Fin m → Fin n → ℝ
  /-- Constraint right-hand sides. -/
  b : Fin m → ℝ
  /-- Variable lower bounds (`⊥` represents `-∞`). -/
  l : Fin n → WithBot ℝ
  /-- Variable upper bounds (`⊤` represents `+∞`). -/
  u : Fin n → WithTop ℝ
  /-- Subset of integer-constrained variable indices. -/
  intVars : Finset (Fin n)

namespace QCQP

variable {n m : ℕ}

/-- Quadratic objective value `xᵀ Q⁰ x + (r⁰)ᵀ x`. -/
def evalObj (I : QCQP n m) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (I.Q0 *ᵥ x) + I.r0 ⬝ᵥ x

/-- Unapplied definitional unfolding of `QCQP.evalObj`. -/
theorem evalObj_def (I : QCQP n m) : I.evalObj = fun x ↦ x ⬝ᵥ (I.Q0 *ᵥ x) + I.r0 ⬝ᵥ x := by rfl

/-- Pointwise evaluation of `QCQP.evalObj`. -/
@[simp, grind =]
theorem evalObj_apply (I : QCQP n m) (x : Fin n → ℝ) :
    I.evalObj x = x ⬝ᵥ (I.Q0 *ᵥ x) + I.r0 ⬝ᵥ x := by rfl

/-- Left-hand side `xᵀ Qʲ x + (rʲ)ᵀ x` of the `j`-th quadratic constraint. -/
def evalCon (I : QCQP n m) (j : Fin m) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (I.Q j *ᵥ x) + I.r j ⬝ᵥ x

/-- Unapplied definitional unfolding of `QCQP.evalCon`. -/
theorem evalCon_def (I : QCQP n m) (j : Fin m) :
    I.evalCon j = fun x ↦ x ⬝ᵥ (I.Q j *ᵥ x) + I.r j ⬝ᵥ x := by rfl

/-- Pointwise evaluation of `QCQP.evalCon`. -/
@[simp, grind =]
theorem evalCon_apply (I : QCQP n m) (j : Fin m) (x : Fin n → ℝ) :
    I.evalCon j x = x ⬝ᵥ (I.Q j *ᵥ x) + I.r j ⬝ᵥ x := by rfl

/-- Symmetry of the objective matrix `Q⁰` and all constraint matrices `Qʲ`. -/
def IsSymmetric (I : QCQP n m) : Prop := I.Q0.IsSymm ∧ ∀ j, (I.Q j).IsSymm

/-- Definitional unfolding of `QCQP.IsSymmetric`. -/
theorem isSymmetric_def (I : QCQP n m) :
    I.IsSymmetric = (I.Q0.IsSymm ∧ ∀ j, (I.Q j).IsSymm) := by rfl

/-- Characterization of `QCQP.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff {I : QCQP n m} : I.IsSymmetric ↔ I.Q0.IsSymm ∧ ∀ j, (I.Q j).IsSymm := by
  rfl

/-- Coordinatewise box-bound predicate `lᵢ ≤ xᵢ ≤ uᵢ`. -/
def InBox (I : QCQP n m) (x : Fin n → ℝ) : Prop :=
  ∀ i, I.l i ≤ ((x i : ℝ) : WithBot ℝ) ∧ ((x i : ℝ) : WithTop ℝ) ≤ I.u i

/-- Definitional unfolding of `QCQP.InBox`. -/
theorem inBox_def (I : QCQP n m) (x : Fin n → ℝ) :
    I.InBox x = (∀ i, I.l i ≤ ((x i : ℝ) : WithBot ℝ) ∧ ((x i : ℝ) : WithTop ℝ) ≤ I.u i) := by
  rfl

/-- Characterization of `QCQP.InBox`. -/
@[simp, grind =]
theorem inBox_iff {I : QCQP n m} {x : Fin n → ℝ} :
    I.InBox x ↔ ∀ i, I.l i ≤ ((x i : ℝ) : WithBot ℝ) ∧ ((x i : ℝ) : WithTop ℝ) ≤ I.u i := by
  rfl

/-- Predicate asserting finite lower and upper variable bounds for every coordinate. -/
def HasFiniteBox (I : QCQP n m) : Prop := ∀ i, I.l i ≠ ⊥ ∧ I.u i ≠ ⊤

/-- Definitional unfolding of `QCQP.HasFiniteBox`. -/
theorem hasFiniteBox_def (I : QCQP n m) : I.HasFiniteBox = (∀ i, I.l i ≠ ⊥ ∧ I.u i ≠ ⊤) := by
  rfl

/-- Characterization of `QCQP.HasFiniteBox`. -/
@[simp, grind =]
theorem hasFiniteBox_iff {I : QCQP n m} : I.HasFiniteBox ↔ ∀ i, I.l i ≠ ⊥ ∧ I.u i ≠ ⊤ := by rfl

/-- Finite real lower bound extracted from `I.l i` (defaulting `⊥` to `0`). -/
def lowerVal (I : QCQP n m) (i : Fin n) : ℝ := (I.l i).unbotD 0

@[simp] theorem lowerVal_coe {I : QCQP n m} {i : Fin n} {a : ℝ}
    (h : I.l i = (a : WithBot ℝ)) : I.lowerVal i = a := by simp [lowerVal, h]
@[simp] theorem lowerVal_bot {I : QCQP n m} {i : Fin n} (h : I.l i = ⊥) :
    I.lowerVal i = 0 := by simp [lowerVal, h]

/-- Finite real upper bound extracted from `I.u i` (defaulting `⊤` to `0`). -/
def upperVal (I : QCQP n m) (i : Fin n) : ℝ := (I.u i).untopD 0

@[simp] theorem upperVal_coe {I : QCQP n m} {i : Fin n} {b : ℝ}
    (h : I.u i = (b : WithTop ℝ)) : I.upperVal i = b := by simp [upperVal, h]
@[simp] theorem upperVal_top {I : QCQP n m} {i : Fin n} (h : I.u i = ⊤) :
    I.upperVal i = 0 := by simp [upperVal, h]

/-- Characterization of `QCQP.InBox` via `lowerVal` and `upperVal` under `HasFiniteBox`. -/
theorem inBox_iff_lowerVal_upperVal {I : QCQP n m} (hfb : I.HasFiniteBox) {x : Fin n → ℝ} :
    I.InBox x ↔ ∀ i, I.lowerVal i ≤ x i ∧ x i ≤ I.upperVal i := by
  refine forall_congr' fun i ↦ ?_
  obtain ⟨hl, hu⟩ := hfb i
  induction hli : I.l i using WithBot.recBotCoe with
  | bot => exact absurd hli hl
  | coe a =>
    induction hui : I.u i using WithTop.recTopCoe with
    | top => exact absurd hui hu
    | coe b =>
      simp only [hli, hui, lowerVal, upperVal, WithBot.unbotD_coe, WithTop.untopD_coe,
        WithBot.coe_le_coe, WithTop.coe_le_coe]

/-- Integrality constraint `xᵢ ∈ ℤ` for all `i ∈ I.intVars`. -/
def IsIntegralOn (I : QCQP n m) (x : Fin n → ℝ) : Prop :=
  ∀ i ∈ I.intVars, ∃ z : ℤ, x i = (z : ℝ)

/-- Definitional unfolding of `QCQP.IsIntegralOn`. -/
theorem isIntegralOn_def (I : QCQP n m) (x : Fin n → ℝ) :
    I.IsIntegralOn x = (∀ i ∈ I.intVars, ∃ z : ℤ, x i = (z : ℝ)) := by rfl

/-- Characterization of `QCQP.IsIntegralOn`. -/
@[simp, grind =]
theorem isIntegralOn_iff {I : QCQP n m} {x : Fin n → ℝ} :
    I.IsIntegralOn x ↔ ∀ i ∈ I.intVars, ∃ z : ℤ, x i = (z : ℝ) := by rfl

/-- Continuous-relaxation feasibility: quadratic inequalities and box bounds. -/
def IsContFeasible (I : QCQP n m) (x : Fin n → ℝ) : Prop :=
  (∀ j, I.evalCon j x ≤ I.b j) ∧ I.InBox x

/-- Definitional unfolding of `QCQP.IsContFeasible`. -/
theorem isContFeasible_def (I : QCQP n m) (x : Fin n → ℝ) :
    I.IsContFeasible x = ((∀ j, I.evalCon j x ≤ I.b j) ∧ I.InBox x) := by rfl

/-- Characterization of `QCQP.IsContFeasible`. -/
@[simp, grind =]
theorem isContFeasible_iff {I : QCQP n m} {x : Fin n → ℝ} :
    I.IsContFeasible x ↔ (∀ j, I.evalCon j x ≤ I.b j) ∧ I.InBox x := by rfl

/-- Full QCQP feasibility combining continuous feasibility and integrality on `I.intVars`. -/
def IsFeasible (I : QCQP n m) (x : Fin n → ℝ) : Prop := I.IsContFeasible x ∧ I.IsIntegralOn x

/-- Definitional unfolding of `QCQP.IsFeasible`. -/
theorem isFeasible_def (I : QCQP n m) (x : Fin n → ℝ) :
    I.IsFeasible x = (I.IsContFeasible x ∧ I.IsIntegralOn x) := by rfl

/-- Characterization of `QCQP.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff {I : QCQP n m} {x : Fin n → ℝ} :
    I.IsFeasible x ↔ I.IsContFeasible x ∧ I.IsIntegralOn x := by rfl

/-- Continuous feasible region `{x | I.IsContFeasible x}`. -/
def contFeasibleSet (I : QCQP n m) : Set (Fin n → ℝ) := {x | I.IsContFeasible x}

/-- Definitional unfolding of `QCQP.contFeasibleSet`. -/
theorem contFeasibleSet_def (I : QCQP n m) : I.contFeasibleSet = {x | I.IsContFeasible x} := by rfl

/-- Membership in `QCQP.contFeasibleSet`. -/
@[simp, grind =]
theorem mem_contFeasibleSet_iff {I : QCQP n m} {x : Fin n → ℝ} :
    x ∈ I.contFeasibleSet ↔ I.IsContFeasible x := by rfl

/-- Full feasible region `{x | I.IsFeasible x}`. -/
def feasibleSet (I : QCQP n m) : Set (Fin n → ℝ) := {x | I.IsFeasible x}

/-- Definitional unfolding of `QCQP.feasibleSet`. -/
theorem feasibleSet_def (I : QCQP n m) : I.feasibleSet = {x | I.IsFeasible x} := by rfl

/-- Membership in `QCQP.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {I : QCQP n m} {x : Fin n → ℝ} :
    x ∈ I.feasibleSet ↔ I.IsFeasible x := by rfl

/-- Sense-aware objective comparison: `x` is at least as good as `y` under `I.sense`. -/
def IsBetterOrEqual (I : QCQP n m) (x y : Fin n → ℝ) : Prop :=
  match I.sense with
  | .min => I.evalObj x ≤ I.evalObj y
  | .max => I.evalObj y ≤ I.evalObj x

/-- Definitional unfolding of `QCQP.IsBetterOrEqual`. -/
theorem isBetterOrEqual_def (I : QCQP n m) (x y : Fin n → ℝ) :
    I.IsBetterOrEqual x y =
      match I.sense with
      | .min => I.evalObj x ≤ I.evalObj y
      | .max => I.evalObj y ≤ I.evalObj x := by rfl

/-- Characterization of `QCQP.IsBetterOrEqual` for minimization instances. -/
@[simp, grind =]
theorem isBetterOrEqual_of_min {I : QCQP n m} (h : I.sense = .min) {x y : Fin n → ℝ} :
    I.IsBetterOrEqual x y ↔ I.evalObj x ≤ I.evalObj y := by rw [isBetterOrEqual_def, h]

/-- Characterization of `QCQP.IsBetterOrEqual` for maximization instances. -/
@[simp, grind =]
theorem isBetterOrEqual_of_max {I : QCQP n m} (h : I.sense = .max) {x y : Fin n → ℝ} :
    I.IsBetterOrEqual x y ↔ I.evalObj y ≤ I.evalObj x := by rw [isBetterOrEqual_def, h]

/-- Global optimality of `x` over `I.IsFeasible` under `I.sense`. -/
def IsOptimal (I : QCQP n m) (x : Fin n → ℝ) : Prop :=
  I.IsFeasible x ∧ ∀ y, I.IsFeasible y → I.IsBetterOrEqual x y

/-- Definitional unfolding of `QCQP.IsOptimal`. -/
theorem isOptimal_def (I : QCQP n m) (x : Fin n → ℝ) :
    I.IsOptimal x = (I.IsFeasible x ∧ ∀ y, I.IsFeasible y → I.IsBetterOrEqual x y) := by rfl

/-- Characterization of `QCQP.IsOptimal`. -/
@[simp, grind =]
theorem isOptimal_iff {I : QCQP n m} {x : Fin n → ℝ} :
    I.IsOptimal x ↔ I.IsFeasible x ∧ ∀ y, I.IsFeasible y → I.IsBetterOrEqual x y := by rfl

/-- Positive-semidefinite continuous convex QCQP predicate (`min`, `intVars = ∅`, PSD matrices). -/
def IsPSDConvexQCQP (I : QCQP n m) : Prop :=
  I.sense = .min ∧ I.intVars = ∅ ∧ I.Q0.PosSemidef ∧ ∀ j, (I.Q j).PosSemidef

/-- Definitional unfolding of `QCQP.IsPSDConvexQCQP`. -/
theorem isPSDConvexQCQP_def (I : QCQP n m) :
    I.IsPSDConvexQCQP =
      (I.sense = .min ∧ I.intVars = ∅ ∧ I.Q0.PosSemidef ∧ ∀ j, (I.Q j).PosSemidef) := by rfl

/-- Characterization of `QCQP.IsPSDConvexQCQP`. -/
@[simp, grind =]
theorem isPSDConvexQCQP_iff {I : QCQP n m} :
    I.IsPSDConvexQCQP ↔
      I.sense = .min ∧ I.intVars = ∅ ∧ I.Q0.PosSemidef ∧ ∀ j, (I.Q j).PosSemidef := by rfl

private theorem convexOn_quad_add_linear {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (c : Fin n → ℝ) : ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ x ⬝ᵥ (M *ᵥ x) + c ⬝ᵥ x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff : 0 ≤ (x - y) ⬝ᵥ (M *ᵥ (x - y)) := by simpa using hM.dotProduct_mulVec_nonneg (x - y)
  have hnonneg : 0 ≤ a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := mul_nonneg (mul_nonneg ha hb) hdiff
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have hident :
      a • (x ⬝ᵥ (M *ᵥ x) + c ⬝ᵥ x) + b • (y ⬝ᵥ (M *ᵥ y) + c ⬝ᵥ y) -
        ((a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y)) + c ⬝ᵥ (a • x + b • y)) =
        a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, mulVec_sub, sub_dotProduct, dotProduct_sub, smul_eq_mul, hb_eq]
    ring
  linarith

/-- If `I.Q0` is positive semidefinite, then `I.evalObj` is convex on `ℝⁿ`. -/
theorem convexOn_evalObj_of_posSemidef {I : QCQP n m} (hQ0 : I.Q0.PosSemidef) :
    ConvexOn ℝ Set.univ I.evalObj :=
  convexOn_quad_add_linear hQ0 I.r0

/-- If `I.Q j` is positive semidefinite, then `I.evalCon j` is convex on `ℝⁿ`. -/
theorem convexOn_evalCon_of_posSemidef {I : QCQP n m} {j : Fin m} (hQj : (I.Q j).PosSemidef) :
    ConvexOn ℝ Set.univ (I.evalCon j) :=
  convexOn_quad_add_linear hQj (I.r j)

/-- If every constraint matrix `I.Q j` is positive semidefinite, `I.contFeasibleSet` is convex. -/
theorem convex_contFeasibleSet_of_posSemidef {I : QCQP n m} (hQ : ∀ j, (I.Q j).PosSemidef) :
    Convex ℝ I.contFeasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_contFeasibleSet_iff, isContFeasible_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hconv := (I.convexOn_evalCon_of_posSemidef (hQ j)).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconv
    have h1 := mul_le_mul_of_nonneg_left (hx.1 j) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 j) hb
    linarith [show a * I.b j + b * I.b j = I.b j by linear_combination I.b j * hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · induction hli : I.l i using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe lo =>
        have hxl : lo ≤ x i := WithBot.coe_le_coe.mp (by simpa [hli] using (hx.2 i).1)
        have hyl : lo ≤ y i := WithBot.coe_le_coe.mp (by simpa [hli] using (hy.2 i).1)
        exact WithBot.coe_le_coe.mpr
          (by nlinarith [show a * lo + b * lo = lo by linear_combination lo * hab])
    · induction hui : I.u i using WithTop.recTopCoe with
      | top => exact le_top
      | coe hi =>
        have hxu : x i ≤ hi := WithTop.coe_le_coe.mp (by simpa [hui] using (hx.2 i).2)
        have hyu : y i ≤ hi := WithTop.coe_le_coe.mp (by simpa [hui] using (hy.2 i).2)
        exact WithTop.coe_le_coe.mpr
          (by nlinarith [show a * hi + b * hi = hi by linear_combination hi * hab])

/-- Mixed-integer quadratically constrained program predicate (`intVars` nonempty). -/
def IsMIQCP (I : QCQP n m) : Prop := I.intVars.Nonempty

/-- Definitional unfolding of `QCQP.IsMIQCP`. -/
theorem isMIQCP_def (I : QCQP n m) : I.IsMIQCP = I.intVars.Nonempty := by rfl

/-- Characterization of `QCQP.IsMIQCP`. -/
@[simp, grind =]
theorem isMIQCP_iff {I : QCQP n m} : I.IsMIQCP ↔ I.intVars.Nonempty := by rfl

/-- Binary quadratically constrained program predicate (`intVars = univ`, `l = 0`, `u = 1`). -/
def IsBQCP (I : QCQP n m) : Prop :=
  I.intVars = Finset.univ ∧ I.l = (fun _ ↦ ((0 : ℝ) : WithBot ℝ)) ∧
    I.u = (fun _ ↦ ((1 : ℝ) : WithTop ℝ))

/-- Definitional unfolding of `QCQP.IsBQCP`. -/
theorem isBQCP_def (I : QCQP n m) :
    I.IsBQCP = (I.intVars = Finset.univ ∧ I.l = (fun _ ↦ ((0 : ℝ) : WithBot ℝ)) ∧
      I.u = (fun _ ↦ ((1 : ℝ) : WithTop ℝ))) := by
  rfl

/-- Characterization of `QCQP.IsBQCP`. -/
@[simp, grind =]
theorem isBQCP_iff {I : QCQP n m} :
    I.IsBQCP ↔ I.intVars = Finset.univ ∧ I.l = (fun _ ↦ ((0 : ℝ) : WithBot ℝ)) ∧
      I.u = (fun _ ↦ ((1 : ℝ) : WithTop ℝ)) := by
  rfl

/-- Every binary QCQP has finite `[0, 1]` variable bounds (`HasFiniteBox`). -/
theorem IsBQCP.hasFiniteBox {I : QCQP n m} (hB : I.IsBQCP) : I.HasFiniteBox := by
  intro i
  rw [hB.2.1, hB.2.2]
  exact ⟨WithBot.coe_ne_bot, WithTop.coe_ne_top⟩

theorem IsBQCP.lowerVal {I : QCQP n m} (hB : I.IsBQCP) (i : Fin n) :
    I.lowerVal i = 0 := lowerVal_coe (congrFun hB.2.1 i)

theorem IsBQCP.upperVal {I : QCQP n m} (hB : I.IsBQCP) (i : Fin n) :
    I.upperVal i = 1 := upperVal_coe (congrFun hB.2.2 i)

/-- For a BQCP, box bounds plus integrality are equivalent to `Optimization.IsBinaryVec`. -/
theorem inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP {I : QCQP n m} (hB : I.IsBQCP)
    {x : Fin n → ℝ} : I.InBox x ∧ I.IsIntegralOn x ↔ Optimization.IsBinaryVec x := by
  rcases hB with ⟨hint, hl, hu⟩
  rw [inBox_iff, isIntegralOn_iff, Optimization.isBinaryVec_iff, hint, hl, hu]
  constructor
  · rintro ⟨hbox, hzed⟩ i
    obtain ⟨h0, h1⟩ := hbox i
    obtain ⟨z, hz⟩ := hzed i (Finset.mem_univ i)
    have h0r : (0 : ℝ) ≤ (z : ℝ) := hz ▸ WithBot.coe_le_coe.mp h0
    have h1r : (z : ℝ) ≤ (1 : ℝ) := hz ▸ WithTop.coe_le_coe.mp h1
    have hz0 : 0 ≤ z := by exact_mod_cast h0r
    have hz1 : z ≤ 1 := by exact_mod_cast h1r
    have hbin : z = 0 ∨ z = 1 := by omega
    rw [Optimization.isBinary_iff, hz]
    rcases hbin with rfl | rfl <;> simp
  · intro hbin
    refine ⟨fun i ↦ ⟨WithBot.coe_le_coe.mpr ?_, WithTop.coe_le_coe.mpr ?_⟩, fun i _ ↦ ?_⟩
    · exact (hbin i).nonneg
    · exact (hbin i).le_one
    · rcases hbin i with hx0 | hx1
      · exact ⟨0, by simp [hx0]⟩
      · exact ⟨1, by simp [hx1]⟩

end QCQP

/-! ### Benchmark QCQP families and binary cross-entropy loss -/

/-- Quadratic Multiple Knapsack Problem (QMKP) formulated as a maximization BQCP. -/
def qmkpQCQP {n m : ℕ} (c : Fin n → ℝ) (q : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : QCQP n m :=
  ⟨.max, q, c, fun _ ↦ 0, a, b, fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ),
    Finset.univ⟩

/-- Definitional unfolding of `qmkpQCQP`. -/
theorem qmkpQCQP_def {n m : ℕ} (c : Fin n → ℝ) (q : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    qmkpQCQP c q a b = ⟨.max, q, c, fun _ ↦ 0, a, b,
      fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩ := by rfl

/-- Every `qmkpQCQP` instance is a BQCP. -/
theorem isBQCP_qmkpQCQP {n m : ℕ} (c : Fin n → ℝ) (q : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : (qmkpQCQP c q a b).IsBQCP := ⟨rfl, rfl, rfl⟩

/-- Balanced knapsack capacity right-hand side `bᵏ = (1 / 2) ∑ᵢ aᵏᵢ` for QMKP. -/
noncomputable def qmkpBalancedRhs {n m : ℕ} (a : Fin m → Fin n → ℝ) (k : Fin m) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, a k i

/-- Unapplied definitional unfolding of `qmkpBalancedRhs`. -/
theorem qmkpBalancedRhs_def {n m : ℕ} (a : Fin m → Fin n → ℝ) :
    qmkpBalancedRhs a = fun k ↦ (1 / 2 : ℝ) * ∑ i : Fin n, a k i := by rfl

/-- Pointwise evaluation of `qmkpBalancedRhs`. -/
@[simp, grind =]
theorem qmkpBalancedRhs_apply {n m : ℕ} (a : Fin m → Fin n → ℝ) (k : Fin m) :
    qmkpBalancedRhs a k = (1 / 2 : ℝ) * ∑ i : Fin n, a k i := by rfl

/-- The zero vector is feasible for `qmkpQCQP c q a (qmkpBalancedRhs a)` whenever `a ≥ 0`. -/
theorem isFeasible_zero_qmkpQCQP_balanced {n m : ℕ} (c : Fin n → ℝ)
    (q : Matrix (Fin n) (Fin n) ℝ) {a : Fin m → Fin n → ℝ} (ha : ∀ k i, 0 ≤ a k i) :
    (qmkpQCQP c q a (qmkpBalancedRhs a)).IsFeasible 0 := by
  have hbin := (QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP
    (isBQCP_qmkpQCQP c q a (qmkpBalancedRhs a))).mpr Optimization.isBinaryVec_zero
  refine ⟨⟨fun k ↦ ?_, hbin.1⟩, hbin.2⟩
  have hsum : 0 ≤ ∑ i : Fin n, a k i := Finset.sum_nonneg fun i _ ↦ ha k i
  simp only [QCQP.evalCon_apply, qmkpQCQP_def, mulVec_zero, dotProduct_zero, add_zero,
    qmkpBalancedRhs_apply]
  positivity

/-- Random Quadratically Constrained Program (RandQCP) over hyperedges `edges k ⊆ Fin n`. -/
def randQCP {n m : ℕ} (edges : Fin m → Finset (Fin n)) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (q : Fin m → Matrix (Fin n) (Fin n) ℝ) : QCQP n m :=
  ⟨.max, 0, c,
    fun k ↦ Matrix.of fun i j ↦ if i ∈ edges k ∧ j ∈ edges k ∧ i ≠ j then q k i j else 0,
    fun k i ↦ if i ∈ edges k then a k i else 0,
    fun k ↦ ((edges k).card : ℝ),
    fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩

/-- Definitional unfolding of `randQCP`. -/
theorem randQCP_def {n m : ℕ} (edges : Fin m → Finset (Fin n)) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (q : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    randQCP edges c a q =
      ⟨.max, 0, c,
        fun k ↦ Matrix.of fun i j ↦ if i ∈ edges k ∧ j ∈ edges k ∧ i ≠ j then q k i j else 0,
        fun k i ↦ if i ∈ edges k then a k i else 0,
        fun k ↦ ((edges k).card : ℝ),
        fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩ := by rfl

/-- Every `randQCP` instance is a BQCP. -/
theorem isBQCP_randQCP {n m : ℕ} (edges : Fin m → Finset (Fin n)) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (q : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (randQCP edges c a q).IsBQCP := ⟨rfl, rfl, rfl⟩

/-- Explicit hyperedge sum formula for the `k`-th constraint of `randQCP`. -/
theorem evalCon_randQCP {n m : ℕ} (edges : Fin m → Finset (Fin n)) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : Fin m)
    (x : Fin n → ℝ) :
    (randQCP edges c a q).evalCon k x =
      (∑ i ∈ edges k, a k i * x i) +
        ∑ i ∈ edges k, ∑ j ∈ (edges k).erase i, q k i j * x i * x j := by
  rw [QCQP.evalCon_apply, randQCP_def]
  have hlin : ((fun i ↦ if i ∈ edges k then a k i else 0) ⬝ᵥ x) = ∑ i ∈ edges k, a k i * x i := by
    simp [dotProduct]
  have hquad :
      (x ⬝ᵥ (Matrix.of (fun i j ↦
        if i ∈ edges k ∧ j ∈ edges k ∧ i ≠ j then q k i j else 0) *ᵥ x)) =
        ∑ i ∈ edges k, ∑ j ∈ (edges k).erase i, q k i j * x i * x j := by
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (edges k))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ ((edges k).erase i))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hji, hje⟩ := Finset.mem_erase.mp hj
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hi, hje, hji.symm⟩ hnot]
        ring
      · intro j _ hj
        have hnot : ¬ (i ∈ edges k ∧ j ∈ edges k ∧ i ≠ j) := fun ⟨_, hje, hij⟩ ↦
          hj (Finset.mem_erase.mpr ⟨hij.symm, hje⟩)
        simp [hnot]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  linarith

/-- The zero vector is unconditionally feasible for `randQCP`. -/
theorem isFeasible_zero_randQCP {n m : ℕ} (edges : Fin m → Finset (Fin n)) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (q : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (randQCP edges c a q).IsFeasible 0 := by
  have hbin := (QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP
    (isBQCP_randQCP edges c a q)).mpr Optimization.isBinaryVec_zero
  refine ⟨⟨fun k ↦ ?_, hbin.1⟩, hbin.2⟩
  rw [evalCon_randQCP, randQCP_def]
  simp

/-- Every single-vertex binary indicator `Pi.single i₀ 1` is feasible for `randQCP` whenever
`∀ k, a k i₀ ≤ 1`. -/
theorem isFeasible_single_randQCP {n m : ℕ} (edges : Fin m → Finset (Fin n)) (c : Fin n → ℝ)
    {a : Fin m → Fin n → ℝ} (q : Fin m → Matrix (Fin n) (Fin n) ℝ) (i₀ : Fin n)
    (ha : ∀ k, a k i₀ ≤ 1) : (randQCP edges c a q).IsFeasible (Pi.single i₀ 1) := by
  let e₀ : Fin n → ℝ := Pi.single i₀ 1
  have hbinVec : Optimization.IsBinaryVec e₀ := by
    rw [Optimization.isBinaryVec_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [e₀]
    · simp [e₀, Pi.single_eq_of_ne hi]
  have hbin := (QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP
    (isBQCP_randQCP edges c a q)).mpr hbinVec
  refine ⟨⟨fun k ↦ ?_, hbin.1⟩, hbin.2⟩
  change (randQCP edges c a q).evalCon k e₀ ≤ (randQCP edges c a q).b k
  rw [evalCon_randQCP, randQCP_def]
  have hquad0 :
      (∑ i ∈ edges k, ∑ j ∈ (edges k).erase i, q k i j * e₀ i * e₀ j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hi : i = i₀
    · subst hi; simp [e₀, Pi.single_eq_of_ne hji]
    · simp [e₀, Pi.single_eq_of_ne hi]
  rw [hquad0, add_zero]
  by_cases hi₀ : i₀ ∈ edges k
  · have hlin : (∑ i ∈ edges k, a k i * e₀ i) = a k i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [e₀]
      · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
      · intro hnot; exact absurd hi₀ hnot
    have hcard : (1 : ℝ) ≤ ((edges k).card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
    linarith [ha k]
  · have hlin : (∑ i ∈ edges k, a k i * e₀ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [e₀, Pi.single_eq_of_ne (show i ≠ i₀ from fun h ↦ hi₀ (h ▸ hi))]
    rw [hlin]
    positivity

/-- Per-sample binary cross-entropy loss with logits `- (y log σ(z) + (1 - y) log (1 - σ(z)))`
expressed via `Optimization.CrossEntropy.bernoulliCoordLogLik` and `Real.sigmoid`. -/
noncomputable def bceWithLogitsSample (y z : ℝ) : ℝ :=
  -Optimization.CrossEntropy.bernoulliCoordLogLik y (Real.sigmoid z)

/-- Unapplied definitional unfolding of `bceWithLogitsSample`. -/
theorem bceWithLogitsSample_def :
    bceWithLogitsSample = fun y z ↦
      -Optimization.CrossEntropy.bernoulliCoordLogLik y (Real.sigmoid z) := by rfl

/-- Pointwise evaluation of `bceWithLogitsSample`. -/
@[simp, grind =]
theorem bceWithLogitsSample_apply (y z : ℝ) :
    bceWithLogitsSample y z =
      -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z)) := by
  simp [bceWithLogitsSample, Optimization.CrossEntropy.bernoulliCoordLogLik_def]

/-- Nonnegativity of `bceWithLogitsSample y z` for every target `y ∈ [0, 1]`. -/
theorem bceWithLogitsSample_nonneg {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ bceWithLogitsSample y z := by
  obtain ⟨hy0, hy1⟩ := hy
  have hpos : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hlt : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  have ht1 : y * Real.log (Real.sigmoid z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hy0 (Real.log_nonpos hpos.le hlt.le)
  have ht2 : (1 - y) * Real.log (1 - Real.sigmoid z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  rw [bceWithLogitsSample_apply]
  linarith

/-- Dataset-mean binary cross-entropy loss with logits over `N` samples. -/
noncomputable def bceWithLogitsLoss {N : ℕ} (y z : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ s : Fin N, bceWithLogitsSample (y s) (z s)

/-- Unapplied definitional unfolding of `bceWithLogitsLoss`. -/
theorem bceWithLogitsLoss_def {N : ℕ} :
    bceWithLogitsLoss (N := N) =
      fun y z ↦ (1 / (N : ℝ)) * ∑ s : Fin N, bceWithLogitsSample (y s) (z s) := by rfl

/-- Pointwise evaluation of `bceWithLogitsLoss`. -/
@[simp, grind =]
theorem bceWithLogitsLoss_apply {N : ℕ} (y z : Fin N → ℝ) :
    bceWithLogitsLoss y z = (1 / (N : ℝ)) * ∑ s : Fin N, bceWithLogitsSample (y s) (z s) := by rfl

/-- Nonnegativity of `bceWithLogitsLoss` when all targets lie in `[0, 1]`. -/
theorem bceWithLogitsLoss_nonneg {N : ℕ} {y : Fin N → ℝ} (hy : ∀ s, y s ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin N → ℝ) : 0 ≤ bceWithLogitsLoss y z := by
  rw [bceWithLogitsLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ bceWithLogitsSample_nonneg (hy s) _)

/-! ### Hypergraph incidence, neighborhoods, and star expansion -/

section HypergraphBasics

variable {V : Type*}

/-- Binary `{0, 1}` vertex-hyperedge incidence matrix `H(v, e)` of a hypergraph `H`. -/
noncomputable def incidenceMatrix (H : Hypergraph V) : Matrix V E(H) ℝ :=
  fun v e ↦ (e : Set V).indicator 1 v

/-- Unapplied definitional unfolding of `incidenceMatrix`. -/
theorem incidenceMatrix_def (H : Hypergraph V) :
    incidenceMatrix H = fun v (e : E(H)) ↦ (e : Set V).indicator (1 : V → ℝ) v := by
  rfl

/-- Pointwise evaluation of `incidenceMatrix`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (H : Hypergraph V) (v : V) (e : E(H)) :
    incidenceMatrix H v e = (e : Set V).indicator 1 v := by rfl

/-- Every entry of `incidenceMatrix H` is binary (`Optimization.IsBinary`). -/
theorem isBinary_incidenceMatrix_apply (H : Hypergraph V) (v : V) (e : E(H)) :
    Optimization.IsBinary (incidenceMatrix H v e) := by
  by_cases hv : v ∈ (e : Set V) <;> simp [incidenceMatrix_apply, hv]

/-- Entry `(v, e)` of `incidenceMatrix H` equals `1` iff `v ∈ (e : Set V)`. -/
theorem incidenceMatrix_apply_eq_one_iff {H : Hypergraph V} {v : V} {e : E(H)} :
    incidenceMatrix H v e = 1 ↔ v ∈ (e : Set V) := by
  by_cases hv : v ∈ (e : Set V) <;> simp [incidenceMatrix_apply, hv]

/-- Bipartite hypergraph predicate on disjoint vertex parts `(V₁, V₂)` with `|e ∩ V₁| = 1` and
`e ∩ V₂ ≠ ∅` for every hyperedge `e ∈ E(H)`. -/
def IsBipartiteHypergraph (H : Hypergraph V) (V₁ V₂ : Set V) : Prop :=
  Disjoint V₁ V₂ ∧ V(H) = V₁ ∪ V₂ ∧ ∀ e ∈ E(H), (e ∩ V₁).ncard = 1 ∧ (e ∩ V₂).Nonempty

/-- Definitional unfolding of `IsBipartiteHypergraph`. -/
theorem isBipartiteHypergraph_def (H : Hypergraph V) (V₁ V₂ : Set V) :
    IsBipartiteHypergraph H V₁ V₂ =
      (Disjoint V₁ V₂ ∧ V(H) = V₁ ∪ V₂ ∧ ∀ e ∈ E(H), (e ∩ V₁).ncard = 1 ∧ (e ∩ V₂).Nonempty) := by
  rfl

/-- Characterization of `IsBipartiteHypergraph`. -/
@[simp, grind =]
theorem isBipartiteHypergraph_iff {H : Hypergraph V} {V₁ V₂ : Set V} :
    IsBipartiteHypergraph H V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V(H) = V₁ ∪ V₂ ∧ ∀ e ∈ E(H), (e ∩ V₁).ncard = 1 ∧ (e ∩ V₂).Nonempty := by
  rfl

/-- Inter-neighbor incidence relation `N = {(v, e) | e ∈ E(H) ∧ v ∈ e}` on a hypergraph `H`. -/
def interNeighborRel (H : Hypergraph V) : Set (V × Set V) := {p | p.2 ∈ E(H) ∧ p.1 ∈ p.2}

/-- Definitional unfolding of `interNeighborRel`. -/
theorem interNeighborRel_def (H : Hypergraph V) :
    interNeighborRel H = {p | p.2 ∈ E(H) ∧ p.1 ∈ p.2} := by rfl

/-- Membership in `interNeighborRel H`. -/
@[simp, grind =]
theorem mem_interNeighborRel_iff {H : Hypergraph V} {p : V × Set V} :
    p ∈ interNeighborRel H ↔ p.2 ∈ E(H) ∧ p.1 ∈ p.2 := by rfl

/-- Characterization of `interNeighborRel H` via `incidenceMatrix H v ⟨e, he⟩ = 1`. -/
theorem mem_interNeighborRel_iff_incidenceMatrix_eq_one {H : Hypergraph V} {v : V} {e : Set V}
    (he : e ∈ E(H)) : (v, e) ∈ interNeighborRel H ↔ incidenceMatrix H v ⟨e, he⟩ = 1 := by
  rw [mem_interNeighborRel_iff, incidenceMatrix_apply_eq_one_iff]
  exact and_iff_right he

/-- Hyperedge neighborhood `Nₑ(v) = {e ∈ E(H) | (v, e) ∈ interNeighborRel H}` of a vertex `v`. -/
def hyperedgeNeighborhood (H : Hypergraph V) (v : V) : Set (Set V) :=
  {e ∈ E(H) | (v, e) ∈ interNeighborRel H}

/-- Definitional unfolding of `hyperedgeNeighborhood`. -/
theorem hyperedgeNeighborhood_def (H : Hypergraph V) (v : V) :
    hyperedgeNeighborhood H v = {e ∈ E(H) | (v, e) ∈ interNeighborRel H} := by rfl

/-- Membership in `hyperedgeNeighborhood H v`. -/
@[simp, grind =]
theorem mem_hyperedgeNeighborhood_iff {H : Hypergraph V} {v : V} {e : Set V} :
    e ∈ hyperedgeNeighborhood H v ↔ e ∈ E(H) ∧ v ∈ e := by simp [hyperedgeNeighborhood_def]

/-- `hyperedgeNeighborhood H v` coincides with canonical `H.incEdges v`. -/
theorem hyperedgeNeighborhood_eq_incEdges (H : Hypergraph V) (v : V) :
    hyperedgeNeighborhood H v = H.incEdges v := by ext e; simp

/-- Vertex neighborhood `Nᵥ(e) = {v ∈ V(H) | (v, e) ∈ interNeighborRel H}` of a hyperedge `e`. -/
def vertexNeighborhood (H : Hypergraph V) (e : Set V) : Set V :=
  {v ∈ V(H) | (v, e) ∈ interNeighborRel H}

/-- Definitional unfolding of `vertexNeighborhood`. -/
theorem vertexNeighborhood_def (H : Hypergraph V) (e : Set V) :
    vertexNeighborhood H e = {v ∈ V(H) | (v, e) ∈ interNeighborRel H} := by rfl

/-- Membership in `vertexNeighborhood H e`. -/
@[simp, grind =]
theorem mem_vertexNeighborhood_iff {H : Hypergraph V} {e : Set V} {v : V} :
    v ∈ vertexNeighborhood H e ↔ e ∈ E(H) ∧ v ∈ e := by
  rw [vertexNeighborhood_def, Set.mem_ofPred_eq, mem_interNeighborRel_iff]
  exact ⟨fun h ↦ h.2, fun ⟨he, hv⟩ ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he hv, he, hv⟩⟩

/-- For every hyperedge `e ∈ E(H)`, its vertex neighborhood `vertexNeighborhood H e` equals `e`. -/
theorem vertexNeighborhood_eq_self {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    vertexNeighborhood H e = e := by ext v; simp [he]

/-- Star-expansion bridge: adjacency in `H.leviGraph` is given by `interNeighborRel H`. -/
theorem leviGraph_adj_inl_inr_iff_mem_interNeighborRel (H : Hypergraph V) (v : V(H)) (e : E(H)) :
    H.leviGraph.Adj (Sum.inl v) (Sum.inr e) ↔ ((v : V), (e : Set V)) ∈ interNeighborRel H := by
  simp [e.2]

end HypergraphBasics

/-! ### Inequality-form quadratic programs and QCQP embedding -/

/-- Inequality-form quadratic program instance `I = (Q, c, A, b)` minimizing
`(1 / 2) xᵀ Q x + cᵀ x` subject to `A x ≥ b` and `x ≥ 0`. -/
@[ext]
structure QPInstance (n m : ℕ) : Type where
  /-- Quadratic objective matrix. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Linear objective vector. -/
  c : Fin n → ℝ
  /-- Linear constraint matrix for `A x ≥ b`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Constraint right-hand side vector. -/
  b : Fin m → ℝ

namespace QPInstance

variable {n m : ℕ}

/-- Quadratic objective value `(1 / 2) xᵀ Q x + cᵀ x`. -/
noncomputable def evalObj (I : QPInstance n m) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (I.Q *ᵥ x)) + I.c ⬝ᵥ x

theorem evalObj_def (I : QPInstance n m) :
    I.evalObj = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (I.Q *ᵥ x)) + I.c ⬝ᵥ x := by rfl

@[simp, grind =]
theorem evalObj_apply (I : QPInstance n m) (x : Fin n → ℝ) :
    I.evalObj x = (1 / 2 : ℝ) * (x ⬝ᵥ (I.Q *ᵥ x)) + I.c ⬝ᵥ x := by rfl

/-- Primal feasibility `A x ≥ b` and `x ≥ 0` for `QPInstance`. -/
def IsFeasible (I : QPInstance n m) (x : Fin n → ℝ) : Prop :=
  (∀ k, I.b k ≤ (I.A *ᵥ x) k) ∧ ∀ i, 0 ≤ x i

theorem isFeasible_def (I : QPInstance n m) (x : Fin n → ℝ) :
    I.IsFeasible x = ((∀ k, I.b k ≤ (I.A *ᵥ x) k) ∧ ∀ i, 0 ≤ x i) := by rfl

@[simp, grind =]
theorem isFeasible_iff {I : QPInstance n m} {x : Fin n → ℝ} :
    I.IsFeasible x ↔ (∀ k, I.b k ≤ (I.A *ᵥ x) k) ∧ ∀ i, 0 ≤ x i := by rfl

/-- Canonical QCQP encoding of `I = (Q, c, A, b)` rewriting `A x ≥ b` as `(-A) x ≤ -b` with
`0 ≤ xᵢ` and `uᵢ = +∞` (`⊤`). -/
noncomputable def toQCQP (I : QPInstance n m) : QCQP n m :=
  ⟨.min, (1 / 2 : ℝ) • I.Q, I.c, fun _ ↦ 0, fun k i ↦ -I.A k i, -I.b,
    fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ (⊤ : WithTop ℝ), ∅⟩

theorem toQCQP_def (I : QPInstance n m) :
    I.toQCQP = ⟨.min, (1 / 2 : ℝ) • I.Q, I.c, fun _ ↦ 0, fun k i ↦ -I.A k i, -I.b,
      fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ (⊤ : WithTop ℝ), ∅⟩ := by
  rfl

@[simp, grind =] theorem toQCQP_sense (I : QPInstance n m) : I.toQCQP.sense = .min := by rfl
@[simp, grind =] theorem toQCQP_Q0 (I : QPInstance n m) : I.toQCQP.Q0 = (1 / 2 : ℝ) • I.Q := by rfl
@[simp, grind =] theorem toQCQP_r0 (I : QPInstance n m) : I.toQCQP.r0 = I.c := by rfl
@[simp, grind =] theorem toQCQP_Q (I : QPInstance n m) (k : Fin m) : I.toQCQP.Q k = 0 := by rfl
@[simp, grind =] theorem toQCQP_r (I : QPInstance n m) (k : Fin m) (i : Fin n) :
    I.toQCQP.r k i = -I.A k i := by rfl
@[simp, grind =] theorem toQCQP_b (I : QPInstance n m) (k : Fin m) :
    I.toQCQP.b k = -I.b k := by rfl
@[simp, grind =] theorem toQCQP_l (I : QPInstance n m) :
    I.toQCQP.l = fun _ ↦ ((0 : ℝ) : WithBot ℝ) := by rfl
@[simp, grind =] theorem toQCQP_u (I : QPInstance n m) :
    I.toQCQP.u = fun _ ↦ (⊤ : WithTop ℝ) := by rfl
@[simp, grind =] theorem toQCQP_intVars (I : QPInstance n m) : I.toQCQP.intVars = ∅ := by rfl

/-- Symmetry of `I.Q` transfers to `I.toQCQP.IsSymmetric`. -/
theorem isSymmetric_toQCQP {I : QPInstance n m} (hQ : I.Q.IsSymm) : I.toQCQP.IsSymmetric := by
  rw [QCQP.isSymmetric_iff]
  exact ⟨by ext i j; simp [hQ.apply i j], fun _ ↦ isSymm_zero⟩

/-- `I.toQCQP.evalObj` agrees identically with `I.evalObj`. -/
@[grind =]
theorem evalObj_toQCQP (I : QPInstance n m) (x : Fin n → ℝ) :
    I.toQCQP.evalObj x = I.evalObj x := by
  simp [QCQP.evalObj_apply, evalObj_apply, smul_mulVec, dotProduct_smul]

/-- The `k`-th inequality of `I.toQCQP` holds iff `I.b k ≤ (I.A *ᵥ x) k`. -/
theorem evalCon_toQCQP_le_iff (I : QPInstance n m) (k : Fin m) (x : Fin n → ℝ) :
    I.toQCQP.evalCon k x ≤ I.toQCQP.b k ↔ I.b k ≤ (I.A *ᵥ x) k := by
  have hlin : (I.toQCQP.r k ⬝ᵥ x) = -(I.A *ᵥ x) k := by simp [dotProduct, mulVec]
  rw [QCQP.evalCon_apply, toQCQP_Q, zero_mulVec, dotProduct_zero, zero_add, hlin, toQCQP_b,
    neg_le_neg_iff]

/-- Box constraints of `I.toQCQP` hold iff `∀ i, 0 ≤ x i`. -/
theorem inBox_toQCQP_iff (I : QPInstance n m) (x : Fin n → ℝ) :
    I.toQCQP.InBox x ↔ ∀ i, 0 ≤ x i := by
  rw [QCQP.inBox_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [toQCQP_l, toQCQP_u, WithBot.coe_le_coe, le_top, and_true]

/-- Continuous feasibility of `I.toQCQP` coincides identically with `I.IsFeasible`. -/
theorem isContFeasible_toQCQP_iff (I : QPInstance n m) (x : Fin n → ℝ) :
    I.toQCQP.IsContFeasible x ↔ I.IsFeasible x := by
  rw [QCQP.isContFeasible_iff, isFeasible_iff, inBox_toQCQP_iff]
  exact and_congr (forall_congr' fun k ↦ evalCon_toQCQP_le_iff I k x) Iff.rfl

/-- Full mixed-integer feasibility of `I.toQCQP` coincides identically with `I.IsFeasible`. -/
theorem isFeasible_toQCQP_iff (I : QPInstance n m) (x : Fin n → ℝ) :
    I.toQCQP.IsFeasible x ↔ I.IsFeasible x := by
  rw [QCQP.isFeasible_iff, isContFeasible_toQCQP_iff, QCQP.isIntegralOn_iff]
  simp

theorem lowerVal_toQCQP (I : QPInstance n m) (i : Fin n) :
    I.toQCQP.lowerVal i = 0 := QCQP.lowerVal_coe rfl

theorem upperVal_toQCQP (I : QPInstance n m) (i : Fin n) :
    I.toQCQP.upperVal i = 0 := QCQP.upperVal_top rfl

end QPInstance

end Papers.arxiv_2410_03720
