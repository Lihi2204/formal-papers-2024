module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linxin Yang, Bingheng Li, Tian Ding,
   Jianghua Wu, Akang Wang, Yuyi Wang, Jiliang Tang, Ruoyu Sun, Xiaodong Luo, "An Efficient
   Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling", arXiv:2412.01051,
   https://arxiv.org/abs/2412.01051. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for PDQP, PDQP-Net, and KKT-Informed Unsupervised Learning

Core problem carriers, ReLU-based extended-box projections, primal-dual unrolled network
architectures, and Karush–Kuhn–Tucker (KKT) residual and loss definitions for `arXiv:2412.01051v1`
(*An Efficient Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling*,
`iclr2025_conference.tex`, `PDQP.tex`, `PDQP-Net.tex`), proved under standard Lean axioms.

## Main declarations

- Convex QP data and bridges: `QPInstance`, `QPInstance.mkStandardBoxQP`, `QPInstance.mkEqQP`,
  `QPInstance.IsWellFormed`, `QPInstance.IsConvex`, `QPInstance.extLower`, `QPInstance.extUpper`,
  `QPInstance.dualExtLower`, `QPInstance.dualExtUpper`, `QPInstance.isExtendedBox_extBounds`,
  `QPInstance.isExtendedBox_dualExtBounds`, `QPInstance.InPrimalBox`,
  `QPInstance.SatisfiesLinearConstraints`, `QPInstance.IsPrimalFeasible`,
  `QPInstance.IsDualVarFeasible`, `QPInstance.primalObj`, `QPInstance.IsPrimalOptimal`,
  `QPInstance.saddleLagrangian`, `QPInstance.augmentedLagrangian`.
- ReLU projections: `boolInd`, `reluLowerScalar`, `reluUpperScalar`, `reluBoxScalar`,
  `literalReluBoxScalar`, `reluDualScalar`, `QPInstance.reluLowerProj`,
  `QPInstance.reluUpperProj`, `QPInstance.reluBoxProj`, `QPInstance.literalReluBoxProj`,
  `QPInstance.reluDualProj`, `QPInstance.reluBoxProjMat`, `QPInstance.reluDualProjMat`.
- PDQP and PDQP-Net dynamics: `PDQPStepSchedule`, `PDQPState`, `pdqpMidpoint`, `pdqpStep`,
  `pdqpIterFrom`, `pdqpIter`, `PDQPNetLayerParams`, `PDQPNet`, `PDQPNetState`,
  `pdqpNetLayerStep`, `PDQPNet.embedPrimal`, `PDQPNet.embedDual`, `PDQPNet.decodePrimal`,
  `PDQPNet.decodeDual`, `PDQPNet.stateSeqFrom`, `PDQPNet.stateSeq`, `PDQPNet.predict`,
  `PDQPNet.neuronCount`, `PDQPNet.paramCount`.
- KKT conditions and unsupervised loss: `QPInstance.IsKKTPoint`, `QPInstance.primalGrad`,
  `QPInstance.reducedCostViol`, `QPInstance.reducedCost`, `QPInstance.canonicalLam`,
  `QPInstance.canonicalMu`, `QPInstance.reducedCostContrib`, `QPInstance.boundsViol`,
  `QPInstance.constraintsViol`, `QPInstance.literalConstraintsViol`, `QPInstance.dualVarViol`,
  `QPInstance.surrogateDualObj`, `QPInstance.primalDualGap`, `QPInstance.primalRes`,
  `QPInstance.dualRes`, `QPInstance.relPrimalRes`, `QPInstance.relDualRes`,
  `QPInstance.relPrimalDualGap`, `QPInstance.unsupervisedKKTLoss`.

## Source correspondence

From `{iclr2025_conference.tex,PDQP.tex,PDQP-Net.tex}`:
- `\label{prob:qp}`, Appendix F & H: `QPInstance`..`augmentedLagrangian`.
- Section 3.1 & Appendix F:
  `boolInd`..`reluDualProjMat`.
- Algorithm 1 & Algorithm 2:
  `PDQPStepSchedule`..`PDQPNet.paramCount`.
- Section 3.3, Appendix C, G, & H: `QPInstance.IsKKTPoint`..`unsupervisedKKTLoss`.
-/

public section

namespace Papers.arxiv_2412_01051

open Matrix
open scoped BigOperators

/-! ### 1. Convex QP Instance and Extended-Box Bridges -/

/-- Quadratic program instance $\mathcal{M} = (Q, A, b, c, l, u, \mathcal{I}_l, \mathcal{I}_u,
\mathcal{I}_y)$ with $n$ primal variables and $m$ linear constraints. -/
@[ext]
structure QPInstance (n m : ℕ) where
  /-- Quadratic objective matrix $Q \in \mathbb{R}^{n \times n}$. -/ Q : Matrix (Fin n) (Fin n) ℝ
  /-- Linear constraint matrix $A \in \mathbb{R}^{m \times n}$. -/ A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side constraint vector $b \in \mathbb{R}^m$. -/ b : EuclideanSpace ℝ (Fin m)
  /-- Linear objective coefficient vector $c \in \mathbb{R}^n$. -/ c : EuclideanSpace ℝ (Fin n)
  /-- Primal coordinate lower bound values $l \in \mathbb{R}^n$. -/ l : Fin n → ℝ
  /-- Primal coordinate upper bound values $u \in \mathbb{R}^n$. -/ u : Fin n → ℝ
  /-- Binary mask $\mathcal{I}_l$ for active finite lower bounds. -/ hasLower : Fin n → Bool
  /-- Binary mask $\mathcal{I}_u$ for active finite upper bounds. -/ hasUpper : Fin n → Bool
  /-- Mask $\mathcal{I}_y$ (`true`: $Ax \ge b$, `false`: $Ax = b$). -/ isIneq : Fin m → Bool

namespace QPInstance

section Constructors
variable {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (l u : Fin n → ℝ)

/-- Standard box-and-inequality QP instance with finite bounds $l \le x \le u$ and $Ax \ge b$. -/
def mkStandardBoxQP : QPInstance n m :=
  ⟨Q, A, b, c, l, u, fun _ ↦ true, fun _ ↦ true, fun _ ↦ true⟩
theorem mkStandardBoxQP_def : mkStandardBoxQP Q A b c l u =
    ⟨Q, A, b, c, l, u, fun _ ↦ true, fun _ ↦ true, fun _ ↦ true⟩ := by rfl
@[simp, grind =] lemma mkStandardBoxQP_Q : (mkStandardBoxQP Q A b c l u).Q = Q := by rfl
@[simp, grind =] lemma mkStandardBoxQP_A : (mkStandardBoxQP Q A b c l u).A = A := by rfl
@[simp, grind =] lemma mkStandardBoxQP_b : (mkStandardBoxQP Q A b c l u).b = b := by rfl
@[simp, grind =] lemma mkStandardBoxQP_c : (mkStandardBoxQP Q A b c l u).c = c := by rfl
@[simp, grind =] lemma mkStandardBoxQP_l : (mkStandardBoxQP Q A b c l u).l = l := by rfl
@[simp, grind =] lemma mkStandardBoxQP_u : (mkStandardBoxQP Q A b c l u).u = u := by rfl
@[simp, grind =] lemma mkStandardBoxQP_hasLower (i : Fin n) :
    (mkStandardBoxQP Q A b c l u).hasLower i = true := by rfl
@[simp, grind =] lemma mkStandardBoxQP_hasUpper (i : Fin n) :
    (mkStandardBoxQP Q A b c l u).hasUpper i = true := by rfl
@[simp, grind =] lemma mkStandardBoxQP_isIneq (j : Fin m) :
    (mkStandardBoxQP Q A b c l u).isIneq j = true := by rfl

/-- Equality-constrained QP instance with unbounded primal variables and $Ax = b$. -/
def mkEqQP : QPInstance n m := ⟨Q, A, b, c, 0, 0, fun _ ↦ false, fun _ ↦ false, fun _ ↦ false⟩
theorem mkEqQP_def : mkEqQP Q A b c =
    ⟨Q, A, b, c, 0, 0, fun _ ↦ false, fun _ ↦ false, fun _ ↦ false⟩ := by rfl
@[simp, grind =] lemma mkEqQP_Q : (mkEqQP Q A b c).Q = Q := by rfl
@[simp, grind =] lemma mkEqQP_A : (mkEqQP Q A b c).A = A := by rfl
@[simp, grind =] lemma mkEqQP_b : (mkEqQP Q A b c).b = b := by rfl
@[simp, grind =] lemma mkEqQP_c : (mkEqQP Q A b c).c = c := by rfl
@[simp, grind =] lemma mkEqQP_l : (mkEqQP Q A b c).l = 0 := by rfl
@[simp, grind =] lemma mkEqQP_u : (mkEqQP Q A b c).u = 0 := by rfl
@[simp, grind =] lemma mkEqQP_hasLower (i : Fin n) : (mkEqQP Q A b c).hasLower i = false := by rfl
@[simp, grind =] lemma mkEqQP_hasUpper (i : Fin n) : (mkEqQP Q A b c).hasUpper i = false := by rfl
@[simp, grind =] lemma mkEqQP_isIneq (j : Fin m) : (mkEqQP Q A b c).isIneq j = false := by rfl
end Constructors

section ExtendedBoundsAndFeasibility
variable {n m : ℕ}

/-- Coordinate bound consistency: $l_i \le u_i$ whenever coordinate $i$ has both finite bounds. -/
def IsWellFormed (M : QPInstance n m) : Prop :=
  ∀ i, M.hasLower i = true → M.hasUpper i = true → M.l i ≤ M.u i
theorem isWellFormed_def (M : QPInstance n m) :
    M.IsWellFormed = (∀ i, M.hasLower i = true → M.hasUpper i = true → M.l i ≤ M.u i) := by rfl
@[simp, grind =] theorem isWellFormed_iff {M : QPInstance n m} :
    M.IsWellFormed ↔ ∀ i, M.hasLower i = true → M.hasUpper i = true → M.l i ≤ M.u i := by rfl

/-- Convexity of a `QPInstance`: positive semidefinite Hessian $Q$ and consistent bounds. -/
def IsConvex (M : QPInstance n m) : Prop := M.Q.PosSemidef ∧ M.IsWellFormed
theorem isConvex_def (M : QPInstance n m) :
    M.IsConvex = (M.Q.PosSemidef ∧ M.IsWellFormed) := by rfl
@[simp, grind =] theorem isConvex_iff {M : QPInstance n m} :
    M.IsConvex ↔ M.Q.PosSemidef ∧ M.IsWellFormed := by rfl
/-- Positive semidefiniteness of $Q$ for a convex QP instance. -/
theorem IsConvex.posSemidef {M : QPInstance n m} (h : M.IsConvex) : M.Q.PosSemidef := h.1
/-- Bound consistency of a convex QP instance. -/
theorem IsConvex.isWellFormed {M : QPInstance n m} (h : M.IsConvex) : M.IsWellFormed := h.2
/-- Symmetry of $Q$ for a convex QP instance. -/
theorem IsConvex.isSymm {M : QPInstance n m} (h : M.IsConvex) : M.Q.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun h.1.isHermitian.eq i) j

/-- Extended-real primal lower bound vector mapping inactive lower bounds to $-\infty$. -/
noncomputable def extLower (M : QPInstance n m) (i : Fin n) : EReal :=
  if M.hasLower i then (M.l i : EReal) else ⊥
theorem extLower_def (M : QPInstance n m) :
    M.extLower = fun i ↦ if M.hasLower i then (M.l i : EReal) else ⊥ := by rfl
@[simp, grind =] theorem extLower_apply (M : QPInstance n m) (i : Fin n) :
    M.extLower i = if M.hasLower i then (M.l i : EReal) else ⊥ := by rfl

/-- Extended-real primal upper bound vector mapping inactive upper bounds to $+\infty$. -/
noncomputable def extUpper (M : QPInstance n m) (i : Fin n) : EReal :=
  if M.hasUpper i then (M.u i : EReal) else ⊤
theorem extUpper_def (M : QPInstance n m) :
    M.extUpper = fun i ↦ if M.hasUpper i then (M.u i : EReal) else ⊤ := by rfl
@[simp, grind =] theorem extUpper_apply (M : QPInstance n m) (i : Fin n) :
    M.extUpper i = if M.hasUpper i then (M.u i : EReal) else ⊤ := by rfl

/-- Extended-real dual lower bound vector ($0$ on inequality rows, $-\infty$ on equality rows). -/
noncomputable def dualExtLower (M : QPInstance n m) (j : Fin m) : EReal :=
  if M.isIneq j then (0 : EReal) else ⊥
theorem dualExtLower_def (M : QPInstance n m) :
    M.dualExtLower = fun j ↦ if M.isIneq j then (0 : EReal) else ⊥ := by rfl
@[simp, grind =] theorem dualExtLower_apply (M : QPInstance n m) (j : Fin m) :
    M.dualExtLower j = if M.isIneq j then (0 : EReal) else ⊥ := by rfl

/-- Extended-real dual upper bound vector ($+\infty$ on every constraint row). -/
noncomputable def dualExtUpper (_M : QPInstance n m) (_j : Fin m) : EReal := ⊤
theorem dualExtUpper_def (M : QPInstance n m) : M.dualExtUpper = fun _ ↦ ⊤ := by rfl
@[simp, grind =] theorem dualExtUpper_apply (M : QPInstance n m) (j : Fin m) :
    M.dualExtUpper j = ⊤ := by rfl

/-- Well-formed primal bounds induce a valid `BoxProjection.IsExtendedBox`. -/
theorem isExtendedBox_extBounds {M : QPInstance n m} (h : M.IsWellFormed) :
    BoxProjection.IsExtendedBox M.extLower M.extUpper := by
  intro i; rw [extLower_apply, extUpper_apply]
  cases hbL : M.hasLower i <;> cases hbU : M.hasUpper i
  · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
  · exact ⟨bot_le, bot_ne_top, EReal.coe_ne_bot _⟩
  · exact ⟨le_top, EReal.coe_ne_top _, top_ne_bot⟩
  · exact ⟨EReal.coe_le_coe_iff.mpr (h i hbL hbU), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- `BoxProjection.IsExtendedBox M.extLower M.extUpper` is equivalent to `M.IsWellFormed`. -/
theorem isExtendedBox_extBounds_iff {M : QPInstance n m} :
    BoxProjection.IsExtendedBox M.extLower M.extUpper ↔ M.IsWellFormed := by
  refine ⟨fun h i hbL hbU ↦ ?_, isExtendedBox_extBounds⟩
  have hi := (h i).1; rw [extLower_apply, extUpper_apply, hbL, hbU] at hi
  simpa [EReal.coe_le_coe_iff] using hi

/-- The dual extended bounds always form a valid `BoxProjection.IsExtendedBox`. -/
theorem isExtendedBox_dualExtBounds (M : QPInstance n m) :
    BoxProjection.IsExtendedBox M.dualExtLower M.dualExtUpper := by
  intro j; rw [dualExtLower_apply, dualExtUpper_apply]
  cases M.isIneq j
  · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
  · exact ⟨le_top, EReal.coe_ne_top (0 : ℝ), top_ne_bot⟩

/-- Membership of a primal vector $x$ in the active coordinate box of `M`. -/
def InPrimalBox (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, M.hasLower i = true → M.l i ≤ x i) ∧ (∀ i, M.hasUpper i = true → x i ≤ M.u i)
theorem inPrimalBox_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) :
    M.InPrimalBox x = ((∀ i, M.hasLower i = true → M.l i ≤ x i) ∧
      (∀ i, M.hasUpper i = true → x i ≤ M.u i)) := by rfl
@[simp, grind =] theorem inPrimalBox_iff {M : QPInstance n m} {x : EuclideanSpace ℝ (Fin n)} :
    M.InPrimalBox x ↔ (∀ i, M.hasLower i = true → M.l i ≤ x i) ∧
      (∀ i, M.hasUpper i = true → x i ≤ M.u i) := by rfl

/-- `M.InPrimalBox x` coincides with `x ∈ BoxProjection.extendedBox M.extLower M.extUpper`. -/
theorem inPrimalBox_iff_mem_extendedBox {M : QPInstance n m} {x : EuclideanSpace ℝ (Fin n)} :
    M.InPrimalBox x ↔ x ∈ BoxProjection.extendedBox M.extLower M.extUpper := by
  rw [inPrimalBox_iff, BoxProjection.mem_extendedBox_iff]
  refine ⟨fun ⟨hL, hU⟩ i ↦ ?_, fun hx ↦ ⟨fun i hb ↦ ?_, fun i hb ↦ ?_⟩⟩
  · rw [BoxProjection.mem_extendedScalarInterval_iff, extLower_apply, extUpper_apply]
    exact ⟨by cases hb : M.hasLower i <;> simp [EReal.coe_le_coe_iff, hL i, hb],
      by cases hb : M.hasUpper i <;> simp [EReal.coe_le_coe_iff, hU i, hb]⟩
  · have h := (hx i).1; rw [extLower_apply] at h; simpa [hb, EReal.coe_le_coe_iff] using h
  · have h := (hx i).2; rw [extUpper_apply] at h; simpa [hb, EReal.coe_le_coe_iff] using h

/-- Satisfaction of all linear inequality and equality constraints of `M` at $x$. -/
def SatisfiesLinearConstraints (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j, if M.isIneq j then M.b j ≤ (M.A *ᵥ x.ofLp) j else (M.A *ᵥ x.ofLp) j = M.b j
theorem satisfiesLinearConstraints_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) :
    M.SatisfiesLinearConstraints x =
      ∀ j, if M.isIneq j then M.b j ≤ (M.A *ᵥ x.ofLp) j else (M.A *ᵥ x.ofLp) j = M.b j := by rfl
@[simp, grind =] theorem satisfiesLinearConstraints_iff {M : QPInstance n m}
    {x : EuclideanSpace ℝ (Fin n)} : M.SatisfiesLinearConstraints x ↔
      ∀ j, if M.isIneq j then M.b j ≤ (M.A *ᵥ x.ofLp) j else (M.A *ᵥ x.ofLp) j = M.b j := by rfl

/-- Primal feasibility of $x \in \mathbb{R}^n$: box membership and linear constraints. -/
def IsPrimalFeasible (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  M.InPrimalBox x ∧ M.SatisfiesLinearConstraints x
theorem isPrimalFeasible_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) :
    M.IsPrimalFeasible x = (M.InPrimalBox x ∧ M.SatisfiesLinearConstraints x) := by rfl
@[simp, grind =] theorem isPrimalFeasible_iff {M : QPInstance n m}
    {x : EuclideanSpace ℝ (Fin n)} :
    M.IsPrimalFeasible x ↔ M.InPrimalBox x ∧ M.SatisfiesLinearConstraints x := by rfl

/-- Dual variable sign feasibility: $y_j \ge 0$ on every inequality row $\mathcal{I}_y(j) = 1$. -/
def IsDualVarFeasible (M : QPInstance n m) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j, M.isIneq j = true → 0 ≤ y j
theorem isDualVarFeasible_def (M : QPInstance n m) (y : EuclideanSpace ℝ (Fin m)) :
    M.IsDualVarFeasible y = (∀ j, M.isIneq j = true → 0 ≤ y j) := by rfl
@[simp, grind =] theorem isDualVarFeasible_iff {M : QPInstance n m}
    {y : EuclideanSpace ℝ (Fin m)} :
    M.IsDualVarFeasible y ↔ ∀ j, M.isIneq j = true → 0 ≤ y j := by rfl

/-- `M.IsDualVarFeasible y` coincides with membership in the dual `BoxProjection.extendedBox`. -/
theorem isDualVarFeasible_iff_mem_extendedBox {M : QPInstance n m}
    {y : EuclideanSpace ℝ (Fin m)} :
    M.IsDualVarFeasible y ↔ y ∈ BoxProjection.extendedBox M.dualExtLower M.dualExtUpper := by
  rw [isDualVarFeasible_iff, BoxProjection.mem_extendedBox_iff]
  refine ⟨fun hy j ↦ ?_, fun hy j hb ↦ ?_⟩
  · rw [BoxProjection.mem_extendedScalarInterval_iff, dualExtLower_apply, dualExtUpper_apply]
    exact ⟨by cases hb : M.isIneq j <;> simp [hy j, hb], le_top⟩
  · have h := (hy j).1; rw [dualExtLower_apply] at h; simpa [hb] using h

/-- Primal quadratic objective $P(x) = \frac{1}{2} x^\top Qx + c^\top x$ (`Optimization.qpObj`). -/
noncomputable def primalObj (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.qpObj M.Q M.c.ofLp x.ofLp
theorem primalObj_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) :
    M.primalObj x = Optimization.qpObj M.Q M.c.ofLp x.ofLp := by rfl
@[simp, grind =] lemma primalObj_zero (M : QPInstance n m) : M.primalObj 0 = 0 := by
  simp [primalObj_def]
/-- Dot-product formula $\frac{1}{2} x^\top Qx + c^\top x$ for `QPInstance.primalObj`. -/
theorem primalObj_eq_inner (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) :
    M.primalObj x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (M.Q *ᵥ x.ofLp)) + M.c.ofLp ⬝ᵥ x.ofLp := by
  rw [primalObj_def, Optimization.qpObj_def, add_comm]

/-- Global primal optimality of $x$ for a `QPInstance`. -/
def IsPrimalOptimal (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  M.IsPrimalFeasible x ∧ ∀ x', M.IsPrimalFeasible x' → M.primalObj x ≤ M.primalObj x'
theorem isPrimalOptimal_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n)) :
    M.IsPrimalOptimal x =
      (M.IsPrimalFeasible x ∧ ∀ x', M.IsPrimalFeasible x' → M.primalObj x ≤ M.primalObj x') := by
  rfl
@[simp, grind =] theorem isPrimalOptimal_iff {M : QPInstance n m} {x : EuclideanSpace ℝ (Fin n)} :
    M.IsPrimalOptimal x ↔
      M.IsPrimalFeasible x ∧ ∀ x', M.IsPrimalFeasible x' → M.primalObj x ≤ M.primalObj x' := by
  rfl

/-- Saddle-point Lagrangian $\mathcal{L}(x, y) = P(x) - y^\top(Ax - b)$. -/
noncomputable def saddleLagrangian (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  M.primalObj x - y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp)
theorem saddleLagrangian_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    M.saddleLagrangian x y = M.primalObj x - y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) := by rfl

/-- Bound-multiplier Lagrangian $\mathcal{L}(x, y) - (x - l)^\top \lambda - (u - x)^\top \mu$. -/
noncomputable def augmentedLagrangian (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam mu : Fin n → ℝ) : ℝ :=
  M.saddleLagrangian x y - (x.ofLp - M.l) ⬝ᵥ lam - (M.u - x.ofLp) ⬝ᵥ mu
theorem augmentedLagrangian_def (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam mu : Fin n → ℝ) :
    M.augmentedLagrangian x y lam mu =
      M.saddleLagrangian x y - (x.ofLp - M.l) ⬝ᵥ lam - (M.u - x.ofLp) ⬝ᵥ mu := by rfl
end ExtendedBoundsAndFeasibility

end QPInstance

/-! ### 2. ReLU-Based Projection Operators -/

/-- Real `{0, 1}` indicator associated to a Boolean mask bit. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0
theorem boolInd_def (b : Bool) : boolInd b = if b then 1 else 0 := by rfl
@[simp, grind =] lemma boolInd_true : boolInd true = 1 := by rfl
@[simp, grind =] lemma boolInd_false : boolInd false = 0 := by rfl

/-- Scalar lower-bound ReLU projection $t + \mathcal{I}_l \cdot \mathrm{ReLU}(l - t)$. -/
def reluLowerScalar (hasL : Bool) (l t : ℝ) : ℝ := t + boolInd hasL * NeuralNetwork.relu (l - t)
theorem reluLowerScalar_def (hasL : Bool) (l t : ℝ) :
    reluLowerScalar hasL l t = t + boolInd hasL * NeuralNetwork.relu (l - t) := by rfl
@[simp, grind =] lemma reluLowerScalar_false (l t : ℝ) : reluLowerScalar false l t = t := by
  simp [reluLowerScalar_def]
lemma reluLowerScalar_true (l t : ℝ) :
    reluLowerScalar true l t = t + NeuralNetwork.relu (l - t) := by simp [reluLowerScalar_def]

/-- Scalar upper-bound ReLU projection $t - \mathcal{I}_u \cdot \mathrm{ReLU}(t - u)$. -/
def reluUpperScalar (hasU : Bool) (u t : ℝ) : ℝ := t - boolInd hasU * NeuralNetwork.relu (t - u)
theorem reluUpperScalar_def (hasU : Bool) (u t : ℝ) :
    reluUpperScalar hasU u t = t - boolInd hasU * NeuralNetwork.relu (t - u) := by rfl
@[simp, grind =] lemma reluUpperScalar_false (u t : ℝ) : reluUpperScalar false u t = t := by
  simp [reluUpperScalar_def]
lemma reluUpperScalar_true (u t : ℝ) :
    reluUpperScalar true u t = t - NeuralNetwork.relu (t - u) := by simp [reluUpperScalar_def]

/-- Repaired scalar two-sided ReLU box projection composing upper then lower ReLU clamping. -/
def reluBoxScalar (hasL hasU : Bool) (l u t : ℝ) : ℝ :=
  reluLowerScalar hasL l (reluUpperScalar hasU u t)
theorem reluBoxScalar_def (hasL hasU : Bool) (l u t : ℝ) :
    reluBoxScalar hasL hasU l u t = reluLowerScalar hasL l (reluUpperScalar hasU u t) := by rfl
@[simp, grind =] lemma reluBoxScalar_false_false (l u t : ℝ) :
    reluBoxScalar false false l u t = t := by simp [reluBoxScalar_def]

/-- Literal displayed scalar expression omitting the leading upper-bound subtraction term. -/
def literalReluBoxScalar (hasL hasU : Bool) (l u t : ℝ) : ℝ :=
  t + boolInd hasL * NeuralNetwork.relu (l - (t - boolInd hasU * NeuralNetwork.relu (t - u)))
theorem literalReluBoxScalar_def (hasL hasU : Bool) (l u t : ℝ) :
    literalReluBoxScalar hasL hasU l u t = t + boolInd hasL *
      NeuralNetwork.relu (l - (t - boolInd hasU * NeuralNetwork.relu (t - u))) := by rfl

/-- Scalar dual ReLU projection $t + \mathcal{I}_y \cdot \mathrm{ReLU}(-t)$. -/
def reluDualScalar (isIn : Bool) (t : ℝ) : ℝ := t + boolInd isIn * NeuralNetwork.relu (-t)
theorem reluDualScalar_def (isIn : Bool) (t : ℝ) :
    reluDualScalar isIn t = t + boolInd isIn * NeuralNetwork.relu (-t) := by rfl
@[simp, grind =] lemma reluDualScalar_false (t : ℝ) : reluDualScalar false t = t := by
  simp [reluDualScalar_def]
/-- On inequality rows (`isIn = true`), `reluDualScalar true t` equals `NeuralNetwork.relu t`. -/
theorem reluDualScalar_true (t : ℝ) : reluDualScalar true t = NeuralNetwork.relu t := by
  rw [reluDualScalar_def, boolInd_true, one_mul]; linarith [NeuralNetwork.relu_sub_relu_neg t]

namespace QPInstance
section Projections
variable {n m : ℕ} (M : QPInstance n m)

/-- Coordinatewise ReLU lower-bound projection $\Pi^x_{[l, \infty]}$ on $\mathbb{R}^n$. -/
def reluLowerProj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ reluLowerScalar (M.hasLower i) (M.l i) (x i)
theorem reluLowerProj_def (x : EuclideanSpace ℝ (Fin n)) : M.reluLowerProj x =
    WithLp.toLp 2 fun i ↦ reluLowerScalar (M.hasLower i) (M.l i) (x i) := by rfl
@[simp, grind =] lemma reluLowerProj_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    M.reluLowerProj x i = reluLowerScalar (M.hasLower i) (M.l i) (x i) := by rfl

/-- Coordinatewise ReLU upper-bound projection $\Pi^x_{[-\infty, u]}$ on $\mathbb{R}^n$. -/
def reluUpperProj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ reluUpperScalar (M.hasUpper i) (M.u i) (x i)
theorem reluUpperProj_def (x : EuclideanSpace ℝ (Fin n)) : M.reluUpperProj x =
    WithLp.toLp 2 fun i ↦ reluUpperScalar (M.hasUpper i) (M.u i) (x i) := by rfl
@[simp, grind =] lemma reluUpperProj_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    M.reluUpperProj x i = reluUpperScalar (M.hasUpper i) (M.u i) (x i) := by rfl

/-- Coordinatewise two-sided ReLU box projection $\Pi^x_{[l, u]}$ on $\mathbb{R}^n$. -/
def reluBoxProj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ reluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (x i)
theorem reluBoxProj_def (x : EuclideanSpace ℝ (Fin n)) : M.reluBoxProj x =
    WithLp.toLp 2 fun i ↦ reluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (x i) := by
  rfl
@[simp, grind =] lemma reluBoxProj_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    M.reluBoxProj x i =
      reluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (x i) := by rfl
/-- `M.reluBoxProj` is the composition `M.reluLowerProj ∘ M.reluUpperProj`. -/
theorem reluBoxProj_eq_comp (x : EuclideanSpace ℝ (Fin n)) :
    M.reluBoxProj x = M.reluLowerProj (M.reluUpperProj x) := by ext i; simp [reluBoxScalar_def]

/-- Coordinatewise literal ReLU formula omitting the outer upper-bound subtraction term. -/
def literalReluBoxProj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ literalReluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (x i)
theorem literalReluBoxProj_def (x : EuclideanSpace ℝ (Fin n)) : M.literalReluBoxProj x =
    WithLp.toLp 2 fun i ↦
      literalReluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (x i) := by rfl
@[simp, grind =] lemma literalReluBoxProj_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    M.literalReluBoxProj x i =
      literalReluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (x i) := by rfl

/-- Coordinatewise ReLU dual projection $\Pi^y_{[0, +\infty]}$ on $\mathbb{R}^m$. -/
def reluDualProj (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ reluDualScalar (M.isIneq j) (y j)
theorem reluDualProj_def (y : EuclideanSpace ℝ (Fin m)) :
    M.reluDualProj y = WithLp.toLp 2 fun j ↦ reluDualScalar (M.isIneq j) (y j) := by rfl
@[simp, grind =] lemma reluDualProj_apply (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    M.reluDualProj y j = reluDualScalar (M.isIneq j) (y j) := by rfl

/-- Channel-expanded primal ReLU box projection $\Pi^X_{[l, u]}$ on $\mathbb{R}^{n \times d_x}$.
-/
def reluBoxProjMat {dx : ℕ} (X : Matrix (Fin n) (Fin dx) ℝ) : Matrix (Fin n) (Fin dx) ℝ :=
  Matrix.of fun i r ↦ reluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (X i r)
theorem reluBoxProjMat_def {dx : ℕ} (X : Matrix (Fin n) (Fin dx) ℝ) : M.reluBoxProjMat X =
    Matrix.of fun i r ↦ reluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (X i r) := by
  rfl
@[simp, grind =] lemma reluBoxProjMat_apply {dx : ℕ} (X : Matrix (Fin n) (Fin dx) ℝ)
    (i : Fin n) (r : Fin dx) : M.reluBoxProjMat X i r =
      reluBoxScalar (M.hasLower i) (M.hasUpper i) (M.l i) (M.u i) (X i r) := by rfl

/-- Channel-expanded dual ReLU projection $\Pi^Y_{[0, +\infty]}$ on $\mathbb{R}^{m \times d_y}$.
-/
def reluDualProjMat {dy : ℕ} (Y : Matrix (Fin m) (Fin dy) ℝ) : Matrix (Fin m) (Fin dy) ℝ :=
  Matrix.of fun j s ↦ reluDualScalar (M.isIneq j) (Y j s)
theorem reluDualProjMat_def {dy : ℕ} (Y : Matrix (Fin m) (Fin dy) ℝ) :
    M.reluDualProjMat Y = Matrix.of fun j s ↦ reluDualScalar (M.isIneq j) (Y j s) := by rfl
@[simp, grind =] lemma reluDualProjMat_apply {dy : ℕ} (Y : Matrix (Fin m) (Fin dy) ℝ)
    (j : Fin m) (s : Fin dy) :
    M.reluDualProjMat Y j s = reluDualScalar (M.isIneq j) (Y j s) := by rfl
end Projections
end QPInstance

/-! ### 3. PDQP and PDQP-Net Unrolled Architectures -/

/-- Iteration step-size schedule $(\beta^k, \eta_k, \theta^k, \tau_k)_{k \in \mathbb{N}}$ of PDQP.
-/
@[ext]
structure PDQPStepSchedule where
  /-- Momentum averaging weight $\beta^k$. -/ beta : ℕ → ℝ
  /-- Primal step size $\eta_k$. -/ eta : ℕ → ℝ
  /-- Primal extrapolation coefficient $\theta^k$. -/ theta : ℕ → ℝ
  /-- Dual step size $\tau_k$. -/ tau : ℕ → ℝ

/-- Primal-dual-momentum state $(x^k, y^k, \bar{x}^k)$ of the PDQP algorithm. -/
@[ext]
structure PDQPState (n m : ℕ) where
  /-- Current primal iterate $x^k \in \mathbb{R}^n$. -/ x : EuclideanSpace ℝ (Fin n)
  /-- Current dual iterate $y^k \in \mathbb{R}^m$. -/ y : EuclideanSpace ℝ (Fin m)
  /-- Averaged primal momentum $\bar{x}^k \in \mathbb{R}^n$. -/ xBar : EuclideanSpace ℝ (Fin n)

section PDQPAlgorithm
variable {n m : ℕ} (M : QPInstance n m) (sched : PDQPStepSchedule)

/-- Midpoint primal combination $x_{md}^k = (1 - \beta) \bar{x}^k + \beta x^k$. -/
noncomputable def pdqpMidpoint (β : ℝ) (s : PDQPState n m) : EuclideanSpace ℝ (Fin n) :=
  (1 - β) • s.xBar + β • s.x
theorem pdqpMidpoint_def (β : ℝ) (s : PDQPState n m) :
    pdqpMidpoint β s = (1 - β) • s.xBar + β • s.x := by rfl
@[simp, grind =] lemma pdqpMidpoint_apply (β : ℝ) (s : PDQPState n m) (i : Fin n) :
    pdqpMidpoint β s i = (1 - β) * s.xBar i + β * s.x i := by rfl

/-- One iteration of the PDQP algorithm updating $(x^k, y^k, \bar{x}^k)$. -/
noncomputable def pdqpStep (k : ℕ) (s : PDQPState n m) : PDQPState n m :=
  let xMd := pdqpMidpoint (sched.beta k) s
  let gradX : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (M.Q *ᵥ xMd.ofLp + M.c.ofLp - M.Aᵀ *ᵥ s.y.ofLp)
  let xNext :=
    BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper (s.x - sched.eta k • gradX)
  let xExtrap := sched.theta k • (xNext - s.x) + xNext
  let gradY : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (M.b.ofLp - M.A *ᵥ xExtrap.ofLp)
  let yNext :=
    BoxProjection.extendedEuclideanBoxProj M.dualExtLower M.dualExtUpper
      (s.y + sched.tau k • gradY)
  { x := xNext, y := yNext, xBar := (1 - sched.beta k) • s.xBar + sched.beta k • xNext }
theorem pdqpStep_def (k : ℕ) (s : PDQPState n m) : pdqpStep M sched k s =
    let xMd := pdqpMidpoint (sched.beta k) s
    let gradX : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (M.Q *ᵥ xMd.ofLp + M.c.ofLp - M.Aᵀ *ᵥ s.y.ofLp)
    let xNext :=
      BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper (s.x - sched.eta k • gradX)
    let xExtrap := sched.theta k • (xNext - s.x) + xNext
    let gradY : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (M.b.ofLp - M.A *ᵥ xExtrap.ofLp)
    let yNext :=
      BoxProjection.extendedEuclideanBoxProj M.dualExtLower M.dualExtUpper
        (s.y + sched.tau k • gradY)
    { x := xNext, y := yNext, xBar := (1 - sched.beta k) • s.xBar + sched.beta k • xNext } := by
  rfl
@[simp] lemma pdqpStep_x (k : ℕ) (s : PDQPState n m) :
    (pdqpStep M sched k s).x = BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper
      (s.x - sched.eta k • WithLp.toLp 2
        (M.Q *ᵥ (pdqpMidpoint (sched.beta k) s).ofLp + M.c.ofLp - M.Aᵀ *ᵥ s.y.ofLp)) := by rfl
@[simp] lemma pdqpStep_y (k : ℕ) (s : PDQPState n m) :
    (pdqpStep M sched k s).y =
      let xNext := (pdqpStep M sched k s).x
      let xExtrap := sched.theta k • (xNext - s.x) + xNext
      BoxProjection.extendedEuclideanBoxProj M.dualExtLower M.dualExtUpper
        (s.y + sched.tau k • WithLp.toLp 2 (M.b.ofLp - M.A *ᵥ xExtrap.ofLp)) := by rfl
@[simp] lemma pdqpStep_xBar (k : ℕ) (s : PDQPState n m) :
    (pdqpStep M sched k s).xBar =
      (1 - sched.beta k) • s.xBar + sched.beta k • (pdqpStep M sched k s).x := by rfl

/-- PDQP iterate sequence starting from $(x^0, y^0)$ with $\bar{x}^0 = x^0$. -/
noncomputable def pdqpIterFrom (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → PDQPState n m
  | 0 => { x := x₀, y := y₀, xBar := x₀ }
  | k + 1 => pdqpStep M sched k (pdqpIterFrom x₀ y₀ k)
@[simp, grind =] lemma pdqpIterFrom_zero (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    pdqpIterFrom M sched x₀ y₀ 0 = { x := x₀, y := y₀, xBar := x₀ } := by rfl
@[simp, grind =] lemma pdqpIterFrom_succ (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    pdqpIterFrom M sched x₀ y₀ (k + 1) = pdqpStep M sched k (pdqpIterFrom M sched x₀ y₀ k) := by
  rfl

/-- Zero-initialized PDQP iterate sequence starting at $x^0 = 0, y^0 = 0, \bar{x}^0 = 0$. -/
noncomputable def pdqpIter : ℕ → PDQPState n m := pdqpIterFrom M sched 0 0
theorem pdqpIter_def : pdqpIter M sched = pdqpIterFrom M sched 0 0 := by rfl
@[simp, grind =] lemma pdqpIter_zero :
    pdqpIter M sched 0 = { x := 0, y := 0, xBar := 0 } := by rfl
@[simp, grind =] lemma pdqpIter_succ (k : ℕ) :
    pdqpIter M sched (k + 1) = pdqpStep M sched k (pdqpIter M sched k) := by rfl
end PDQPAlgorithm

/-- Learnable parameters of a single unrolled PDQP-Net layer with channel widths $(d_x, d_y)$. -/
@[ext]
structure PDQPNetLayerParams (dx dy : ℕ) where
  /-- Learnable scalar momentum weight $\beta^k$. -/ beta : ℝ
  /-- Learnable scalar primal step size $\eta^k$. -/ eta : ℝ
  /-- Learnable scalar extrapolation factor $\theta^k$. -/ theta : ℝ
  /-- Learnable scalar dual step size $\tau^k$. -/ tau : ℝ
  /-- Primal channel-mixing weight $W_{\bar{x}}^k$. -/ wXBar : Matrix (Fin dx) (Fin dx) ℝ
  /-- Dual-to-primal channel-mixing weight $W_y^k$. -/ wY : Matrix (Fin dy) (Fin dx) ℝ
  /-- Primal-to-dual channel-mixing weight $W_\theta^k$. -/ wTheta : Matrix (Fin dx) (Fin dy) ℝ

/-- Complete $K$-layer PDQP-Net architecture with channel widths $(d_x, d_y)$, $K$ unrolled
layers, and `NeuralNetwork.ANN` nodewise encoder/decoder MLPs $(f_x, f_y, g_x, g_y)$. -/
structure PDQPNet (dx dy K : ℕ) where
  /-- Layer parameters at each step $k$. -/ layers : Fin K → PDQPNetLayerParams dx dy
  /-- Nodewise primal input embedding MLP $f_x$. -/ fx : NeuralNetwork.ANN
  /-- Input dimension compatibility of $f_x$. -/ hfx_in : fx.inDim = 1
  /-- Output dimension compatibility of $f_x$. -/ hfx_out : fx.outDim = dx
  /-- Nodewise dual input embedding MLP $f_y$. -/ fy : NeuralNetwork.ANN
  /-- Input dimension compatibility of $f_y$. -/ hfy_in : fy.inDim = 1
  /-- Output dimension compatibility of $f_y$. -/ hfy_out : fy.outDim = dy
  /-- Nodewise primal output decoding MLP $g_x$. -/ gx : NeuralNetwork.ANN
  /-- Input dimension compatibility of $g_x$. -/ hgx_in : gx.inDim = dx
  /-- Output dimension compatibility of $g_x$. -/ hgx_out : gx.outDim = 1
  /-- Nodewise dual output decoding MLP $g_y$. -/ gy : NeuralNetwork.ANN
  /-- Input dimension compatibility of $g_y$. -/ hgy_in : gy.inDim = dy
  /-- Output dimension compatibility of $g_y$. -/ hgy_out : gy.outDim = 1

/-- Channel-expanded hidden state $(X^k, Y^k, \bar{X}^k)$ of PDQP-Net. -/
@[ext]
structure PDQPNetState (n m dx dy : ℕ) where
  /-- Primal channel matrix $X^k \in \mathbb{R}^{n \times d_x}$. -/ X : Matrix (Fin n) (Fin dx) ℝ
  /-- Dual channel matrix $Y^k \in \mathbb{R}^{m \times d_y}$. -/ Y : Matrix (Fin m) (Fin dy) ℝ
  /-- Averaged primal channel matrix $\bar{X}^k$. -/ XBar : Matrix (Fin n) (Fin dx) ℝ

/-- Single unrolled layer transition of PDQP-Net on a QP instance `M`. -/
noncomputable def pdqpNetLayerStep {n m dx dy : ℕ} (M : QPInstance n m)
    (P : PDQPNetLayerParams dx dy) (S : PDQPNetState n m dx dy) : PDQPNetState n m dx dy :=
  let Xmd := (1 - P.beta) • S.XBar + P.beta • S.X
  let cOnes : Matrix (Fin n) (Fin dx) ℝ := Matrix.of fun i _ ↦ M.c i
  let bOnes : Matrix (Fin m) (Fin dy) ℝ := Matrix.of fun j _ ↦ M.b j
  let XNext := M.reluBoxProjMat (S.X - P.eta • (M.Q * Xmd * P.wXBar + cOnes - M.Aᵀ * S.Y * P.wY))
  let XExtrap := P.theta • (XNext - S.X) + XNext
  let YNext := M.reluDualProjMat (S.Y + P.tau • (bOnes - M.A * XExtrap * P.wTheta))
  { X := XNext, Y := YNext, XBar := (1 - P.beta) • S.XBar + P.beta • XNext }
theorem pdqpNetLayerStep_def {n m dx dy : ℕ} (M : QPInstance n m)
    (P : PDQPNetLayerParams dx dy) (S : PDQPNetState n m dx dy) :
    pdqpNetLayerStep M P S =
      let Xmd := (1 - P.beta) • S.XBar + P.beta • S.X
      let cOnes : Matrix (Fin n) (Fin dx) ℝ := Matrix.of fun i _ ↦ M.c i
      let bOnes : Matrix (Fin m) (Fin dy) ℝ := Matrix.of fun j _ ↦ M.b j
      let XNext :=
        M.reluBoxProjMat (S.X - P.eta • (M.Q * Xmd * P.wXBar + cOnes - M.Aᵀ * S.Y * P.wY))
      let XExtrap := P.theta • (XNext - S.X) + XNext
      let YNext := M.reluDualProjMat (S.Y + P.tau • (bOnes - M.A * XExtrap * P.wTheta))
      { X := XNext, Y := YNext, XBar := (1 - P.beta) • S.XBar + P.beta • XNext } := by rfl
@[simp] lemma pdqpNetLayerStep_X {n m dx dy : ℕ} (M : QPInstance n m)
    (P : PDQPNetLayerParams dx dy) (S : PDQPNetState n m dx dy) :
    (pdqpNetLayerStep M P S).X =
      let Xmd := (1 - P.beta) • S.XBar + P.beta • S.X
      let cOnes : Matrix (Fin n) (Fin dx) ℝ := Matrix.of fun i _ ↦ M.c i
      M.reluBoxProjMat (S.X - P.eta • (M.Q * Xmd * P.wXBar + cOnes - M.Aᵀ * S.Y * P.wY)) := by
  rfl
@[simp] lemma pdqpNetLayerStep_Y {n m dx dy : ℕ} (M : QPInstance n m)
    (P : PDQPNetLayerParams dx dy) (S : PDQPNetState n m dx dy) :
    (pdqpNetLayerStep M P S).Y =
      let XNext := (pdqpNetLayerStep M P S).X
      let XExtrap := P.theta • (XNext - S.X) + XNext
      let bOnes : Matrix (Fin m) (Fin dy) ℝ := Matrix.of fun j _ ↦ M.b j
      M.reluDualProjMat (S.Y + P.tau • (bOnes - M.A * XExtrap * P.wTheta)) := by rfl
@[simp] lemma pdqpNetLayerStep_XBar {n m dx dy : ℕ} (M : QPInstance n m)
    (P : PDQPNetLayerParams dx dy) (S : PDQPNetState n m dx dy) :
    (pdqpNetLayerStep M P S).XBar =
      (1 - P.beta) • S.XBar + P.beta • (pdqpNetLayerStep M P S).X := by rfl

namespace PDQPNet
variable {dx dy K n m : ℕ} (net : PDQPNet dx dy K)

/-- Nodewise primal embedding $X^0 = f_x(x^0) \in \mathbb{R}^{n \times d_x}$ under ReLU. -/
noncomputable def embedPrimal (x₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin dx) ℝ :=
  Matrix.of fun i r ↦ net.fx.realizeAt NeuralNetwork.relu net.hfx_in net.hfx_out (fun _ ↦ x₀ i) r
theorem embedPrimal_def (x₀ : EuclideanSpace ℝ (Fin n)) : net.embedPrimal x₀ =
    Matrix.of fun i r ↦
      net.fx.realizeAt NeuralNetwork.relu net.hfx_in net.hfx_out (fun _ ↦ x₀ i) r := by rfl
@[simp, grind =] lemma embedPrimal_apply (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (r : Fin dx) : net.embedPrimal x₀ i r =
      net.fx.realizeAt NeuralNetwork.relu net.hfx_in net.hfx_out (fun _ ↦ x₀ i) r := by rfl

/-- Nodewise dual embedding $Y^0 = f_y(y^0) \in \mathbb{R}^{m \times d_y}$ under ReLU. -/
noncomputable def embedDual (y₀ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin dy) ℝ :=
  Matrix.of fun j s ↦ net.fy.realizeAt NeuralNetwork.relu net.hfy_in net.hfy_out (fun _ ↦ y₀ j) s
theorem embedDual_def (y₀ : EuclideanSpace ℝ (Fin m)) : net.embedDual y₀ =
    Matrix.of fun j s ↦
      net.fy.realizeAt NeuralNetwork.relu net.hfy_in net.hfy_out (fun _ ↦ y₀ j) s := by rfl
@[simp, grind =] lemma embedDual_apply (y₀ : EuclideanSpace ℝ (Fin m)) (j : Fin m) (s : Fin dy) :
    net.embedDual y₀ j s =
      net.fy.realizeAt NeuralNetwork.relu net.hfy_in net.hfy_out (fun _ ↦ y₀ j) s := by rfl

/-- Nodewise primal decoding $g_x(X) \in \mathbb{R}^n$ under ReLU. -/
noncomputable def decodePrimal (X : Matrix (Fin n) (Fin dx) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    net.gx.realizeAt NeuralNetwork.relu net.hgx_in net.hgx_out (fun r ↦ X i r) 0
theorem decodePrimal_def (X : Matrix (Fin n) (Fin dx) ℝ) : net.decodePrimal X =
    WithLp.toLp 2 fun i ↦
      net.gx.realizeAt NeuralNetwork.relu net.hgx_in net.hgx_out (fun r ↦ X i r) 0 := by rfl
@[simp, grind =] lemma decodePrimal_apply (X : Matrix (Fin n) (Fin dx) ℝ) (i : Fin n) :
    net.decodePrimal X i =
      net.gx.realizeAt NeuralNetwork.relu net.hgx_in net.hgx_out (fun r ↦ X i r) 0 := by rfl

/-- Nodewise dual decoding $g_y(Y) \in \mathbb{R}^m$ under ReLU. -/
noncomputable def decodeDual (Y : Matrix (Fin m) (Fin dy) ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    net.gy.realizeAt NeuralNetwork.relu net.hgy_in net.hgy_out (fun s ↦ Y j s) 0
theorem decodeDual_def (Y : Matrix (Fin m) (Fin dy) ℝ) : net.decodeDual Y =
    WithLp.toLp 2 fun j ↦
      net.gy.realizeAt NeuralNetwork.relu net.hgy_in net.hgy_out (fun s ↦ Y j s) 0 := by rfl
@[simp, grind =] lemma decodeDual_apply (Y : Matrix (Fin m) (Fin dy) ℝ) (j : Fin m) :
    net.decodeDual Y j =
      net.gy.realizeAt NeuralNetwork.relu net.hgy_in net.hgy_out (fun s ↦ Y j s) 0 := by rfl

/-- Unrolled hidden-state trajectory of PDQP-Net initialized from $(x^0, y^0)$ (stationary for
indices $k \ge K$). -/
noncomputable def stateSeqFrom (M : QPInstance n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) : ℕ → PDQPNetState n m dx dy
  | 0 => { X := net.embedPrimal x₀, Y := net.embedDual y₀, XBar := net.embedPrimal x₀ }
  | k + 1 =>
      if hk : k < K then pdqpNetLayerStep M (net.layers ⟨k, hk⟩) (stateSeqFrom M x₀ y₀ k)
      else stateSeqFrom M x₀ y₀ k
@[simp, grind =] lemma stateSeqFrom_zero (M : QPInstance n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) : net.stateSeqFrom M x₀ y₀ 0 =
      { X := net.embedPrimal x₀, Y := net.embedDual y₀, XBar := net.embedPrimal x₀ } := by rfl
theorem stateSeqFrom_succ (M : QPInstance n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : net.stateSeqFrom M x₀ y₀ (k + 1) =
      if hk : k < K then pdqpNetLayerStep M (net.layers ⟨k, hk⟩) (net.stateSeqFrom M x₀ y₀ k)
      else net.stateSeqFrom M x₀ y₀ k := by rfl
@[simp] lemma stateSeqFrom_succ_of_lt (M : QPInstance n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k < K) : net.stateSeqFrom M x₀ y₀ (k + 1) =
      pdqpNetLayerStep M (net.layers ⟨k, hk⟩) (net.stateSeqFrom M x₀ y₀ k) := by
  rw [stateSeqFrom_succ, dite_eq_left_of_eq_true (eq_true hk)]
@[simp] lemma stateSeqFrom_succ_of_ge (M : QPInstance n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : K ≤ k) :
    net.stateSeqFrom M x₀ y₀ (k + 1) = net.stateSeqFrom M x₀ y₀ k := by
  rw [stateSeqFrom_succ, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hk))]

/-- Zero-initialized hidden-state trajectory $(X^k, Y^k, \bar{X}^k)$ of PDQP-Net. -/
noncomputable def stateSeq (M : QPInstance n m) : ℕ → PDQPNetState n m dx dy :=
  net.stateSeqFrom M 0 0
theorem stateSeq_def (M : QPInstance n m) : net.stateSeq M = net.stateSeqFrom M 0 0 := by rfl
@[simp, grind =] lemma stateSeq_zero (M : QPInstance n m) : net.stateSeq M 0 =
    { X := net.embedPrimal 0, Y := net.embedDual 0, XBar := net.embedPrimal 0 } := by rfl
@[simp] lemma stateSeq_succ_of_lt (M : QPInstance n m) {k : ℕ} (hk : k < K) :
    net.stateSeq M (k + 1) = pdqpNetLayerStep M (net.layers ⟨k, hk⟩) (net.stateSeq M k) :=
  net.stateSeqFrom_succ_of_lt M 0 0 hk
@[simp] lemma stateSeq_succ_of_ge (M : QPInstance n m) {k : ℕ} (hk : K ≤ k) :
    net.stateSeq M (k + 1) = net.stateSeq M k := net.stateSeqFrom_succ_of_ge M 0 0 hk

/-- Decoded primal-dual prediction $(g_x(X^K), g_y(Y^K))$ of a $K$-layer PDQP-Net on `M`. -/
noncomputable def predict (M : QPInstance n m) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let S := net.stateSeq M K; (net.decodePrimal S.X, net.decodeDual S.Y)
theorem predict_def (M : QPInstance n m) : net.predict M =
    (net.decodePrimal (net.stateSeq M K).X, net.decodeDual (net.stateSeq M K).Y) := by rfl
@[simp, grind =] lemma predict_fst (M : QPInstance n m) :
    (net.predict M).1 = net.decodePrimal (net.stateSeq M K).X := by rfl
@[simp, grind =] lemma predict_snd (M : QPInstance n m) :
    (net.predict M).2 = net.decodeDual (net.stateSeq M K).Y := by rfl

/-- Total neuron count of `net` instantiated on a QP of dimensions $(n, m)$. -/
def neuronCount (n m : ℕ) : ℕ :=
  n * net.fx.dims.sum + m * net.fy.dims.sum + K * (2 * n * dx + m * dy) +
    n * net.gx.dims.sum + m * net.gy.dims.sum
theorem neuronCount_def (n m : ℕ) : net.neuronCount n m =
    n * net.fx.dims.sum + m * net.fy.dims.sum + K * (2 * n * dx + m * dy) +
      n * net.gx.dims.sum + m * net.gy.dims.sum := by rfl

/-- Total problem-size-independent learnable parameter count of a $K$-layer PDQP-Net. -/
def paramCount : ℕ :=
  net.fx.paramCount + net.fy.paramCount + net.gx.paramCount + net.gy.paramCount +
    K * (4 + dx * dx + dy * dx + dx * dy)
theorem paramCount_def : net.paramCount =
    net.fx.paramCount + net.fy.paramCount + net.gx.paramCount + net.gy.paramCount +
      K * (4 + dx * dx + dy * dx + dx * dy) := by rfl
end PDQPNet

/-! ### 4. KKT Conditions and Unsupervised Loss Residuals -/

namespace QPInstance
section KKTAndLoss
variable {n m : ℕ} (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n))
  (y : EuclideanSpace ℝ (Fin m))

/-- Karush–Kuhn–Tucker optimality conditions for a `QPInstance` at $(x, y, \lambda, \mu)$. -/
def IsKKTPoint (lam mu : Fin n → ℝ) : Prop :=
  M.IsPrimalFeasible x ∧
    (M.IsDualVarFeasible y ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, M.hasLower i = false → lam i = 0) ∧
      (∀ i, 0 ≤ mu i) ∧ (∀ i, M.hasUpper i = false → mu i = 0)) ∧
    M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp - lam + mu = 0 ∧
    y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) + lam ⬝ᵥ (x.ofLp - M.l) + mu ⬝ᵥ (M.u - x.ofLp) = 0
theorem isKKTPoint_def (lam mu : Fin n → ℝ) : M.IsKKTPoint x y lam mu =
    (M.IsPrimalFeasible x ∧
      (M.IsDualVarFeasible y ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, M.hasLower i = false → lam i = 0) ∧
        (∀ i, 0 ≤ mu i) ∧ (∀ i, M.hasUpper i = false → mu i = 0)) ∧
      M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp - lam + mu = 0 ∧
      y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) + lam ⬝ᵥ (x.ofLp - M.l) + mu ⬝ᵥ (M.u - x.ofLp) = 0) :=
  by rfl
@[simp, grind =] theorem isKKTPoint_iff {lam mu : Fin n → ℝ} : M.IsKKTPoint x y lam mu ↔
    M.IsPrimalFeasible x ∧
      (M.IsDualVarFeasible y ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, M.hasLower i = false → lam i = 0) ∧
        (∀ i, 0 ≤ mu i) ∧ (∀ i, M.hasUpper i = false → mu i = 0)) ∧
      M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp - lam + mu = 0 ∧
      y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) + lam ⬝ᵥ (x.ofLp - M.l) + mu ⬝ᵥ (M.u - x.ofLp) = 0 :=
  by rfl

/-- Primal saddle-point gradient $\zeta(x, y) = Qx + c - A^\top y \in \mathbb{R}^n$. -/
noncomputable def primalGrad : Fin n → ℝ := M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp
theorem primalGrad_def : M.primalGrad x y = M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp := by rfl
@[simp, grind =] lemma primalGrad_apply (i : Fin n) :
    M.primalGrad x y i = (M.Q *ᵥ x.ofLp) i + M.c i - (M.Aᵀ *ᵥ y.ofLp) i := by rfl

/-- Stationarity / reduced-cost violation vector $\mathbf{RCV}$. -/
noncomputable def reducedCostViol : Fin n → ℝ := fun i ↦
  let z := M.primalGrad x y i
  z - NeuralNetwork.relu z * boolInd (M.hasLower i) - min 0 z * boolInd (M.hasUpper i)
theorem reducedCostViol_def : M.reducedCostViol x y = fun i ↦
    let z := M.primalGrad x y i
    z - NeuralNetwork.relu z * boolInd (M.hasLower i) - min 0 z * boolInd (M.hasUpper i) := by rfl
@[simp, grind =] lemma reducedCostViol_apply (i : Fin n) : M.reducedCostViol x y i =
    M.primalGrad x y i - NeuralNetwork.relu (M.primalGrad x y i) * boolInd (M.hasLower i) -
      min 0 (M.primalGrad x y i) * boolInd (M.hasUpper i) := by rfl

/-- Reduced-cost vector $\mathbf{RC}_i = \mathrm{ReLU}(\zeta_i) \mathcal{I}_{l,i} +
\min(0, \zeta_i) \mathcal{I}_{u,i}$. -/
noncomputable def reducedCost : Fin n → ℝ := fun i ↦
  let z := M.primalGrad x y i
  NeuralNetwork.relu z * boolInd (M.hasLower i) + min 0 z * boolInd (M.hasUpper i)
theorem reducedCost_def : M.reducedCost x y = fun i ↦
    let z := M.primalGrad x y i
    NeuralNetwork.relu z * boolInd (M.hasLower i) + min 0 z * boolInd (M.hasUpper i) := by rfl
@[simp, grind =] lemma reducedCost_apply (i : Fin n) : M.reducedCost x y i =
    NeuralNetwork.relu (M.primalGrad x y i) * boolInd (M.hasLower i) +
      min 0 (M.primalGrad x y i) * boolInd (M.hasUpper i) := by rfl

/-- Canonical nonnegative lower-bound multiplier
$\lambda_i = \mathrm{ReLU}(\zeta_i) \mathcal{I}_{l,i}$. -/
noncomputable def canonicalLam : Fin n → ℝ :=
  fun i ↦ NeuralNetwork.relu (M.primalGrad x y i) * boolInd (M.hasLower i)
theorem canonicalLam_def : M.canonicalLam x y =
    fun i ↦ NeuralNetwork.relu (M.primalGrad x y i) * boolInd (M.hasLower i) := by rfl
@[simp, grind =] lemma canonicalLam_apply (i : Fin n) :
    M.canonicalLam x y i = NeuralNetwork.relu (M.primalGrad x y i) * boolInd (M.hasLower i) := by
  rfl

/-- Canonical nonnegative upper-bound multiplier $\mu_i = -\min(0, \zeta_i) \mathcal{I}_{u,i}$. -/
noncomputable def canonicalMu : Fin n → ℝ :=
  fun i ↦ -min 0 (M.primalGrad x y i) * boolInd (M.hasUpper i)
theorem canonicalMu_def : M.canonicalMu x y =
    fun i ↦ -min 0 (M.primalGrad x y i) * boolInd (M.hasUpper i) := by rfl
@[simp, grind =] lemma canonicalMu_apply (i : Fin n) :
    M.canonicalMu x y i = -min 0 (M.primalGrad x y i) * boolInd (M.hasUpper i) := by rfl

/-- Reduced-cost objective contribution $\mathbf{RCC}(x, y)$. -/
noncomputable def reducedCostContrib : ℝ :=
  (∑ i : Fin n, if 0 < M.reducedCost x y i then M.l i * M.reducedCost x y i else 0) +
    (∑ i : Fin n, if M.reducedCost x y i < 0 then M.u i * M.reducedCost x y i else 0)
theorem reducedCostContrib_def : M.reducedCostContrib x y =
    (∑ i : Fin n, if 0 < M.reducedCost x y i then M.l i * M.reducedCost x y i else 0) +
      (∑ i : Fin n, if M.reducedCost x y i < 0 then M.u i * M.reducedCost x y i else 0) := by rfl

/-- Primal variable bound violation vector $\mathbf{BV}$. -/
def boundsViol : Fin n → ℝ := fun i ↦
  NeuralNetwork.relu (M.l i - x i) * boolInd (M.hasLower i) +
    NeuralNetwork.relu (x i - M.u i) * boolInd (M.hasUpper i)
theorem boundsViol_def : M.boundsViol x = fun i ↦
    NeuralNetwork.relu (M.l i - x i) * boolInd (M.hasLower i) +
      NeuralNetwork.relu (x i - M.u i) * boolInd (M.hasUpper i) := by rfl
@[simp, grind =] lemma boundsViol_apply (i : Fin n) : M.boundsViol x i =
    NeuralNetwork.relu (M.l i - x i) * boolInd (M.hasLower i) +
      NeuralNetwork.relu (x i - M.u i) * boolInd (M.hasUpper i) := by rfl

/-- Repaired linear constraint violation vector $\mathbf{CV}$. -/
noncomputable def constraintsViol : Fin m → ℝ := fun j ↦
  let s := (M.A *ᵥ x.ofLp) j - M.b j; s - NeuralNetwork.relu s * boolInd (M.isIneq j)
theorem constraintsViol_def : M.constraintsViol x = fun j ↦
    let s := (M.A *ᵥ x.ofLp) j - M.b j; s - NeuralNetwork.relu s * boolInd (M.isIneq j) := by rfl
@[simp, grind =] lemma constraintsViol_apply (j : Fin m) : M.constraintsViol x j =
    ((M.A *ᵥ x.ofLp) j - M.b j) -
      NeuralNetwork.relu ((M.A *ᵥ x.ofLp) j - M.b j) * boolInd (M.isIneq j) := by rfl

/-- Literal displayed linear constraint residual
$((Ax)_j - b_j) + \mathrm{ReLU}(b_j - (Ax)_j) \mathcal{I}_{y,j}$. -/
noncomputable def literalConstraintsViol : Fin m → ℝ := fun j ↦
  let s := (M.A *ᵥ x.ofLp) j - M.b j; s + NeuralNetwork.relu (-s) * boolInd (M.isIneq j)
theorem literalConstraintsViol_def : M.literalConstraintsViol x = fun j ↦
    let s := (M.A *ᵥ x.ofLp) j - M.b j
    s + NeuralNetwork.relu (-s) * boolInd (M.isIneq j) := by rfl
@[simp, grind =] lemma literalConstraintsViol_apply (j : Fin m) : M.literalConstraintsViol x j =
    ((M.A *ᵥ x.ofLp) j - M.b j) +
      NeuralNetwork.relu (-((M.A *ᵥ x.ofLp) j - M.b j)) * boolInd (M.isIneq j) := by rfl

/-- Dual variable sign violation vector $\mathbf{DV}_j = \mathrm{ReLU}(-y_j)\mathcal{I}_{y,j}$. -/
def dualVarViol : Fin m → ℝ := fun j ↦ NeuralNetwork.relu (-y j) * boolInd (M.isIneq j)
theorem dualVarViol_def : M.dualVarViol y =
    fun j ↦ NeuralNetwork.relu (-y j) * boolInd (M.isIneq j) := by rfl
@[simp, grind =] lemma dualVarViol_apply (j : Fin m) :
    M.dualVarViol y j = NeuralNetwork.relu (-y j) * boolInd (M.isIneq j) := by rfl

/-- Surrogate dual objective $D(x, y) = b^\top y - \frac{1}{2} x^\top Q x$. -/
noncomputable def surrogateDualObj : ℝ :=
  M.b.ofLp ⬝ᵥ y.ofLp - (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (M.Q *ᵥ x.ofLp))
theorem surrogateDualObj_def : M.surrogateDualObj x y =
    M.b.ofLp ⬝ᵥ y.ofLp - (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (M.Q *ᵥ x.ofLp)) := by rfl

/-- Unnormalized primal-dual gap $r_{\mathrm{gap}}(x, y) = |P(x) - D(x, y) - \mathbf{RCC}(x, y)|$.
-/
noncomputable def primalDualGap : ℝ :=
  |M.primalObj x - M.surrogateDualObj x y - M.reducedCostContrib x y|
theorem primalDualGap_def : M.primalDualGap x y =
    |M.primalObj x - M.surrogateDualObj x y - M.reducedCostContrib x y| := by rfl
/-- Algebraic expansion $r_{\mathrm{gap}}(x, y) = |c^\top x - b^\top y + x^\top Q x -
\mathbf{RCC}(x, y)|$. -/
theorem primalDualGap_eq_abs : M.primalDualGap x y =
    |M.c.ofLp ⬝ᵥ x.ofLp - M.b.ofLp ⬝ᵥ y.ofLp + x.ofLp ⬝ᵥ (M.Q *ᵥ x.ofLp) -
      M.reducedCostContrib x y| := by
  rw [primalDualGap_def, primalObj_eq_inner, surrogateDualObj_def]; congr 1; ring

/-- Unnormalized $\ell_\infty$ primal feasibility residual
$r_{\mathrm{primal}}(x) = \|[\mathbf{BV}; \mathbf{CV}]\|_\infty$. -/
noncomputable def primalRes : ℝ := max ‖M.boundsViol x‖ ‖M.constraintsViol x‖
theorem primalRes_def : M.primalRes x = max ‖M.boundsViol x‖ ‖M.constraintsViol x‖ := by rfl

/-- Unnormalized $\ell_\infty$ dual stationarity/feasibility residual
$r_{\mathrm{dual}}(x, y) = \|[\mathbf{RCV}; \mathbf{DV}]\|_\infty$. -/
noncomputable def dualRes : ℝ := max ‖M.reducedCostViol x y‖ ‖M.dualVarViol y‖
theorem dualRes_def : M.dualRes x y = max ‖M.reducedCostViol x y‖ ‖M.dualVarViol y‖ := by rfl

/-- Relative $\ell_\infty$ primal residual $\widehat{r}_{\mathrm{primal}}(x)$. -/
noncomputable def relPrimalRes : ℝ := M.primalRes x / max ‖M.b.ofLp‖ ‖M.A *ᵥ x.ofLp‖
theorem relPrimalRes_def :
    M.relPrimalRes x = M.primalRes x / max ‖M.b.ofLp‖ ‖M.A *ᵥ x.ofLp‖ := by rfl
end KKTAndLoss

section RelativeResiduals
variable {n m : ℕ} (M : QPInstance n m) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
  (y : EuclideanSpace ℝ (Fin m))

/-- Relative $\ell_\infty$ dual residual $\widehat{r}_{\mathrm{dual}}(x, y)$. -/
noncomputable def relDualRes : ℝ :=
  M.dualRes x y / (ε + max ‖M.c.ofLp‖ (max ‖M.Q *ᵥ x.ofLp‖ ‖M.Aᵀ *ᵥ y.ofLp‖))
theorem relDualRes_def : M.relDualRes ε x y =
    M.dualRes x y / (ε + max ‖M.c.ofLp‖ (max ‖M.Q *ᵥ x.ofLp‖ ‖M.Aᵀ *ᵥ y.ofLp‖)) := by rfl

/-- Relative primal-dual gap residual $\widehat{r}_{\mathrm{gap}}(x, y)$. -/
noncomputable def relPrimalDualGap : ℝ :=
  M.primalDualGap x y / (ε + max (M.primalObj x) (M.surrogateDualObj x y))
theorem relPrimalDualGap_def : M.relPrimalDualGap ε x y =
    M.primalDualGap x y / (ε + max (M.primalObj x) (M.surrogateDualObj x y)) := by rfl

/-- KKT-informed unsupervised learning loss
$\mathcal{L}(\mathcal{M}, x, y) = \widehat{r}_{\mathrm{primal}}(x) +
\widehat{r}_{\mathrm{dual}}(x, y) + \widehat{r}_{\mathrm{gap}}(x, y)$. -/
noncomputable def unsupervisedKKTLoss : ℝ :=
  M.relPrimalRes x + M.relDualRes ε x y + M.relPrimalDualGap ε x y
theorem unsupervisedKKTLoss_def : M.unsupervisedKKTLoss ε x y =
    M.relPrimalRes x + M.relDualRes ε x y + M.relPrimalDualGap ε x y := by rfl
end RelativeResiduals

end QPInstance

end Papers.arxiv_2412_01051
