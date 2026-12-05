module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Yu Tian, Renaud
   Lambiotte, "Strong and Weak Random Walks on Signed Networks", arXiv:2406.08034 (v1),
   https://arxiv.org/abs/2406.08034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Signed Network Matrices and Unsigned Random Walks with Restart

This module formalizes the signed-network matrix decomposition, degree normalization, transition
matrices, Neumann resolvent series, unsigned discrete-time walk evolution, stationary distribution,
detailed balance, and unsigned random-walk-with-restart (RWR) similarity kernel from Section II of
Babul, Tian, and Lambiotte (`arXiv:2406.08034v1`), together with the `SimpleGraph` sign-matrix
constructors and Harary/Davis balance predicates from Section I.

## Main declarations

* `Papers.«arxiv-2406.08034».simpleSignedPosAdj`, `Papers.«arxiv-2406.08034».simpleSignedNegAdj`,
  `Papers.«arxiv-2406.08034».IsStronglyBalanced`, `Papers.«arxiv-2406.08034».IsWeaklyBalanced`:
  positive/negative adjacency matrices from a `SimpleGraph V` and edge-sign predicate, and
  strong/weak balance predicates.
* `Papers.«arxiv-2406.08034».signedAdj`, `Papers.«arxiv-2406.08034».unsignedAdj`,
  `Papers.«arxiv-2406.08034».nodeDeg`, `Papers.«arxiv-2406.08034».degMat`: signed and unsigned
  adjacency matrices $A_s = A_+ - A_-$, $A_u = A_+ + A_-$, node degrees $k_i = \sum_j A_{u;ij}$,
  and diagonal degree matrix $K$.
* `Papers.«arxiv-2406.08034».unsignedTrans`, `Papers.«arxiv-2406.08034».posTrans`,
  `Papers.«arxiv-2406.08034».negTrans`, `Papers.«arxiv-2406.08034».signedTrans`: row-normalized
  transition matrices $T_u = K^{-1} A_u$, $T_+ = K^{-1} A_+$, $T_- = K^{-1} A_-$, and
  $T_s = K^{-1} A_s$.
* `Papers.«arxiv-2406.08034».isStochasticMatrix_unsignedTrans`,
  `Papers.«arxiv-2406.08034».unsignedTrans_mem_rowStochastic`: row-stochasticity of $T_u$ when
  every node has positive degree.
* `Papers.«arxiv-2406.08034».neumannSeries`,
  `Papers.«arxiv-2406.08034».inv_one_sub_smul_eq_neumannSeries`: entrywise Neumann series
  $\sum_{m=0}^\infty p^m M^m = (I - p M)^{-1}$ for row-substochastic matrices
  `M.IsRowSubstochastic` and $0 \le p < 1$.
* `Papers.«arxiv-2406.08034».unsignedWalkStep`, `Papers.«arxiv-2406.08034».unsignedWalkIter`,
  `Papers.«arxiv-2406.08034».unsignedRwrStationary`, `Papers.«arxiv-2406.08034».unsignedRwrKernel`,
  `Papers.«arxiv-2406.08034».unsignedRwrKernel_eq_neumann`,
  `Papers.«arxiv-2406.08034».unsignedRwrKernel_isSymm`,
  `Papers.«arxiv-2406.08034».sum_unsignedRwrKernel_row`,
  `Papers.«arxiv-2406.08034».unsignedStationaryDist`,
  `Papers.arxiv_2406_08034.detailedBalance_unsignedTrans`: discrete-time walk evolution (Eq. 1),
  RWR stationary vector $\mathbf{n}_i = (1 - p)\mathbf{e}_i (I - p T_u)^{-1}$ (Eq. 2), similarity
  matrix $\kappa(p) = (1 - p) K (I - p T_u)^{-1}$ (Eqs. 3–5), symmetry, row sums, stationary
  distribution $\pi_i = k_i / \sum_j k_j$, and detailed balance.

## Source correspondence

* `main-new.tex`, Section I (lines 92–95): `simpleSignedPosAdj`, `simpleSignedNegAdj`,
  `IsStronglyBalanced`, `IsWeaklyBalanced`, `IsStronglyBalanced.isWeaklyBalanced`.
* `main-new.tex`, Section II (lines 99–135), Equations (1)–(5):
  `signedAdj`, `unsignedAdj`, `nodeDeg`, `degMat`, `unsignedTrans`,
  `isStochasticMatrix_unsignedTrans`, `unsignedWalkStep`, `unsignedWalkIter`,
  `unsignedRwrStationary`, `unsignedRwrKernel`, `unsignedRwrKernel_eq_neumann`,
  `unsignedRwrKernel_isSymm`, `sum_unsignedRwrKernel_row`, `unsignedStationaryDist`,
  `unsignedStationaryDist_vecMul_unsignedTrans`, `detailedBalance_unsignedTrans`.
-/

public section

open Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2406_08034

section GraphBridge

/-- Positive adjacency matrix $A_+ \in \mathbb{R}^{V \times V}$ induced by a `SimpleGraph V`
and an edge-sign predicate `isPos : V → V → Prop` (`True` for positive edges, `False` for
negative edges). -/
noncomputable def simpleSignedPosAdj {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ by
    classical
    exact if G.Adj i j ∧ isPos i j then 1 else 0

/-- Definitional formula for `simpleSignedPosAdj`. -/
lemma simpleSignedPosAdj_def {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) :
    simpleSignedPosAdj G isPos = Matrix.of fun i j ↦ by
      classical
      exact if G.Adj i j ∧ isPos i j then 1 else 0 := by rfl

/-- Entrywise evaluation of `simpleSignedPosAdj`. -/
@[simp, grind =]
lemma simpleSignedPosAdj_apply {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop)
    [DecidableRel G.Adj] [DecidableRel isPos] (i j : V) :
    simpleSignedPosAdj G isPos i j = if G.Adj i j ∧ isPos i j then 1 else 0 := by
  simp only [simpleSignedPosAdj_def, Matrix.of_apply]
  by_cases h : G.Adj i j ∧ isPos i j <;> simp [h]

/-- Negative adjacency matrix $A_- \in \mathbb{R}^{V \times V}$ induced by a `SimpleGraph V`
and an edge-sign predicate `isPos : V → V → Prop`. -/
noncomputable def simpleSignedNegAdj {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ by
    classical
    exact if G.Adj i j ∧ ¬isPos i j then 1 else 0

/-- Definitional formula for `simpleSignedNegAdj`. -/
lemma simpleSignedNegAdj_def {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) :
    simpleSignedNegAdj G isPos = Matrix.of fun i j ↦ by
      classical
      exact if G.Adj i j ∧ ¬isPos i j then 1 else 0 := by rfl

/-- Entrywise evaluation of `simpleSignedNegAdj`. -/
@[simp, grind =]
lemma simpleSignedNegAdj_apply {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop)
    [DecidableRel G.Adj] [DecidableRel isPos] (i j : V) :
    simpleSignedNegAdj G isPos i j = if G.Adj i j ∧ ¬isPos i j then 1 else 0 := by
  simp only [simpleSignedNegAdj_def, Matrix.of_apply]
  by_cases h : G.Adj i j ∧ ¬isPos i j <;> simp [h]

/-- Entrywise nonnegativity of `simpleSignedPosAdj`. -/
theorem simpleSignedPosAdj_nonneg {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop)
    (i j : V) : 0 ≤ simpleSignedPosAdj G isPos i j := by
  classical
  simp only [simpleSignedPosAdj_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Entrywise nonnegativity of `simpleSignedNegAdj`. -/
theorem simpleSignedNegAdj_nonneg {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop)
    (i j : V) : 0 ≤ simpleSignedNegAdj G isPos i j := by
  classical
  simp only [simpleSignedNegAdj_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Disjoint edge support of `simpleSignedPosAdj` and `simpleSignedNegAdj`. -/
theorem simpleSigned_disjoint {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) (i j : V) :
    simpleSignedPosAdj G isPos i j = 0 ∨ simpleSignedNegAdj G isPos i j = 0 := by
  classical
  simp only [simpleSignedPosAdj_def, simpleSignedNegAdj_def, Matrix.of_apply]
  by_cases h : G.Adj i j ∧ isPos i j
  · right
    simp [h.2]
  · left
    simp [h]

/-- Symmetry of `simpleSignedPosAdj` when `isPos` is symmetric on adjacent vertices. -/
theorem simpleSignedPosAdj_isSymm {V : Type*} (G : SimpleGraph V) {isPos : V → V → Prop}
    (hsym : ∀ ⦃i j⦄, G.Adj i j → (isPos i j ↔ isPos j i)) :
    (simpleSignedPosAdj G isPos).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, simpleSignedPosAdj_def, Matrix.of_apply]
  by_cases hadj : G.Adj j i
  · have hiff := hsym hadj
    simp [hadj, hadj.symm, hiff]
  · have hadj' : ¬G.Adj i j := fun h ↦ hadj h.symm
    simp [hadj, hadj']

/-- Symmetry of `simpleSignedNegAdj` when `isPos` is symmetric on adjacent vertices. -/
theorem simpleSignedNegAdj_isSymm {V : Type*} (G : SimpleGraph V) {isPos : V → V → Prop}
    (hsym : ∀ ⦃i j⦄, G.Adj i j → (isPos i j ↔ isPos j i)) :
    (simpleSignedNegAdj G isPos).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, simpleSignedNegAdj_def, Matrix.of_apply]
  by_cases hadj : G.Adj j i
  · have hiff := hsym hadj
    simp [hadj, hadj.symm, hiff]
  · have hadj' : ¬G.Adj i j := fun h ↦ hadj h.symm
    simp [hadj, hadj']

/-- The sum of `simpleSignedPosAdj` and `simpleSignedNegAdj` equals `G.adjMatrix ℝ`. -/
theorem simpleSignedPosAdj_add_negAdj {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop)
    [DecidableRel G.Adj] :
    simpleSignedPosAdj G isPos + simpleSignedNegAdj G isPos = G.adjMatrix ℝ := by
  classical
  ext i j
  simp only [Matrix.add_apply, simpleSignedPosAdj_def, simpleSignedNegAdj_def, Matrix.of_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases hadj : G.Adj i j <;> by_cases hpos : isPos i j <;> simp [hadj, hpos]

/-- Strong structural balance (Harary): `G` admits a 2-coloring `σ : V → Bool` such that every
edge inside a color class is positive (`isPos i j`) and every edge between distinct color classes
is negative (`¬isPos i j`). -/
def IsStronglyBalanced {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) : Prop :=
  ∃ σ : V → Bool, ∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ σ i = σ j)

/-- Unfolding equivalence for `IsStronglyBalanced`. -/
theorem isStronglyBalanced_iff {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) :
    IsStronglyBalanced G isPos ↔
      ∃ σ : V → Bool, ∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ σ i = σ j) :=
  Iff.rfl

/-- Weak structural balance (Davis): `G` admits a cluster partition `c : V → ℕ` such that every
edge inside a cluster is positive (`isPos i j`) and every edge between distinct clusters is
negative (`¬isPos i j`). -/
def IsWeaklyBalanced {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) : Prop :=
  ∃ c : V → ℕ, ∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ c i = c j)

/-- Unfolding equivalence for `IsWeaklyBalanced`. -/
theorem isWeaklyBalanced_iff {V : Type*} (G : SimpleGraph V) (isPos : V → V → Prop) :
    IsWeaklyBalanced G isPos ↔
      ∃ c : V → ℕ, ∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ c i = c j) :=
  Iff.rfl

/-- Every strongly balanced signed graph is weakly balanced (with at most 2 clusters). -/
theorem IsStronglyBalanced.isWeaklyBalanced {V : Type*} {G : SimpleGraph V}
    {isPos : V → V → Prop} (h : IsStronglyBalanced G isPos) :
    IsWeaklyBalanced G isPos := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun v ↦ if σ v then 1 else 0, fun i j hadj ↦ ?_⟩
  rw [hσ hadj]
  cases hi : σ i <;> cases hj : σ j <;> simp [hi, hj]

end GraphBridge

section Matrices

variable {V : Type*}

/-- Signed adjacency matrix $A_s = A_+ - A_-$. -/
def signedAdj (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ := Apos - Aneg

/-- Definitional formula for `signedAdj`. -/
lemma signedAdj_def (Apos Aneg : Matrix V V ℝ) : signedAdj Apos Aneg = Apos - Aneg := by rfl

/-- Entrywise evaluation of `signedAdj`. -/
@[simp, grind =]
lemma signedAdj_apply (Apos Aneg : Matrix V V ℝ) (i j : V) :
    signedAdj Apos Aneg i j = Apos i j - Aneg i j := by rfl

/-- Unsigned adjacency matrix $A_u = A_+ + A_-$. -/
def unsignedAdj (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ := Apos + Aneg

/-- Definitional formula for `unsignedAdj`. -/
lemma unsignedAdj_def (Apos Aneg : Matrix V V ℝ) : unsignedAdj Apos Aneg = Apos + Aneg := by rfl

/-- Entrywise evaluation of `unsignedAdj`. -/
@[simp, grind =]
lemma unsignedAdj_apply (Apos Aneg : Matrix V V ℝ) (i j : V) :
    unsignedAdj Apos Aneg i j = Apos i j + Aneg i j := by rfl

section DegTrans

variable [Fintype V]

/-- Total degree $k_i = \sum_j A_{u;ij}$ of node `i` in the unsigned graph. -/
def nodeDeg (Apos Aneg : Matrix V V ℝ) (i : V) : ℝ := ∑ j, unsignedAdj Apos Aneg i j

/-- Definitional formula for `nodeDeg`. -/
lemma nodeDeg_def (Apos Aneg : Matrix V V ℝ) (i : V) :
    nodeDeg Apos Aneg i = ∑ j, (Apos i j + Aneg i j) := by rfl

/-- When $A_+$ and $A_-$ are nonnegative with disjoint support, $k_i = \sum_j |A_{s;ij}|$. -/
theorem nodeDeg_eq_sum_abs_signedAdj {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hdisj : ∀ i j, Apos i j = 0 ∨ Aneg i j = 0) (i : V) :
    nodeDeg Apos Aneg i = ∑ j, |signedAdj Apos Aneg i j| := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hdisj i j with h0 | h0
  · simp [unsignedAdj_apply, signedAdj_apply, h0, abs_of_nonneg (hneg i j)]
  · simp [unsignedAdj_apply, signedAdj_apply, h0, abs_of_nonneg (hpos i j)]

/-- Diagonal degree matrix $K_{ij} = k_i \delta_{ij}$. -/
def degMat [DecidableEq V] (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (nodeDeg Apos Aneg)

/-- Definitional formula for `degMat`. -/
lemma degMat_def [DecidableEq V] (Apos Aneg : Matrix V V ℝ) :
    degMat Apos Aneg = Matrix.diagonal (nodeDeg Apos Aneg) := by rfl

/-- Entrywise evaluation of `degMat`. -/
@[simp, grind =]
lemma degMat_apply [DecidableEq V] (Apos Aneg : Matrix V V ℝ) (i j : V) :
    degMat Apos Aneg i j = if i = j then nodeDeg Apos Aneg i else 0 := by
  rw [degMat_def, Matrix.diagonal_apply]

/-- Unsigned random-walk transition matrix $T_{u;ij} = A_{u;ij} / k_i$. -/
noncomputable def unsignedTrans (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ unsignedAdj Apos Aneg i j / nodeDeg Apos Aneg i

/-- Definitional formula for `unsignedTrans`. -/
lemma unsignedTrans_def (Apos Aneg : Matrix V V ℝ) :
    unsignedTrans Apos Aneg = Matrix.of fun i j ↦ unsignedAdj Apos Aneg i j / nodeDeg Apos Aneg i :=
  by rfl

/-- Entrywise evaluation of `unsignedTrans`. -/
@[simp, grind =]
lemma unsignedTrans_apply (Apos Aneg : Matrix V V ℝ) (i j : V) :
    unsignedTrans Apos Aneg i j = unsignedAdj Apos Aneg i j / nodeDeg Apos Aneg i := by rfl

/-- Positive-edge transition matrix $T_{+;ij} = A_{+;ij} / k_i$. -/
noncomputable def posTrans (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ Apos i j / nodeDeg Apos Aneg i

/-- Definitional formula for `posTrans`. -/
lemma posTrans_def (Apos Aneg : Matrix V V ℝ) :
    posTrans Apos Aneg = Matrix.of fun i j ↦ Apos i j / nodeDeg Apos Aneg i := by rfl

/-- Entrywise evaluation of `posTrans`. -/
@[simp, grind =]
lemma posTrans_apply (Apos Aneg : Matrix V V ℝ) (i j : V) :
    posTrans Apos Aneg i j = Apos i j / nodeDeg Apos Aneg i := by rfl

/-- Negative-edge transition matrix $T_{-;ij} = A_{-;ij} / k_i$. -/
noncomputable def negTrans (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ Aneg i j / nodeDeg Apos Aneg i

/-- Definitional formula for `negTrans`. -/
lemma negTrans_def (Apos Aneg : Matrix V V ℝ) :
    negTrans Apos Aneg = Matrix.of fun i j ↦ Aneg i j / nodeDeg Apos Aneg i := by rfl

/-- Entrywise evaluation of `negTrans`. -/
@[simp, grind =]
lemma negTrans_apply (Apos Aneg : Matrix V V ℝ) (i j : V) :
    negTrans Apos Aneg i j = Aneg i j / nodeDeg Apos Aneg i := by rfl

/-- Signed transition matrix $T_{s;ij} = A_{s;ij} / k_i$. -/
noncomputable def signedTrans (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ signedAdj Apos Aneg i j / nodeDeg Apos Aneg i

/-- Definitional formula for `signedTrans`. -/
lemma signedTrans_def (Apos Aneg : Matrix V V ℝ) :
    signedTrans Apos Aneg = Matrix.of fun i j ↦ signedAdj Apos Aneg i j / nodeDeg Apos Aneg i :=
  by rfl

/-- Entrywise evaluation of `signedTrans`. -/
@[simp, grind =]
lemma signedTrans_apply (Apos Aneg : Matrix V V ℝ) (i j : V) :
    signedTrans Apos Aneg i j = signedAdj Apos Aneg i j / nodeDeg Apos Aneg i := by rfl

/-- Decomposition $T_u = T_+ + T_-$. -/
theorem posTrans_add_negTrans (Apos Aneg : Matrix V V ℝ) :
    posTrans Apos Aneg + negTrans Apos Aneg = unsignedTrans Apos Aneg := by
  ext i j
  simp [add_div]

/-- Decomposition $T_s = T_+ - T_-$. -/
theorem posTrans_sub_negTrans (Apos Aneg : Matrix V V ℝ) :
    posTrans Apos Aneg - negTrans Apos Aneg = signedTrans Apos Aneg := by
  ext i j
  simp [sub_div]

/-- Matrix identity $K T_u = A_u$ when all degrees are nonzero. -/
theorem degMat_mul_unsignedTrans [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    degMat Apos Aneg * unsignedTrans Apos Aneg = unsignedAdj Apos Aneg := by
  ext i j
  simp [degMat_def, Matrix.diagonal_mul, mul_div_cancel₀ _ (hk i)]

/-- Matrix identity $K T_s = A_s$ when all degrees are nonzero. -/
theorem degMat_mul_signedTrans [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    degMat Apos Aneg * signedTrans Apos Aneg = signedAdj Apos Aneg := by
  ext i j
  simp [degMat_def, Matrix.diagonal_mul, mul_div_cancel₀ _ (hk i)]

private lemma inv_degMat_eq [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    (degMat Apos Aneg)⁻¹ = Matrix.diagonal fun i ↦ (nodeDeg Apos Aneg i)⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [degMat_def, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_inv_cancel₀ (hk i)]
    · simp [h])

/-- Matrix identity $T_u = K^{-1} A_u$ when all degrees are nonzero. -/
theorem unsignedTrans_eq_inv_degMat_mul [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    unsignedTrans Apos Aneg = (degMat Apos Aneg)⁻¹ * unsignedAdj Apos Aneg := by
  ext i j
  rw [inv_degMat_eq hk, Matrix.diagonal_mul, unsignedTrans_apply, div_eq_inv_mul]

/-- Matrix identity $T_+ = K^{-1} A_+$ when all degrees are nonzero. -/
theorem posTrans_eq_inv_degMat_mul [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    posTrans Apos Aneg = (degMat Apos Aneg)⁻¹ * Apos := by
  ext i j
  rw [inv_degMat_eq hk, Matrix.diagonal_mul, posTrans_apply, div_eq_inv_mul]

/-- Matrix identity $T_- = K^{-1} A_-$ when all degrees are nonzero. -/
theorem negTrans_eq_inv_degMat_mul [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    negTrans Apos Aneg = (degMat Apos Aneg)⁻¹ * Aneg := by
  ext i j
  rw [inv_degMat_eq hk, Matrix.diagonal_mul, negTrans_apply, div_eq_inv_mul]

/-- Matrix identity $T_s = K^{-1} A_s$ when all degrees are nonzero. -/
theorem signedTrans_eq_inv_degMat_mul [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    signedTrans Apos Aneg = (degMat Apos Aneg)⁻¹ * signedAdj Apos Aneg := by
  ext i j
  rw [inv_degMat_eq hk, Matrix.diagonal_mul, signedTrans_apply, div_eq_inv_mul]

/-- When $A_+$ and $A_-$ are entrywise nonnegative and every node has positive degree, the
unsigned transition matrix $T_u$ is row-stochastic (`ProbabilityTheory.IsStochasticMatrix`). -/
theorem isStochasticMatrix_unsignedTrans {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    IsStochasticMatrix (unsignedTrans Apos Aneg) := by
  refine ⟨fun i j ↦ div_nonneg (add_nonneg (hpos i j) (hneg i j)) (le_of_lt (hk i)), fun i ↦ ?_⟩
  simp only [unsignedTrans_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (hk i))

/-- Membership of `unsignedTrans` in Mathlib's `Matrix.rowStochastic ℝ V`. -/
theorem unsignedTrans_mem_rowStochastic [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    unsignedTrans Apos Aneg ∈ rowStochastic ℝ V :=
  (isStochasticMatrix_iff_mem_rowStochastic _).mp
    (isStochasticMatrix_unsignedTrans hpos hneg hk)

/-- The positive-edge transition matrix $T_+$ is row-substochastic (`Matrix.IsRowSubstochastic`)
when $A_+, A_- \ge 0$ and every node has positive degree. -/
theorem isRowSubstochastic_posTrans {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    (posTrans Apos Aneg).IsRowSubstochastic := by
  have hTu := isStochasticMatrix_unsignedTrans hpos hneg hk
  refine ⟨fun i j ↦ div_nonneg (hpos i j) (le_of_lt (hk i)), fun i ↦ ?_⟩
  calc ∑ j : V, posTrans Apos Aneg i j
      ≤ ∑ j : V, unsignedTrans Apos Aneg i j := by
        refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ (le_of_lt (hk i))
        rw [unsignedAdj_apply]
        linarith [hneg i j]
    _ = 1 := hTu.2 i

end DegTrans

end Matrices

section Neumann

variable {S : Type*} [Fintype S]

/-- Every row-stochastic matrix is row-substochastic (`Matrix.IsRowSubstochastic`). -/
theorem isRowSubstochastic_of_isStochasticMatrix {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) : M.IsRowSubstochastic :=
  ⟨hM.1, fun i ↦ le_of_eq (hM.2 i)⟩

/-- Powers of a row-stochastic matrix remain row-stochastic. -/
theorem isStochasticMatrix_pow [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) : ∀ t : ℕ, IsStochasticMatrix (M ^ t)
  | 0 => ⟨fun i j ↦ by by_cases h : i = j <;> simp [h],
      fun i ↦ by simp [Matrix.one_apply]⟩
  | t + 1 => by
    have ih := isStochasticMatrix_pow hM t
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih.1 i k) (hM.1 k j)
    · rw [pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ k : S, ∑ j : S, (M ^ t) i k * M k j
          = ∑ k : S, (M ^ t) i k * ∑ j : S, M k j := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k : S, (M ^ t) i k * 1 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hM.2 k]
        _ = 1 := by simpa using ih.2 i

/-- Entrywise Neumann series $\sum_{t=0}^\infty p^t M^t$ on a finite state space `S`. -/
noncomputable def neumannSeries [DecidableEq S] (M : Matrix S S ℝ) (p : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ ∑' t : ℕ, p ^ t * (M ^ t) i j

/-- Definitional formula for `neumannSeries`. -/
lemma neumannSeries_def [DecidableEq S] (M : Matrix S S ℝ) (p : ℝ) :
    neumannSeries M p = Matrix.of fun i j ↦ ∑' t : ℕ, p ^ t * (M ^ t) i j := by rfl

/-- Entrywise evaluation of `neumannSeries`. -/
@[simp, grind =]
lemma neumannSeries_apply [DecidableEq S] (M : Matrix S S ℝ) (p : ℝ) (i j : S) :
    neumannSeries M p i j = ∑' t : ℕ, p ^ t * (M ^ t) i j := by rfl

/-- Entrywise summability of $\sum_{t=0}^\infty p^t (M^t)_{ij}$ for row-substochastic `M` and
$0 \le p < 1$. -/
theorem summable_neumannSeries_entry [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M.IsRowSubstochastic) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (i j : S) :
    Summable fun t : ℕ ↦ p ^ t * (M ^ t) i j :=
  Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hp₀ t) ((hM.pow t).nonneg i j))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hp₀ t) ((hM.pow t).le_one i j))
    (summable_geometric_of_lt_one hp₀ hp₁)

/-- Left resolvent identity $(I - p M) \sum_{t=0}^\infty p^t M^t = I$ for row-substochastic `M`
and $0 \le p < 1$. -/
theorem one_sub_smul_mul_neumannSeries [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M.IsRowSubstochastic) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (1 - p • M) * neumannSeries M p = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  have hsum := summable_neumannSeries_entry hM hp₀ hp₁ i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    neumannSeries_apply]
  have htail : p * ∑ k, M i k * (∑' t : ℕ, p ^ t * (M ^ t) k j) =
      ∑' t : ℕ, p ^ (t + 1) * (M ^ (t + 1)) i j := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : S, p * (M i k * ∑' t : ℕ, p ^ t * (M ^ t) k j) =
        ∑' t : ℕ, p * M i k * (p ^ t * (M ^ t) k j) := fun _ ↦ by
      rw [← mul_assoc, ← tsum_mul_left]
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum
      (fun k _ ↦ (summable_neumannSeries_entry hM hp₀ hp₁ k j).mul_left _)]
    refine tsum_congr fun t ↦ ?_
    rw [pow_succ', pow_succ', Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htail, hsum.tsum_eq_zero_add]
  simp [pow_zero]

/-- Exact inverse formula $(I - p M)^{-1} = \sum_{t=0}^\infty p^t M^t$ for row-substochastic `M`
and $0 \le p < 1$. -/
theorem inv_one_sub_smul_eq_neumannSeries [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M.IsRowSubstochastic) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (1 - p • M)⁻¹ = neumannSeries M p :=
  Matrix.inv_eq_right_inv (one_sub_smul_mul_neumannSeries hM hp₀ hp₁)

/-- Entrywise nonnegativity of $(I - p M)^{-1}$ for row-substochastic `M` and $0 \le p < 1$. -/
theorem inv_one_sub_smul_nonneg_of_substochastic [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M.IsRowSubstochastic) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (i j : S) :
    0 ≤ (1 - p • M)⁻¹ i j := by
  rw [inv_one_sub_smul_eq_neumannSeries hM hp₀ hp₁, neumannSeries_apply]
  exact tsum_nonneg fun t ↦
    mul_nonneg (pow_nonneg hp₀ t) ((hM.pow t).nonneg i j)

end Neumann

section UnsignedRWR

variable {V : Type*} [Fintype V]

/-- Single-step discrete-time unsigned random-walk update $n_j(t+1) = \sum_i n_i(t) T_{u;ij}$
(Eq. 1). -/
noncomputable def unsignedWalkStep (Apos Aneg : Matrix V V ℝ) (n : V → ℝ) : V → ℝ :=
  n ᵥ* unsignedTrans Apos Aneg

/-- Definitional formula for `unsignedWalkStep`. -/
lemma unsignedWalkStep_def (Apos Aneg : Matrix V V ℝ) (n : V → ℝ) :
    unsignedWalkStep Apos Aneg n = n ᵥ* unsignedTrans Apos Aneg := by rfl

/-- Entrywise evaluation of `unsignedWalkStep`: $n_j(t+1) = \sum_i n_i(t) T_{u;ij}$. -/
@[simp, grind =]
lemma unsignedWalkStep_apply (Apos Aneg : Matrix V V ℝ) (n : V → ℝ) (j : V) :
    unsignedWalkStep Apos Aneg n j = ∑ i : V, n i * unsignedTrans Apos Aneg i j := by rfl

/-- Multi-step unsigned random walk distribution $n(t)$ starting from `n₀`. -/
noncomputable def unsignedWalkIter (Apos Aneg : Matrix V V ℝ) (n₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => n₀
  | t + 1 => unsignedWalkStep Apos Aneg (unsignedWalkIter Apos Aneg n₀ t)

/-- Closed form $n(t) = n(0) T_u^t$ for the discrete-time unsigned random walk. -/
theorem unsignedWalkIter_eq_vecMul_pow [DecidableEq V] (Apos Aneg : Matrix V V ℝ) (n₀ : V → ℝ) :
    ∀ t : ℕ, unsignedWalkIter Apos Aneg n₀ t = n₀ ᵥ* unsignedTrans Apos Aneg ^ t
  | 0 => by simp [unsignedWalkIter]
  | t + 1 => by
    rw [unsignedWalkIter, unsignedWalkStep_def, unsignedWalkIter_eq_vecMul_pow Apos Aneg n₀ t,
      Matrix.vecMul_vecMul, ← pow_succ]

variable [DecidableEq V]

/-- Stationary distribution $\mathbf{n}_i = (1 - p)\mathbf{e}_i (I - p T_u)^{-1}$ of an unsigned
random walk with restart pinned at node `i` with continuation probability `p`. -/
noncomputable def unsignedRwrStationary (Apos Aneg : Matrix V V ℝ) (p : ℝ) (i : V) : V → ℝ :=
  (1 - p) • (Pi.single i (1 : ℝ) ᵥ* (1 - p • unsignedTrans Apos Aneg)⁻¹)

/-- Definitional formula for `unsignedRwrStationary`. -/
lemma unsignedRwrStationary_def (Apos Aneg : Matrix V V ℝ) (p : ℝ) (i : V) :
    unsignedRwrStationary Apos Aneg p i =
      (1 - p) • (Pi.single i (1 : ℝ) ᵥ* (1 - p • unsignedTrans Apos Aneg)⁻¹) := by rfl

/-- Entrywise evaluation of `unsignedRwrStationary`. -/
@[simp, grind =]
lemma unsignedRwrStationary_apply (Apos Aneg : Matrix V V ℝ) (p : ℝ) (i j : V) :
    unsignedRwrStationary Apos Aneg p i j =
      (1 - p) * ((1 - p • unsignedTrans Apos Aneg)⁻¹ i j) := by
  simp [unsignedRwrStationary_def]

/-- Unsigned random-walk-with-restart similarity matrix
$\kappa(p) = (1 - p) K (I - p T_u)^{-1}$. -/
noncomputable def unsignedRwrKernel (Apos Aneg : Matrix V V ℝ) (p : ℝ) : Matrix V V ℝ :=
  (1 - p) • (degMat Apos Aneg * (1 - p • unsignedTrans Apos Aneg)⁻¹)

/-- Definitional formula for `unsignedRwrKernel`. -/
lemma unsignedRwrKernel_def (Apos Aneg : Matrix V V ℝ) (p : ℝ) :
    unsignedRwrKernel Apos Aneg p =
      (1 - p) • (degMat Apos Aneg * (1 - p • unsignedTrans Apos Aneg)⁻¹) := by rfl

/-- Entrywise evaluation of `unsignedRwrKernel` (Eq. 4). -/
@[simp, grind =]
lemma unsignedRwrKernel_apply (Apos Aneg : Matrix V V ℝ) (p : ℝ) (i j : V) :
    unsignedRwrKernel Apos Aneg p i j =
      (1 - p) * nodeDeg Apos Aneg i * (1 - p • unsignedTrans Apos Aneg)⁻¹ i j := by
  simp [unsignedRwrKernel_def, degMat_def, Matrix.diagonal_mul]
  ring

/-- Neumann-series expansion $\kappa(p) = (1 - p) K \sum_{m=0}^\infty p^m T_u^m$ for a stochastic
unsigned transition matrix and $0 \le p < 1$. -/
theorem unsignedRwrKernel_eq_neumann {Apos Aneg : Matrix V V ℝ}
    (hTu : IsStochasticMatrix (unsignedTrans Apos Aneg))
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    unsignedRwrKernel Apos Aneg p =
      (1 - p) • (degMat Apos Aneg * neumannSeries (unsignedTrans Apos Aneg) p) := by
  rw [unsignedRwrKernel_def,
    inv_one_sub_smul_eq_neumannSeries (isRowSubstochastic_of_isStochasticMatrix hTu) hp₀ hp₁]

/-- At $p = 0$, the unsigned RWR kernel reduces to the diagonal degree matrix $\kappa(0) = K$. -/
theorem unsignedRwrKernel_zero (Apos Aneg : Matrix V V ℝ) :
    unsignedRwrKernel Apos Aneg 0 = degMat Apos Aneg := by
  simp [unsignedRwrKernel_def]

private lemma isSymm_degMat_mul_unsignedTrans_pow {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    ∀ m : ℕ, (degMat Apos Aneg * unsignedTrans Apos Aneg ^ m).IsSymm
  | 0 => by
    rw [pow_zero, Matrix.mul_one, degMat_def]
    exact Matrix.isSymm_diagonal _
  | m + 1 => by
    have ih := isSymm_degMat_mul_unsignedTrans_pow hsymm hk m
    have hKT : degMat Apos Aneg * unsignedTrans Apos Aneg = unsignedAdj Apos Aneg :=
      degMat_mul_unsignedTrans hk
    have hKsym : (degMat Apos Aneg)ᵀ = degMat Apos Aneg := by
      rw [degMat_def]
      exact (Matrix.isSymm_diagonal (nodeDeg Apos Aneg)).eq
    have hcomm : degMat Apos Aneg * unsignedTrans Apos Aneg ^ (m + 1) =
        (unsignedTrans Apos Aneg)ᵀ * (degMat Apos Aneg * unsignedTrans Apos Aneg ^ m) := by
      calc degMat Apos Aneg * unsignedTrans Apos Aneg ^ (m + 1)
          = degMat Apos Aneg * (unsignedTrans Apos Aneg * unsignedTrans Apos Aneg ^ m) := by
            rw [pow_succ']
        _ = (degMat Apos Aneg * unsignedTrans Apos Aneg) * unsignedTrans Apos Aneg ^ m := by
            rw [Matrix.mul_assoc]
        _ = (unsignedAdj Apos Aneg)ᵀ * unsignedTrans Apos Aneg ^ m := by rw [hKT, hsymm.eq]
        _ = (degMat Apos Aneg * unsignedTrans Apos Aneg)ᵀ * unsignedTrans Apos Aneg ^ m := by
            rw [hKT]
        _ = (unsignedTrans Apos Aneg)ᵀ *
              ((degMat Apos Aneg)ᵀ * unsignedTrans Apos Aneg ^ m) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (unsignedTrans Apos Aneg)ᵀ * (degMat Apos Aneg * unsignedTrans Apos Aneg ^ m) := by
            rw [hKsym]
    rw [Matrix.IsSymm, hcomm, Matrix.transpose_mul, Matrix.transpose_transpose, ih.eq,
      Matrix.mul_assoc, ← pow_succ]
    exact hcomm

/-- Symmetry of the unsigned RWR similarity matrix $\kappa(p)^{\mathsf{T}} = \kappa(p)$ for any
symmetric network ($A_u^{\mathsf{T}} = A_u$) with positive degrees and $0 \le p < 1$. -/
theorem unsignedRwrKernel_isSymm {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm)
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (unsignedRwrKernel Apos Aneg p).IsSymm := by
  have hTu := isStochasticMatrix_unsignedTrans hpos hneg hk
  rw [unsignedRwrKernel_eq_neumann hTu hp₀ hp₁]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, degMat_def,
    Matrix.diagonal_mul]
  congr 1
  simp only [neumannSeries_apply]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hsym_m := isSymm_degMat_mul_unsignedTrans_pow hsymm (fun v ↦ ne_of_gt (hk v)) m
  have hentry : (degMat Apos Aneg * unsignedTrans Apos Aneg ^ m) j i =
      (degMat Apos Aneg * unsignedTrans Apos Aneg ^ m) i j :=
    congrFun (congrFun hsym_m.eq i) j
  simp only [degMat_def, Matrix.diagonal_mul] at hentry
  calc nodeDeg Apos Aneg j * (p ^ m * (unsignedTrans Apos Aneg ^ m) j i)
      = p ^ m * (nodeDeg Apos Aneg j * (unsignedTrans Apos Aneg ^ m) j i) := by ring
    _ = p ^ m * (nodeDeg Apos Aneg i * (unsignedTrans Apos Aneg ^ m) i j) := by rw [hentry]
    _ = nodeDeg Apos Aneg i * (p ^ m * (unsignedTrans Apos Aneg ^ m) i j) := by ring

/-- Row-sum identity $\sum_j \kappa_{ij}(p) = k_i$ for $0 \le p < 1$ when every node has
positive degree. -/
theorem sum_unsignedRwrKernel_row {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (i : V) :
    ∑ j, unsignedRwrKernel Apos Aneg p i j = nodeDeg Apos Aneg i := by
  have hTu := isStochasticMatrix_unsignedTrans hpos hneg hk
  rw [unsignedRwrKernel_eq_neumann hTu hp₀ hp₁]
  simp only [Matrix.smul_apply, smul_eq_mul, degMat_def, Matrix.diagonal_mul,
    neumannSeries_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsumm : ∀ j : V, Summable fun m : ℕ ↦ p ^ m * (unsignedTrans Apos Aneg ^ m) i j :=
    fun j ↦ summable_neumannSeries_entry (isRowSubstochastic_of_isStochasticMatrix hTu)
      hp₀ hp₁ i j
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm j)]
  have hrow : ∀ m : ℕ, ∑ j : V, p ^ m * (unsignedTrans Apos Aneg ^ m) i j = p ^ m := by
    intro m
    rw [← Finset.mul_sum, (isStochasticMatrix_pow hTu m).row_sum i, mul_one]
  simp_rw [hrow, tsum_geometric_of_lt_one hp₀ hp₁]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp₁)
  field_simp [h1p]

/-- Fixed-point equation $\mathbf{n}_i = (1 - p)\mathbf{e}_i + p (\mathbf{n}_i T_u)$ for the
unsigned RWR stationary vector $\mathbf{n}_i = (1 - p)\mathbf{e}_i (I - p T_u)^{-1}$. -/
theorem unsignedRwrStationary_fixedPoint {Apos Aneg : Matrix V V ℝ}
    (hTu : IsStochasticMatrix (unsignedTrans Apos Aneg))
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (i : V) :
    unsignedRwrStationary Apos Aneg p i =
      (1 - p) • Pi.single i (1 : ℝ) +
        p • (unsignedRwrStationary Apos Aneg p i ᵥ* unsignedTrans Apos Aneg) := by
  set M := unsignedTrans Apos Aneg
  have hM : M.IsRowSubstochastic := isRowSubstochastic_of_isStochasticMatrix hTu
  have hinv_mul : (1 - p • M)⁻¹ * (1 - p • M) = 1 := by
    rw [inv_one_sub_smul_eq_neumannSeries hM hp₀ hp₁]
    exact mul_eq_one_comm.mp (one_sub_smul_mul_neumannSeries hM hp₀ hp₁)
  have hsplit : (1 - p • M)⁻¹ = 1 + p • ((1 - p • M)⁻¹ * M) := by
    calc (1 - p • M)⁻¹
        = (1 - p • M)⁻¹ * (1 - p • M + p • M) := by simp
      _ = (1 - p • M)⁻¹ * (1 - p • M) + (1 - p • M)⁻¹ * (p • M) := Matrix.mul_add _ _ _
      _ = 1 + p • ((1 - p • M)⁻¹ * M) := by rw [hinv_mul, Matrix.mul_smul]
  rw [unsignedRwrStationary_def]
  calc (1 - p) • (Pi.single i (1 : ℝ) ᵥ* (1 - p • M)⁻¹)
      = (1 - p) • (Pi.single i (1 : ℝ) ᵥ* (1 + p • ((1 - p • M)⁻¹ * M))) := by rw [← hsplit]
    _ = (1 - p) • (Pi.single i (1 : ℝ) +
          p • ((Pi.single i (1 : ℝ) ᵥ* (1 - p • M)⁻¹) ᵥ* M)) := by
        simp [Matrix.vecMul_add, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul]
    _ = (1 - p) • Pi.single i (1 : ℝ) +
          p • (((1 - p) • (Pi.single i (1 : ℝ) ᵥ* (1 - p • M)⁻¹)) ᵥ* M) := by
        simp [smul_add, smul_smul, mul_comm, Matrix.smul_vecMul]

/-- Row sum of the unsigned RWR stationary vector is $\sum_j (\mathbf{n}_i)_j = 1$. -/
theorem sum_unsignedRwrStationary {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (i : V) :
    ∑ j, unsignedRwrStationary Apos Aneg p i j = 1 := by
  have hrow := sum_unsignedRwrKernel_row hpos hneg hk hp₀ hp₁ i
  have hki : nodeDeg Apos Aneg i ≠ 0 := ne_of_gt (hk i)
  have hrel : ∀ j : V, unsignedRwrKernel Apos Aneg p i j =
      nodeDeg Apos Aneg i * unsignedRwrStationary Apos Aneg p i j := by
    intro j
    simp only [unsignedRwrKernel_apply, unsignedRwrStationary_apply]
    ring
  simp_rw [hrel, ← Finset.mul_sum] at hrow
  exact mul_left_cancel₀ hki (by simpa [mul_one] using hrow)

end UnsignedRWR

section UnsignedStationary

variable {V : Type*} [Fintype V]

/-- Stationary distribution $\pi_i = k_i / \sum_j k_j$ ($= k_i / (2M)$) of the unsigned random
walk. -/
noncomputable def unsignedStationaryDist (Apos Aneg : Matrix V V ℝ) (i : V) : ℝ :=
  nodeDeg Apos Aneg i / ∑ j, nodeDeg Apos Aneg j

/-- Definitional formula for `unsignedStationaryDist`. -/
lemma unsignedStationaryDist_def (Apos Aneg : Matrix V V ℝ) :
    unsignedStationaryDist Apos Aneg = fun i ↦ nodeDeg Apos Aneg i / ∑ j, nodeDeg Apos Aneg j :=
  by rfl

/-- Entrywise evaluation of `unsignedStationaryDist`. -/
@[simp, grind =]
lemma unsignedStationaryDist_apply (Apos Aneg : Matrix V V ℝ) (i : V) :
    unsignedStationaryDist Apos Aneg i = nodeDeg Apos Aneg i / ∑ j, nodeDeg Apos Aneg j :=
  by rfl

/-- Positivity of `unsignedStationaryDist` when node degrees are positive. -/
theorem unsignedStationaryDist_pos {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (i : V) :
    0 < unsignedStationaryDist Apos Aneg i := by
  have htot : 0 < ∑ j : V, nodeDeg Apos Aneg j :=
    Finset.sum_pos (fun j _ ↦ hk j) ⟨i, Finset.mem_univ i⟩
  exact div_pos (hk i) htot

/-- The distribution $\pi_i = k_i / (2M)$ is a probability distribution when total degree is
nonzero. -/
theorem sum_unsignedStationaryDist {Apos Aneg : Matrix V V ℝ}
    (htot : ∑ j, nodeDeg Apos Aneg j ≠ 0) :
    ∑ i, unsignedStationaryDist Apos Aneg i = 1 := by
  simp only [unsignedStationaryDist_apply, ← Finset.sum_div]
  exact div_self htot

/-- Stationarity $\pi T_u = \pi$ of $\pi_i = k_i / (2M)$ for any symmetric network with nonzero
degrees. -/
theorem unsignedStationaryDist_vecMul_unsignedTrans {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    unsignedStationaryDist Apos Aneg ᵥ* unsignedTrans Apos Aneg =
      unsignedStationaryDist Apos Aneg := by
  ext j
  simp only [Matrix.vecMul, dotProduct, unsignedStationaryDist_apply, unsignedTrans_apply]
  have hcancel : ∀ i : V, (nodeDeg Apos Aneg i / ∑ r, nodeDeg Apos Aneg r) *
      (unsignedAdj Apos Aneg i j / nodeDeg Apos Aneg i) =
      unsignedAdj Apos Aneg j i / ∑ r, nodeDeg Apos Aneg r := by
    intro i
    have hki := hk i
    have hji : unsignedAdj Apos Aneg i j = unsignedAdj Apos Aneg j i :=
      congrFun (congrFun hsymm.eq j) i
    rw [hji]
    field_simp [hki]
  simp_rw [hcancel, ← Finset.sum_div]
  rfl

/-- Detailed balance $\pi_i T_{u;ij} = \pi_j T_{u;ji}$ for the unsigned random walk on any
symmetric network with nonzero node degrees. -/
theorem detailedBalance_unsignedTrans {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (i j : V) :
    unsignedStationaryDist Apos Aneg i * unsignedTrans Apos Aneg i j =
      unsignedStationaryDist Apos Aneg j * unsignedTrans Apos Aneg j i := by
  simp only [unsignedStationaryDist_apply, unsignedTrans_apply]
  have hji : unsignedAdj Apos Aneg i j = unsignedAdj Apos Aneg j i :=
    congrFun (congrFun hsymm.eq j) i
  have hki := hk i
  have hkj := hk j
  rw [hji]
  field_simp [hki, hkj]

end UnsignedStationary

end Papers.arxiv_2406_08034
