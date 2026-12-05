module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Immunity to Increasing Condition Numbers of Linear Superiorization versus
   Linear Programming", arXiv:2407.18709v3, https://arxiv.org/abs/2407.18709v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import PaperLib.Optimization.BoxProjection.ExtendedBox

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.ExtrClosure

/-!
# Problem Formulation, Inverse-Harmonic SVD, and Canonical LP Instance

This module formalizes the box-constrained linear programming problem formulation, the
inverse-harmonic singular value generator, the reverse singular value decomposition matrix family
$A_\kappa = U \Sigma_\kappa V$, its $\kappa = 1$ semi-orthogonality, and the canonical feasible
test problem from Jan Schröder, Yair Censor, Philipp Süss, and Karl-Heinz Küfer,
*"Immunity to Increasing Condition Numbers of Linear Superiorization versus Linear Programming"*
(`arXiv:2407.18709v3`).

## Main declarations

1. **Box-constrained linear programs**:
   * `BoxLinearProgram`, `BoxLinearProgram.row`, `BoxLinearProgram.row_def`,
     `BoxLinearProgram.row_apply`, `BoxLinearProgram.inner_row_eq`.
   * `BoxLinearProgram.boxSet`, `BoxLinearProgram.boxSet_def`,
     `BoxLinearProgram.mem_boxSet_iff`, `BoxLinearProgram.isExtendedBox_of_boxSet_nonempty`.
   * `BoxLinearProgram.feasibleSet`, `BoxLinearProgram.feasibleSet_def`,
     `BoxLinearProgram.mem_feasibleSet_iff`.
   * `BoxLinearProgram.objective`, `BoxLinearProgram.objective_def`,
     `BoxLinearProgram.IsOptimal`, `BoxLinearProgram.isOptimal_def`,
     `BoxLinearProgram.isOptimal_iff`.
   * `BoxLinearProgram.convex_feasibleSet`, `BoxLinearProgram.isClosed_feasibleSet`,
     `BoxLinearProgram.isBounded_feasibleSet`, `BoxLinearProgram.isCompact_feasibleSet`,
     `BoxLinearProgram.exists_isOptimal_of_nonempty`.
2. **Inverse-harmonic singular value generator**:
   * `invHarmonicSingularValue`, `invHarmonicSingularValue_def`, `paperSingularValues`,
     `paperSingularValues_def`.
   * `invHarmonicSingularValue_first`, `invHarmonicSingularValue_last`,
     `invHarmonicSingularValue_antitone`, `invHarmonicSingularValue_pos`,
     `invHarmonicSingularValue_le`, `invHarmonicSingularValue_ratio_eq`,
     `paperSingularValues_one`.
3. **Reverse-SVD matrix construction and semi-orthogonality at $\kappa = 1$**:
   * `reverseSVDMatrix`, `reverseSVDMatrix_def`, `reverseSVDMatrix_apply`, `paperMatrix`,
     `paperMatrix_def`.
   * `isOrderedThinSVD_reverseSVDMatrix`, `rank_reverseSVDMatrix_eq`,
     `l2_opNorm_reverseSVDMatrix`, `l2_opNorm_pinv_reverseSVDMatrix`,
     `pinvL2CondNumber_reverseSVDMatrix`, `paperMatrix_spec`.
   * `paperMatrix_one_mul_transpose`, `paperMatrix_one_transpose_mul`.
   * `canonicalLeftFactor`, `canonicalRightFactor`, `isOrthonormalCols_canonicalLeftFactor`,
     `isOrthonormalCols_transpose_canonicalRightFactor`, `canonicalPaperMatrix`,
     `canonicalPaperMatrix_spec`.
4. **Canonical feasible problem**:
   * `onesVec`, `onesVec_def`, `onesVec_apply`, `canonicalLinearProgram`,
     `canonicalLinearProgram_def`.
   * `onesVec_mem_canonicalLinearProgram_feasibleSet`,
     `nonempty_canonicalLinearProgram_feasibleSet`, `exists_isOptimal_canonicalLinearProgram`,
     `canonicalProblem_witness_fin_two_three`.

## Source correspondence

* Section 3.1 (*The problem formulation*):
  * Equation (5): `BoxLinearProgram`, `BoxLinearProgram.feasibleSet`,
    `BoxLinearProgram.objective`, `BoxLinearProgram.IsOptimal`,
    `BoxLinearProgram.exists_isOptimal_of_nonempty`.
  * Equation (6): `pinvL2CondNumber_reverseSVDMatrix`, `paperMatrix_spec`.
  * Equations (7)–(8): `invHarmonicSingularValue`, `paperSingularValues`,
    `invHarmonicSingularValue_first`, `invHarmonicSingularValue_last`,
    `invHarmonicSingularValue_antitone`, `invHarmonicSingularValue_ratio_eq`.
  * Reverse-SVD construction and canonical problem $b = A\mathbb{1} + \mathbb{1}$,
    $u = -\ell = 100 \cdot \mathbb{1}$: `reverseSVDMatrix`, `paperMatrix`,
    `canonicalLinearProgram`, `onesVec_mem_canonicalLinearProgram_feasibleSet`.
* Section 4 (*Experimental Results of the Comparative Investigation*):
  * Semi-orthogonality at $\kappa = 1$: `paperSingularValues_one`,
    `paperMatrix_one_mul_transpose`, `paperMatrix_one_transpose_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18709

open scoped Matrix

/-! ### 1. Box-Constrained Linear Program -/

section BoxLinearProgram

open scoped InnerProductSpace

/-- Box-constrained linear program minimizing `⟪c, x⟫_ℝ` over `x : EuclideanSpace ℝ (Fin n)`
subject to `m` linear inequality constraints `A x ≤ b` and coordinate box bounds `l ≤ x ≤ u`. -/
@[ext]
structure BoxLinearProgram (m n : ℕ) where
  /-- Constraint matrix of dimensions `m × n`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side vector of linear inequality constraints in `EuclideanSpace ℝ (Fin m)`. -/
  b : EuclideanSpace ℝ (Fin m)
  /-- Objective cost vector in `EuclideanSpace ℝ (Fin n)`. -/
  c : EuclideanSpace ℝ (Fin n)
  /-- Lower coordinate box bound vector in `EuclideanSpace ℝ (Fin n)`. -/
  l : EuclideanSpace ℝ (Fin n)
  /-- Upper coordinate box bound vector in `EuclideanSpace ℝ (Fin n)`. -/
  u : EuclideanSpace ℝ (Fin n)

namespace BoxLinearProgram

variable {m n : ℕ}

/-- The `i`-th row of `P.A` viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def row (P : BoxLinearProgram m n) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (P.A i)

/-- Definitional expansion of `BoxLinearProgram.row`. -/
theorem row_def (P : BoxLinearProgram m n) (i : Fin m) :
    P.row i = WithLp.toLp 2 (P.A i) :=
  rfl

/-- Coordinate evaluation of `BoxLinearProgram.row`. -/
@[simp, grind =]
theorem row_apply (P : BoxLinearProgram m n) (i : Fin m) (j : Fin n) :
    P.row i j = P.A i j :=
  rfl

/-- The Euclidean inner product with `P.row i` equals the `i`-th entry of `P.A *ᵥ x.ofLp`. -/
theorem inner_row_eq (P : BoxLinearProgram m n) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪P.row i, x⟫_ℝ = (P.A *ᵥ x.ofLp) i := by
  rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, row_apply, mul_comm]

/-- Coordinate hyperrectangle `{x | ∀ j, P.l j ≤ x j ≤ P.u j}` realized as a
`BoxProjection.extendedBox`. -/
def boxSet (P : BoxLinearProgram m n) : Set (EuclideanSpace ℝ (Fin n)) :=
  BoxProjection.extendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal))

/-- Definitional expansion of `BoxLinearProgram.boxSet`. -/
theorem boxSet_def (P : BoxLinearProgram m n) :
    P.boxSet =
      BoxProjection.extendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
  rfl

/-- Membership characterization for `BoxLinearProgram.boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {P : BoxLinearProgram m n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.boxSet ↔ ∀ j, P.l j ≤ x j ∧ x j ≤ P.u j := by
  rw [boxSet_def, BoxProjection.mem_extendedBox_iff]
  simp only [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, Set.mem_Icc]

/-- Nonemptiness of `P.boxSet` implies `BoxProjection.IsExtendedBox` for its embedded bounds. -/
theorem isExtendedBox_of_boxSet_nonempty {P : BoxLinearProgram m n} (h : P.boxSet.Nonempty) :
    BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) := by
  rwa [boxSet_def, BoxProjection.nonempty_extendedBox_iff] at h

/-- Polyhedral feasible region `{x | (∀ i, ⟪P.row i, x⟫_ℝ ≤ P.b i) ∧ x ∈ P.boxSet}` of `P`. -/
def feasibleSet (P : BoxLinearProgram m n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, ⟪P.row i, x⟫_ℝ ≤ P.b i) ∧ x ∈ P.boxSet}

/-- Definitional expansion of `BoxLinearProgram.feasibleSet`. -/
theorem feasibleSet_def (P : BoxLinearProgram m n) :
    P.feasibleSet = {x | (∀ i, ⟪P.row i, x⟫_ℝ ≤ P.b i) ∧ x ∈ P.boxSet} :=
  rfl

/-- Membership characterization for `BoxLinearProgram.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {P : BoxLinearProgram m n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ (∀ i, ⟪P.row i, x⟫_ℝ ≤ P.b i) ∧ x ∈ P.boxSet :=
  Iff.rfl

/-- Linear objective function `x ↦ ⟪P.c, x⟫_ℝ` of `P`. -/
noncomputable def objective (P : BoxLinearProgram m n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪P.c, x⟫_ℝ

/-- Definitional expansion of `BoxLinearProgram.objective`. -/
theorem objective_def (P : BoxLinearProgram m n) (x : EuclideanSpace ℝ (Fin n)) :
    P.objective x = ⟪P.c, x⟫_ℝ :=
  rfl

/-- Optimality predicate asserting that `xStar` is feasible and minimizes `P.objective` on
`P.feasibleSet`. -/
def IsOptimal (P : BoxLinearProgram m n) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ P.feasibleSet ∧ IsMinOn P.objective P.feasibleSet xStar

/-- Definitional expansion of `BoxLinearProgram.IsOptimal`. -/
theorem isOptimal_def (P : BoxLinearProgram m n) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsOptimal xStar ↔ xStar ∈ P.feasibleSet ∧ IsMinOn P.objective P.feasibleSet xStar :=
  Iff.rfl

/-- Explicit inequality characterization of `BoxLinearProgram.IsOptimal`. -/
theorem isOptimal_iff (P : BoxLinearProgram m n) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsOptimal xStar ↔
      xStar ∈ P.feasibleSet ∧ ∀ x ∈ P.feasibleSet, P.objective xStar ≤ P.objective x :=
  Iff.rfl

private lemma feasibleSet_eq_iInter_inter (P : BoxLinearProgram m n) :
    P.feasibleSet =
      (⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin n) | ⟪P.row i, x⟫_ℝ ≤ P.b i}) ∩ P.boxSet := by
  ext x
  simp only [mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- Convexity of the feasible region `P.feasibleSet` in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_feasibleSet (P : BoxLinearProgram m n) : Convex ℝ P.feasibleSet := by
  rw [feasibleSet_eq_iInter_inter]
  refine Convex.inter (convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_)
    (BoxProjection.convex_extendedBox _ _)
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc a * ⟪P.row i, x⟫_ℝ + b * ⟪P.row i, y⟫_ℝ
      ≤ a * P.b i + b * P.b i :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * P.b i := by ring
    _ = P.b i := by rw [hab, one_mul]

/-- Topological closedness of the feasible region `P.feasibleSet` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_feasibleSet (P : BoxLinearProgram m n) : IsClosed P.feasibleSet := by
  rw [feasibleSet_eq_iInter_inter]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (BoxProjection.isClosed_extendedBox _ _)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.row i, x⟫_ℝ) :=
    continuous_const.inner continuous_id
  exact isClosed_le hcont continuous_const

/-- Boundedness of the feasible region `P.feasibleSet` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_feasibleSet (P : BoxLinearProgram m n) : Bornology.IsBounded P.feasibleSet := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  refine ⟨Real.sqrt (∑ j : Fin n, (|P.l j| + |P.u j|) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (mem_feasibleSet_iff.mp hx).2
  have hlu := (mem_boxSet_iff.mp hj) j
  have habs : |x j| ≤ |P.l j| + |P.u j| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (P.l j), abs_nonneg (P.u j), hlu.1]
    · linarith [le_abs_self (P.u j), abs_nonneg (P.l j), hlu.2]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x j)) habs 2

/-- Compactness of the feasible region `P.feasibleSet` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_feasibleSet (P : BoxLinearProgram m n) : IsCompact P.feasibleSet :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_feasibleSet, P.isBounded_feasibleSet⟩

/-- Weierstrass extreme-value existence: every box-constrained linear program with nonempty
feasible set attains an optimal solution. -/
theorem exists_isOptimal_of_nonempty (P : BoxLinearProgram m n) (hne : P.feasibleSet.Nonempty) :
    ∃ xStar, P.IsOptimal xStar := by
  have hcont : ContinuousOn P.objective P.feasibleSet :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨xStar, hxStar, hmin⟩ := P.isCompact_feasibleSet.exists_isMinOn hne hcont
  exact ⟨xStar, hxStar, hmin⟩

end BoxLinearProgram

end BoxLinearProgram

/-! ### 2. Inverse-Harmonic Singular Value Generator -/

section SingularValueGenerator

/-- Inverse-harmonic singular value generator
`σ_i = t / z_i + (1 - t) / s` where `t = (κ - 1) / (q - 1)` and `z_i = s * (i + 1) / q`. -/
noncomputable def invHarmonicSingularValue (q : ℕ) (κ s : ℝ) (i : Fin q) : ℝ :=
  let t := (κ - 1) / ((q : ℝ) - 1)
  let z := s * ((i.1 : ℝ) + 1) / (q : ℝ)
  t / z + (1 - t) / s

/-- Definitional expansion of `invHarmonicSingularValue`. -/
theorem invHarmonicSingularValue_def (q : ℕ) (κ s : ℝ) (i : Fin q) :
    invHarmonicSingularValue q κ s i =
      let t := (κ - 1) / ((q : ℝ) - 1)
      let z := s * ((i.1 : ℝ) + 1) / (q : ℝ)
      t / z + (1 - t) / s :=
  rfl

/-- Specialized inverse-harmonic singular value generator with scale parameter `s = 10`. -/
noncomputable def paperSingularValues (q : ℕ) (κ : ℝ) (i : Fin q) : ℝ :=
  invHarmonicSingularValue q κ 10 i

/-- Definitional expansion of `paperSingularValues`. -/
theorem paperSingularValues_def (q : ℕ) (κ : ℝ) (i : Fin q) :
    paperSingularValues q κ i = invHarmonicSingularValue q κ 10 i :=
  rfl

/-- Leading singular value `σ_0 = κ / s` for `2 ≤ q` and `s ≠ 0`. -/
theorem invHarmonicSingularValue_first {q : ℕ} (hq : 2 ≤ q) (κ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    invHarmonicSingularValue q κ s ⟨0, by omega⟩ = κ / s := by
  rw [invHarmonicSingularValue_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
  simp only [CharP.cast_eq_zero, zero_add, mul_one]
  field_simp
  ring

/-- Trailing singular value `σ_{q-1} = 1 / s` for `1 ≤ q` and `s ≠ 0`. -/
theorem invHarmonicSingularValue_last {q : ℕ} (hq : 1 ≤ q) (κ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    invHarmonicSingularValue q κ s ⟨q - 1, by omega⟩ = 1 / s := by
  rw [invHarmonicSingularValue_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hidx : (((q - 1 : ℕ) : ℝ) + 1) = (q : ℝ) := by
    rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel]
  have hz : s * (((⟨q - 1, by omega⟩ : Fin q).1 : ℝ) + 1) / (q : ℝ) = s := by
    change s * (((q - 1 : ℕ) : ℝ) + 1) / (q : ℝ) = s
    rw [hidx, mul_div_cancel_right₀ s hq0]
  dsimp only
  rw [hz]
  field_simp
  ring

/-- Monotone non-increasing ordering of `invHarmonicSingularValue q κ s` for `1 ≤ κ`, `0 < s`,
and `2 ≤ q`. -/
theorem invHarmonicSingularValue_antitone {q : ℕ} (hq : 2 ≤ q) {κ : ℝ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs : 0 < s) :
    Antitone (invHarmonicSingularValue q κ s) := by
  intro i j hij
  rw [invHarmonicSingularValue_def, invHarmonicSingularValue_def]
  dsimp only
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
  have ht : 0 ≤ (κ - 1) / ((q : ℝ) - 1) := div_nonneg (sub_nonneg.mpr hκ) hq1.le
  have hzi_pos : 0 < s * ((i.1 : ℝ) + 1) / (q : ℝ) := by positivity
  have hzij : s * ((i.1 : ℝ) + 1) / (q : ℝ) ≤ s * ((j.1 : ℝ) + 1) / (q : ℝ) := by
    have hij_nat : (i.1 : ℝ) ≤ j.1 := Nat.cast_le.mpr hij
    gcongr
  rw [div_eq_mul_one_div _ (s * ((j.1 : ℝ) + 1) / (q : ℝ)),
    div_eq_mul_one_div _ (s * ((i.1 : ℝ) + 1) / (q : ℝ))]
  gcongr

/-- Strict positivity of `invHarmonicSingularValue q κ s i` for `1 ≤ κ`, `0 < s`, and `1 ≤ q`. -/
theorem invHarmonicSingularValue_pos {q : ℕ} (hq : 1 ≤ q) {κ : ℝ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs : 0 < s) (i : Fin q) :
    0 < invHarmonicSingularValue q κ s i := by
  have h1s : 0 < 1 / s := one_div_pos.mpr hs
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi, invHarmonicSingularValue_last le_rfl κ hs.ne']
    exact h1s
  · have hlast : (⟨q - 1, by omega⟩ : Fin q) ≥ i := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)
    have hle := invHarmonicSingularValue_antitone hq2 hκ hs hlast
    rw [invHarmonicSingularValue_last hq κ hs.ne'] at hle
    exact h1s.trans_le hle

/-- Global upper bound `invHarmonicSingularValue q κ s i ≤ κ / s` for `1 ≤ κ`, `0 < s`, and
`2 ≤ q`. -/
theorem invHarmonicSingularValue_le {q : ℕ} (hq : 2 ≤ q) {κ : ℝ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs : 0 < s) (i : Fin q) :
    invHarmonicSingularValue q κ s i ≤ κ / s := by
  have h0 : (⟨0, by omega⟩ : Fin q) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.1)
  have hle := invHarmonicSingularValue_antitone hq hκ hs h0
  rwa [invHarmonicSingularValue_first hq κ hs.ne'] at hle

/-- Exact condition-number ratio `σ_0 / σ_{q-1} = κ` for `1 ≤ κ`, `0 < s`, and `2 ≤ q`. -/
theorem invHarmonicSingularValue_ratio_eq {q : ℕ} (hq : 2 ≤ q) {κ : ℝ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs : 0 < s) :
    invHarmonicSingularValue q κ s ⟨0, by omega⟩ /
      invHarmonicSingularValue q κ s ⟨q - 1, by omega⟩ = κ := by
  rw [div_eq_iff (invHarmonicSingularValue_pos (by omega) hκ hs ⟨q - 1, by omega⟩).ne']
  rw [invHarmonicSingularValue_first hq κ hs.ne',
    invHarmonicSingularValue_last (by omega) κ hs.ne']
  have hs0 : s ≠ 0 := hs.ne'
  field_simp

/-- At `κ = 1`, `paperSingularValues q 1 i` is constantly `1 / 10` for all `i : Fin q`. -/
theorem paperSingularValues_one (q : ℕ) (i : Fin q) :
    paperSingularValues q 1 i = 1 / 10 := by
  rw [paperSingularValues_def, invHarmonicSingularValue_def]
  simp

end SingularValueGenerator

/-! ### 3. Reverse-SVD Matrix Construction and Semi-Orthogonality at `κ = 1` -/

section ReverseSVD

open scoped Matrix.Norms.L2Operator

/-- Reverse-SVD matrix `U * Matrix.diagonal σ * V` of size `m × n` with inner rank `q`. -/
def reverseSVDMatrix {m n q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (V : Matrix (Fin q) (Fin n) ℝ) (σ : Fin q → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  U * Matrix.diagonal σ * V

/-- Definitional expansion of `reverseSVDMatrix`. -/
theorem reverseSVDMatrix_def {m n q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (V : Matrix (Fin q) (Fin n) ℝ) (σ : Fin q → ℝ) :
    reverseSVDMatrix U V σ = U * Matrix.diagonal σ * V :=
  rfl

/-- Entrywise expansion of `reverseSVDMatrix`. -/
@[simp, grind =]
theorem reverseSVDMatrix_apply {m n q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (V : Matrix (Fin q) (Fin n) ℝ) (σ : Fin q → ℝ) (i : Fin m) (j : Fin n) :
    reverseSVDMatrix U V σ i j = ∑ k : Fin q, U i k * σ k * V k j := by
  rw [reverseSVDMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]

/-- Prescribed-condition-number matrix `A_κ = U * Σ_κ * V` using `paperSingularValues`. -/
noncomputable def paperMatrix {m n : ℕ} (U : Matrix (Fin m) (Fin (min m n)) ℝ)
    (V : Matrix (Fin (min m n)) (Fin n) ℝ) (κ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  reverseSVDMatrix U V (paperSingularValues (min m n) κ)

/-- Definitional expansion of `paperMatrix`. -/
theorem paperMatrix_def {m n : ℕ} (U : Matrix (Fin m) (Fin (min m n)) ℝ)
    (V : Matrix (Fin (min m n)) (Fin n) ℝ) (κ : ℝ) :
    paperMatrix U V κ = reverseSVDMatrix U V (paperSingularValues (min m n) κ) :=
  rfl

/-- `⟨U, σ, Vᵀ⟩` is an ordered thin SVD of `reverseSVDMatrix U V σ` whenever `U` has orthonormal
columns, `Vᵀ` has orthonormal columns, and `σ` is nonnegative and antitone. -/
theorem isOrderedThinSVD_reverseSVDMatrix {m n : ℕ} {U : Matrix (Fin m) (Fin (min m n)) ℝ}
    {V : Matrix (Fin (min m n)) (Fin n) ℝ} {σ : Fin (min m n) → ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) :
    (⟨U, σ, Vᵀ⟩ : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD (reverseSVDMatrix U V σ) := by
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨⟨Matrix.isOrthonormalCols_iff.mp hU, Matrix.isOrthonormalCols_iff.mp hV, hσ, ?_⟩, hanti⟩
  rw [reverseSVDMatrix_def, Matrix.CompactSVD.eval_def, Matrix.transpose_transpose]

/-- Exact full rank `(reverseSVDMatrix U V σ).rank = min m n` when `U` and `Vᵀ` have orthonormal
columns and all singular values `σ i` are strictly positive. -/
theorem rank_reverseSVDMatrix_eq {m n : ℕ} {U : Matrix (Fin m) (Fin (min m n)) ℝ}
    {V : Matrix (Fin (min m n)) (Fin n) ℝ} {σ : Fin (min m n) → ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols) (hσ : ∀ i, 0 < σ i) :
    (reverseSVDMatrix U V σ).rank = min m n := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hVVt : V * Vᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hV
    rwa [Matrix.transpose_transpose] at h
  have hD_rank : (Matrix.diagonal σ).rank = min m n := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_fin] using (Matrix.diagonal σ).rank_le_card_height
    have hmul : Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin (min m n) ↦ σ i * (σ i)⁻¹) = fun _ ↦ 1 :=
        funext fun i ↦ mul_inv_cancel₀ (hσ i).ne'
      rw [h1]
      exact Matrix.diagonal_one
    calc min m n
        = (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).rank :=
          (Matrix.rank_one (R := ℝ) (n := Fin (min m n))).trans (Fintype.card_fin _) |>.symm
      _ = (Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i)⁻¹)).rank := by rw [hmul]
      _ ≤ (Matrix.diagonal σ).rank := Matrix.rank_mul_le_left _ _
  have hUD_rank : (U * Matrix.diagonal σ).rank = (Matrix.diagonal σ).rank := by
    refine le_antisymm (Matrix.rank_mul_le_right U _) ?_
    calc (Matrix.diagonal σ).rank
        = (Uᵀ * (U * Matrix.diagonal σ)).rank := by
          rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]
      _ ≤ (U * Matrix.diagonal σ).rank := Matrix.rank_mul_le_right Uᵀ _
  rw [reverseSVDMatrix_def]
  refine le_antisymm ((Matrix.rank_mul_le_left _ V).trans (hUD_rank.trans hD_rank).le) ?_
  calc min m n
      = (U * Matrix.diagonal σ).rank := (hUD_rank.trans hD_rank).symm
    _ = ((U * Matrix.diagonal σ * V) * Vᵀ).rank := by
        rw [Matrix.mul_assoc, hVVt, Matrix.mul_one]
    _ ≤ (U * Matrix.diagonal σ * V).rank := Matrix.rank_mul_le_left _ Vᵀ

/-- Euclidean operator norm `‖reverseSVDMatrix U V σ‖ = σ 0` when `0 < min m n`. -/
theorem l2_opNorm_reverseSVDMatrix {m n : ℕ} {U : Matrix (Fin m) (Fin (min m n)) ℝ}
    {V : Matrix (Fin (min m n)) (Fin n) ℝ} {σ : Fin (min m n) → ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) (h0 : 0 < min m n) :
    ‖reverseSVDMatrix U V σ‖ = σ ⟨0, h0⟩ :=
  ((isOrderedThinSVD_reverseSVDMatrix hU hV hσ hanti).singularValues_zero_eq_l2_opNorm h0).symm

/-- Euclidean operator norm of the Moore--Penrose pseudoinverse
`‖(reverseSVDMatrix U V σ).pinv‖ = (σ ⟨min m n - 1, _⟩)⁻¹` when `0 < min m n` and `∀ i, 0 < σ i`.
-/
theorem l2_opNorm_pinv_reverseSVDMatrix {m n : ℕ} {U : Matrix (Fin m) (Fin (min m n)) ℝ}
    {V : Matrix (Fin (min m n)) (Fin n) ℝ} {σ : Fin (min m n) → ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (hσ : ∀ i, 0 < σ i) (hanti : Antitone σ) (h0 : 0 < min m n) :
    ‖(reverseSVDMatrix U V σ).pinv‖ = (σ ⟨min m n - 1, Nat.sub_lt h0 Nat.one_pos⟩)⁻¹ := by
  set A := reverseSVDMatrix U V σ
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ (hσ i).le
  have hSVD := isOrderedThinSVD_reverseSVDMatrix hU hV hσ_nonneg hanti
  have hrank : A.rank = min m n := rank_reverseSVDMatrix_eq hU hV hσ
  have hr_pos : 0 < A.rank := hrank.symm ▸ h0
  have hcond_div := Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq A hr_pos hrank
  have hs0 : σ ⟨0, h0⟩ = A.toEuclideanLin.singularValues 0 := by
    simpa only [Fin.val_mk] using hSVD.singularValues_eq ⟨0, h0⟩
  have hslast : σ ⟨min m n - 1, Nat.sub_lt h0 Nat.one_pos⟩ =
      A.toEuclideanLin.singularValues (min m n - 1) := by
    simpa only [Fin.val_mk] using hSVD.singularValues_eq ⟨min m n - 1, Nat.sub_lt h0 Nat.one_pos⟩
  have hnormA : ‖A‖ = σ ⟨0, h0⟩ := l2_opNorm_reverseSVDMatrix hU hV hσ_nonneg hanti h0
  have hmul : ‖A‖ * ‖A.pinv‖ = ‖A‖ * (σ ⟨min m n - 1, Nat.sub_lt h0 Nat.one_pos⟩)⁻¹ := by
    rw [← Matrix.pinvL2CondNumber_def, hcond_div, ← hs0, ← hslast, hnormA, div_eq_mul_inv]
  exact mul_left_cancel₀ (hnormA.symm ▸ (hσ ⟨0, h0⟩).ne') hmul

/-- Exact rectangular pseudoinverse spectral condition number
`(reverseSVDMatrix U V σ).pinvL2CondNumber = σ 0 / σ (min m n - 1)` when `0 < min m n` and
`∀ i, 0 < σ i`. -/
theorem pinvL2CondNumber_reverseSVDMatrix {m n : ℕ} {U : Matrix (Fin m) (Fin (min m n)) ℝ}
    {V : Matrix (Fin (min m n)) (Fin n) ℝ} {σ : Fin (min m n) → ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (hσ : ∀ i, 0 < σ i) (hanti : Antitone σ) (h0 : 0 < min m n) :
    (reverseSVDMatrix U V σ).pinvL2CondNumber =
      σ ⟨0, h0⟩ / σ ⟨min m n - 1, Nat.sub_lt h0 Nat.one_pos⟩ := by
  rw [Matrix.pinvL2CondNumber_def, l2_opNorm_reverseSVDMatrix hU hV (fun i ↦ (hσ i).le) hanti h0,
    l2_opNorm_pinv_reverseSVDMatrix hU hV hσ hanti h0, div_eq_mul_inv]

/-- Complete spectral, rank, pseudoinverse-norm, and condition-number specification of
`paperMatrix U V κ` for `2 ≤ m`, `2 ≤ n`, and `1 ≤ κ`. -/
theorem paperMatrix_spec {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {κ : ℝ} (hκ : 1 ≤ κ)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols) :
    (paperMatrix U V κ).rank = min m n ∧
      ‖paperMatrix U V κ‖ = κ / 10 ∧
      ‖(paperMatrix U V κ).pinv‖ = 10 ∧
      (paperMatrix U V κ).pinvL2CondNumber = κ := by
  have hq2 : 2 ≤ min m n := le_min hm hn
  have hq1 : 1 ≤ min m n := by omega
  have hq0 : 0 < min m n := by omega
  have hs10 : (0 : ℝ) < 10 := by norm_num
  have hσ_pos : ∀ i, 0 < paperSingularValues (min m n) κ i :=
    fun i ↦ invHarmonicSingularValue_pos hq1 hκ hs10 i
  have hanti : Antitone (paperSingularValues (min m n) κ) :=
    invHarmonicSingularValue_antitone hq2 hκ hs10
  refine ⟨rank_reverseSVDMatrix_eq hU hV hσ_pos, ?_, ?_, ?_⟩
  · rw [paperMatrix_def,
      l2_opNorm_reverseSVDMatrix hU hV (fun i ↦ (hσ_pos i).le) hanti hq0,
      paperSingularValues_def, invHarmonicSingularValue_first hq2 κ hs10.ne']
  · rw [paperMatrix_def,
      l2_opNorm_pinv_reverseSVDMatrix hU hV hσ_pos hanti hq0,
      paperSingularValues_def, invHarmonicSingularValue_last hq1 κ hs10.ne']
    norm_num
  · rw [paperMatrix_def, pinvL2CondNumber_reverseSVDMatrix hU hV hσ_pos hanti hq0]
    exact invHarmonicSingularValue_ratio_eq hq2 hκ hs10

private lemma paperMatrix_one_eq_smul {m n : ℕ} (U : Matrix (Fin m) (Fin (min m n)) ℝ)
    (V : Matrix (Fin (min m n)) (Fin n) ℝ) :
    paperMatrix U V 1 = (1 / 10 : ℝ) • (U * V) := by
  rw [paperMatrix_def, reverseSVDMatrix_def]
  have hdiag : Matrix.diagonal (paperSingularValues (min m n) 1) =
      (1 / 10 : ℝ) • (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ) := by
    ext i j
    simp only [Matrix.diagonal_apply, paperSingularValues_one, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

private lemma mul_transpose_eq_one_of_le {m n : ℕ} (hmn : m ≤ n)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} (hU : U.IsOrthonormalCols) :
    U * Uᵀ = 1 := by
  have hq : min m n = m := min_eq_left hmn
  let U₀ : Matrix (Fin m) (Fin m) ℝ := U.submatrix id (Fin.cast hq.symm)
  have hU₀tU₀ : U₀ᵀ * U₀ = 1 := by
    ext a b
    have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) (Fin.cast hq.symm a))
      (Fin.cast hq.symm b)
    simpa only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.cast_injective hq.symm).eq_iff] using hab
  have hU₀U₀t : U₀ * U₀ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hU₀tU₀)
  ext i j
  have hij := congrFun (congrFun hU₀U₀t i) j
  simp only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hij ⊢
  have heq : ∑ k : Fin (min m n), U i k * U j k =
      ∑ k : Fin m, U i (Fin.cast hq.symm k) * U j (Fin.cast hq.symm k) :=
    Fintype.sum_equiv (finCongr hq) _ _ fun _ ↦ rfl
  exact heq.trans hij

private lemma transpose_mul_eq_one_of_le {m n : ℕ} (hnm : n ≤ m)
    {V : Matrix (Fin (min m n)) (Fin n) ℝ} (hV : Vᵀ.IsOrthonormalCols) :
    Vᵀ * V = 1 := by
  have hq : min m n = n := min_eq_right hnm
  let V₀ : Matrix (Fin n) (Fin n) ℝ := V.submatrix (Fin.cast hq.symm) id
  have hV₀V₀t : V₀ * V₀ᵀ = 1 := by
    ext a b
    have hVVt : V * Vᵀ = 1 := by
      have h := Matrix.isOrthonormalCols_iff.mp hV
      rwa [Matrix.transpose_transpose] at h
    have hab := congrFun (congrFun hVVt (Fin.cast hq.symm a)) (Fin.cast hq.symm b)
    simpa only [V₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.cast_injective hq.symm).eq_iff] using hab
  have hV₀tV₀ : V₀ᵀ * V₀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr hV₀V₀t)
  ext i j
  have hij := congrFun (congrFun hV₀tV₀ i) j
  simp only [V₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hij ⊢
  have heq : ∑ k : Fin (min m n), V k i * V k j =
      ∑ k : Fin n, V (Fin.cast hq.symm k) i * V (Fin.cast hq.symm k) j :=
    Fintype.sum_equiv (finCongr hq) _ _ fun _ ↦ rfl
  exact heq.trans hij

/-- Row semi-orthogonality at `κ = 1`: when `m ≤ n`, `U.IsOrthonormalCols`, and
`Vᵀ.IsOrthonormalCols`, `(paperMatrix U V 1) * (paperMatrix U V 1)ᵀ = (1 / 100 : ℝ) • 1` and
`(10 • paperMatrix U V 1) * (10 • paperMatrix U V 1)ᵀ = 1`. -/
theorem paperMatrix_one_mul_transpose {m n : ℕ} (hmn : m ≤ n)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols) :
    (paperMatrix U V 1) * (paperMatrix U V 1)ᵀ = (1 / 100 : ℝ) • 1 ∧
      (10 • paperMatrix U V 1) * (10 • paperMatrix U V 1)ᵀ = 1 := by
  have hUUt : U * Uᵀ = 1 := mul_transpose_eq_one_of_le hmn hU
  have hVVt : V * Vᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hV
    rwa [Matrix.transpose_transpose] at h
  have hUV : (U * V) * (U * V)ᵀ = 1 := by
    calc (U * V) * (U * V)ᵀ
        = U * (V * Vᵀ) * Uᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVVt, Matrix.mul_one, hUUt]
  have h10 : 10 • paperMatrix U V 1 = U * V := by
    ext i j
    simp [paperMatrix_one_eq_smul]
  refine ⟨?_, ?_⟩
  · rw [paperMatrix_one_eq_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hUV]
    norm_num
  · rw [h10, hUV]

/-- Column semi-orthogonality at `κ = 1`: when `n ≤ m`, `U.IsOrthonormalCols`, and
`Vᵀ.IsOrthonormalCols`, `(paperMatrix U V 1)ᵀ * (paperMatrix U V 1) = (1 / 100 : ℝ) • 1` and
`(10 • paperMatrix U V 1)ᵀ * (10 • paperMatrix U V 1) = 1`. -/
theorem paperMatrix_one_transpose_mul {m n : ℕ} (hnm : n ≤ m)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols) :
    (paperMatrix U V 1)ᵀ * (paperMatrix U V 1) = (1 / 100 : ℝ) • 1 ∧
      (10 • paperMatrix U V 1)ᵀ * (10 • paperMatrix U V 1) = 1 := by
  have hVtV : Vᵀ * V = 1 := transpose_mul_eq_one_of_le hnm hV
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hUV : (U * V)ᵀ * (U * V) = 1 := by
    calc (U * V)ᵀ * (U * V)
        = Vᵀ * (Uᵀ * U) * V := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hVtV]
  have h10 : 10 • paperMatrix U V 1 = U * V := by
    ext i j
    simp [paperMatrix_one_eq_smul]
  refine ⟨?_, ?_⟩
  · rw [paperMatrix_one_eq_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hUV]
    norm_num
  · rw [h10, hUV]

/-- Canonical rectangular left semi-orthogonal factor `I_{m × q}` with `1` on the main diagonal
and `0` elsewhere. -/
def canonicalLeftFactor (m q : ℕ) : Matrix (Fin m) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `canonicalLeftFactor`. -/
theorem canonicalLeftFactor_def (m q : ℕ) :
    canonicalLeftFactor m q = Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0 :=
  rfl

/-- Canonical rectangular right semi-orthogonal factor `I_{q × n}` with `1` on the main diagonal
and `0` elsewhere. -/
def canonicalRightFactor (q n : ℕ) : Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `canonicalRightFactor`. -/
theorem canonicalRightFactor_def (q n : ℕ) :
    canonicalRightFactor q n = Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0 :=
  rfl

/-- For `q ≤ m`, `canonicalLeftFactor m q` has orthonormal columns. -/
theorem isOrthonormalCols_canonicalLeftFactor {m q : ℕ} (hqm : q ≤ m) :
    (canonicalLeftFactor m q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  let a' : Fin m := ⟨a.1, lt_of_lt_of_le a.2 hqm⟩
  rw [Finset.sum_eq_single a']
  · simp only [canonicalLeftFactor_def, Matrix.transpose_apply, Matrix.of_apply, a',
      ↓reduceIte, one_mul]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · rfl
  · intro i _ hi
    have hne : i.1 ≠ a.1 := fun h ↦ hi (Fin.ext h)
    simp [canonicalLeftFactor_def, hne]
  · intro h
    exact absurd (Finset.mem_univ a') h

/-- For `q ≤ n`, `(canonicalRightFactor q n)ᵀ` has orthonormal columns. -/
theorem isOrthonormalCols_transpose_canonicalRightFactor {q n : ℕ} (hqn : q ≤ n) :
    (canonicalRightFactor q n)ᵀ.IsOrthonormalCols := by
  have htr : (canonicalRightFactor q n)ᵀ = canonicalLeftFactor n q := by
    ext i j
    simp only [Matrix.transpose_apply, canonicalRightFactor_def, canonicalLeftFactor_def,
      Matrix.of_apply, eq_comm]
  rw [htr]
  exact isOrthonormalCols_canonicalLeftFactor hqn

/-- Canonical prescribed-condition-number matrix built from `canonicalLeftFactor` and
`canonicalRightFactor`. -/
noncomputable def canonicalPaperMatrix (m n : ℕ) (κ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  paperMatrix (canonicalLeftFactor m (min m n)) (canonicalRightFactor (min m n) n) κ

/-- Definitional expansion of `canonicalPaperMatrix`. -/
theorem canonicalPaperMatrix_def (m n : ℕ) (κ : ℝ) :
    canonicalPaperMatrix m n κ =
      paperMatrix (canonicalLeftFactor m (min m n)) (canonicalRightFactor (min m n) n) κ :=
  rfl

/-- Exact rank `min m n`, spectral norms, and condition number `κ` of `canonicalPaperMatrix m n κ`
for all `2 ≤ m`, `2 ≤ n`, and `1 ≤ κ`. -/
theorem canonicalPaperMatrix_spec {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {κ : ℝ} (hκ : 1 ≤ κ) :
    (canonicalPaperMatrix m n κ).rank = min m n ∧
      ‖canonicalPaperMatrix m n κ‖ = κ / 10 ∧
      ‖(canonicalPaperMatrix m n κ).pinv‖ = 10 ∧
      (canonicalPaperMatrix m n κ).pinvL2CondNumber = κ :=
  paperMatrix_spec hm hn hκ
    (isOrthonormalCols_canonicalLeftFactor (min_le_left m n))
    (isOrthonormalCols_transpose_canonicalRightFactor (min_le_right m n))

end ReverseSVD

/-! ### 4. Canonical Feasible Problem -/

section CanonicalProblem

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-- All-ones vector `1` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (n : ℕ) :
    onesVec n = WithLp.toLp 2 fun _ ↦ 1 :=
  rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (n : ℕ) (j : Fin n) :
    onesVec n j = 1 :=
  rfl

/-- Canonical feasible box-constrained linear program associated with matrix `A` and cost `c`,
setting `b = A 1 + 1`, `l = -100 • 1`, and `u = 100 • 1`. -/
noncomputable def canonicalLinearProgram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : BoxLinearProgram m n where
  A := A
  b := A.toEuclideanLin (onesVec n) + onesVec m
  c := c
  l := (-100 : ℝ) • onesVec n
  u := (100 : ℝ) • onesVec n

/-- Definitional expansion of `canonicalLinearProgram`. -/
theorem canonicalLinearProgram_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    canonicalLinearProgram A c =
      { A := A
        b := A.toEuclideanLin (onesVec n) + onesVec m
        c := c
        l := (-100 : ℝ) • onesVec n
        u := (100 : ℝ) • onesVec n } :=
  rfl

/-- The all-ones vector `onesVec n` is feasible for `canonicalLinearProgram A c`. -/
theorem onesVec_mem_canonicalLinearProgram_feasibleSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    onesVec n ∈ (canonicalLinearProgram A c).feasibleSet := by
  rw [BoxLinearProgram.mem_feasibleSet_iff, BoxLinearProgram.mem_boxSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [canonicalLinearProgram_def, BoxLinearProgram.inner_row_eq]
    change (A *ᵥ (onesVec n).ofLp) i ≤ (A *ᵥ (onesVec n).ofLp) i + 1
    exact le_add_of_nonneg_right zero_le_one
  · simp only [canonicalLinearProgram_def, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    norm_num

/-- The feasible region of `canonicalLinearProgram A c` is always nonempty. -/
theorem nonempty_canonicalLinearProgram_feasibleSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    (canonicalLinearProgram A c).feasibleSet.Nonempty :=
  ⟨onesVec n, onesVec_mem_canonicalLinearProgram_feasibleSet A c⟩

/-- Every canonical problem `canonicalLinearProgram A c` admits an optimal solution. -/
theorem exists_isOptimal_canonicalLinearProgram {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar, (canonicalLinearProgram A c).IsOptimal xStar :=
  (canonicalLinearProgram A c).exists_isOptimal_of_nonempty
    (nonempty_canonicalLinearProgram_feasibleSet A c)

/-- Concrete non-vacuous `2 × 3` witness at `κ = 1000`, verifying full rank `2`, spectral norms
`‖A‖ = 100` and `‖A.pinv‖ = 10`, exact condition number `1000`, feasibility of `onesVec 3`,
and existence of an optimal LP solution. -/
theorem canonicalProblem_witness_fin_two_three :
    let A := canonicalPaperMatrix 2 3 1000
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -2, 3]
    let P := canonicalLinearProgram A c
    A.rank = 2 ∧ ‖A‖ = 100 ∧ ‖A.pinv‖ = 10 ∧ A.pinvL2CondNumber = 1000 ∧
      onesVec 3 ∈ P.feasibleSet ∧ (∃ xStar, P.IsOptimal xStar) := by
  dsimp only
  obtain ⟨hrank, hnorm, hpinv, hcond⟩ :=
    canonicalPaperMatrix_spec (m := 2) (n := 3) (by decide) (by decide) (κ := 1000) (by norm_num)
  refine ⟨hrank, ?_, hpinv, hcond, onesVec_mem_canonicalLinearProgram_feasibleSet _ _,
    exists_isOptimal_canonicalLinearProgram _ _⟩
  rw [hnorm]
  norm_num

end CanonicalProblem

end Papers.arxiv_2407_18709
