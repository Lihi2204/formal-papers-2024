module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14895.OuterApproximation
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Hidden Convexity of the Quadratic Outer Approximation Problem: S-QCQP and KKT

Formalization of the S-QCQP problem formulation, the dimension condition, Slater's strict
feasibility under positive curvatures, and the KKT optimality characterization for S-QCQP
problems (Parts 1–2 of Section 7). The Lagrangian dual, Shor SDP relaxation, strong duality,
hidden convexity, and sphere-polyhedron feasibility reformulation are formalized in
`Papers.arxiv_2409_14895.HiddenConvexityDual`.

## Main declarations

* `Papers.arxiv_2409_14895.sqcqpObj`, `Papers.arxiv_2409_14895.sqcqpConstr`,
  `Papers.arxiv_2409_14895.sqcqpFeasible`, `Papers.arxiv_2409_14895.sqcqpOptVal`,
  `Papers.arxiv_2409_14895.sqcqpSolutionSet`: S-QCQP problem carriers and optimality
  predicates.
* `Papers.arxiv_2409_14895.SatisfiesDimCond`,
  `Papers.arxiv_2409_14895.exists_unit_orthogonal_of_satisfiesDimCond`,
  `Papers.arxiv_2409_14895.exists_slater_of_pos_curvatures`: dimension condition, orthogonal
  unit vector extraction, and Slater feasibility for positive curvatures.
* `Papers.arxiv_2409_14895.SatisfiesSQCQPKKT`, `Papers.arxiv_2409_14895.sqcqp_kkt_sufficient`,
  `Papers.arxiv_2409_14895.sqcqp_kkt_necessary`, `Papers.arxiv_2409_14895.sqcqp_kkt_iff`,
  `Papers.arxiv_2409_14895.counterexample_sqcqpcharcter_gamma_ne_zero`,
  `Papers.arxiv_2409_14895.witness_sqcqp_kkt_nondegenerate`: repaired KKT characterization for
  S-QCQP, counterexample to the nonzero-multiplier requirement, and non-degenerate witness.

## Source correspondence

Formalizes the first part of Section 7 of `CopyWeakConv.tex`
(`arXiv:2409.14895v1`):
* Equations , , .
* Condition  (`CopyWeakConv.tex:1540-1542`).
* Theorem  and  (`CopyWeakConv.tex:1546-1573`).

## Formalization notes

See `Papers/arxiv_2409_14895/README.md` (`## Formalization Notes`):
* Theorem  requires `γ ≠ 0`, which fails when an
  unconstrained minimizer lies in the feasible interior
  (`counterexample_sqcqpcharcter_gamma_ne_zero`).
(The minor slip `b_0 = 2z` instead of `-2z` in `CopyWeakConv.tex:1526` is normalized silently.)
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Part 1: S-QCQP Problem & Dimension Condition -/

section SQCQPDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Objective function `q₀(x) = a₀ ‖x‖^2 + ⟪b₀, x⟫ + c₀` of an S-QCQP problem. -/
def sqcqpObj (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) (x : E) : ℝ :=
  a₀ * ‖x‖ ^ 2 + ⟪b₀, x⟫ + c₀

/-- Definitional formula for `sqcqpObj`. -/
theorem sqcqpObj_def (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) :
    sqcqpObj a₀ b₀ c₀ = fun x ↦ a₀ * ‖x‖ ^ 2 + ⟪b₀, x⟫ + c₀ := by rfl

/-- Evaluation of `sqcqpObj`. -/
@[simp]
theorem sqcqpObj_apply (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) (x : E) :
    sqcqpObj a₀ b₀ c₀ x = a₀ * ‖x‖ ^ 2 + ⟪b₀, x⟫ + c₀ := by rfl

/-- Continuity of the S-QCQP objective `sqcqpObj`. -/
theorem continuous_sqcqpObj (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) : Continuous (sqcqpObj a₀ b₀ c₀) := by
  rw [sqcqpObj_def]
  exact ((continuous_const.mul (continuous_norm.pow 2)).add
    (continuous_const.inner continuous_id')).add continuous_const

/-- Exact quadratic expansion `‖x - z‖^2 = sqcqpObj 1 ((-2) • z) (‖z‖^2) x`. -/
theorem norm_sub_sq_eq_sqcqpObj (z x : E) :
    ‖x - z‖ ^ 2 = sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) x := by
  rw [sqcqpObj_apply, norm_sub_sq_real, real_inner_smul_left, real_inner_comm]
  ring

/-- Special case `sqcqpObj 1 0 0 x = ‖x‖^2`. -/
theorem sqcqpObj_one_zero_zero (x : E) : sqcqpObj 1 (0 : E) 0 x = ‖x‖ ^ 2 := by
  simp [sqcqpObj_apply]

/-- Relation between `sqcqpObj 1 ((-2) • z) (‖z‖^2)` and `quadObj z`. -/
theorem sqcqpObj_eq_two_mul_quadObj (z x : E) :
    sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) x = 2 * quadObj z x := by
  rw [← norm_sub_sq_eq_sqcqpObj, quadObj_apply]
  ring

/-- Quadratic constraint `q_i(x) = -a_i ‖x‖^2 + ⟪b_i, x⟫ + c_i`. -/
def sqcqpConstr (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (i : ι) (x : E) : ℝ :=
  -a i * ‖x‖ ^ 2 + ⟪b i, x⟫ + c i

/-- Definitional formula for `sqcqpConstr`. -/
theorem sqcqpConstr_def (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (i : ι) :
    sqcqpConstr a b c i = fun x ↦ -a i * ‖x‖ ^ 2 + ⟪b i, x⟫ + c i := by rfl

/-- Evaluation of `sqcqpConstr`. -/
@[simp]
theorem sqcqpConstr_apply (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (i : ι) (x : E) :
    sqcqpConstr a b c i x = -a i * ‖x‖ ^ 2 + ⟪b i, x⟫ + c i := by rfl

/-- `sqcqpConstr` agrees with `quadMinorantFun` from `OuterApproximation`. -/
theorem sqcqpConstr_eq_quadMinorantFun (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (i : ι) (x : E) :
    sqcqpConstr a b c i x = quadMinorantFun (a i) (b i) (c i) x := by
  rw [sqcqpConstr_apply, quadMinorantFun_apply]

/-- Continuity of each S-QCQP constraint `sqcqpConstr a b c i`. -/
theorem continuous_sqcqpConstr (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (i : ι) :
    Continuous (sqcqpConstr a b c i) := by
  rw [sqcqpConstr_def]
  exact ((continuous_const.mul (continuous_norm.pow 2)).add
    (continuous_const.inner continuous_id')).add continuous_const

/-- Feasible set `{x | ∀ i, q_i(x) ≤ 0}` of an S-QCQP problem. -/
def sqcqpFeasible (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) : Set E :=
  {x : E | ∀ i, sqcqpConstr a b c i x ≤ 0}

/-- Definitional formula for `sqcqpFeasible`. -/
theorem sqcqpFeasible_def (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    sqcqpFeasible a b c = {x : E | ∀ i, sqcqpConstr a b c i x ≤ 0} := by rfl

/-- Membership characterization for `sqcqpFeasible`. -/
@[simp]
theorem mem_sqcqpFeasible_iff {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {x : E} :
    x ∈ sqcqpFeasible a b c ↔ ∀ i, sqcqpConstr a b c i x ≤ 0 := Iff.rfl

/-- The feasible set `sqcqpFeasible a b c` is closed. -/
theorem isClosed_sqcqpFeasible (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    IsClosed (sqcqpFeasible a b c) := by
  have heq : sqcqpFeasible a b c = ⋂ i : ι, {x : E | sqcqpConstr a b c i x ≤ 0} := by
    ext x
    simp [sqcqpFeasible_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_sqcqpConstr a b c i) continuous_const

/-- Optimal value `inf_{x ∈ O_k} q₀(x)` of an S-QCQP problem. -/
def sqcqpOptVal (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) : ℝ :=
  sInf (sqcqpObj a₀ b₀ c₀ '' sqcqpFeasible a b c)

/-- Definitional formula for `sqcqpOptVal`. -/
theorem sqcqpOptVal_def (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    sqcqpOptVal a₀ b₀ c₀ a b c = sInf (sqcqpObj a₀ b₀ c₀ '' sqcqpFeasible a b c) := by rfl

/-- Whenever `a₀ > 0`, `sqcqpObj a₀ b₀ c₀` is bounded below on any set. -/
theorem bddBelow_sqcqpObj_image_of_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : E) (c₀ : ℝ) (S : Set E) :
    BddBelow (sqcqpObj a₀ b₀ c₀ '' S) := by
  refine ⟨c₀ - ‖b₀‖ ^ 2 / (4 * a₀), ?_⟩
  rintro _ ⟨x, _, rfl⟩
  rw [sqcqpObj_apply]
  have hcs : -‖b₀‖ * ‖x‖ ≤ ⟪b₀, x⟫ := by
    have h := real_inner_le_norm (-b₀) x
    rw [inner_neg_left, norm_neg] at h
    linarith
  have hsq : 0 ≤ (2 * a₀ * ‖x‖ - ‖b₀‖) ^ 2 := sq_nonneg _
  have hmul : 0 < 4 * a₀ := by linarith
  have hdiv : -(‖b₀‖ ^ 2 / (4 * a₀)) ≤ a₀ * ‖x‖ ^ 2 - ‖b₀‖ * ‖x‖ := by
    have hle : 0 ≤ (a₀ * ‖x‖ ^ 2 - ‖b₀‖ * ‖x‖) * (4 * a₀) + ‖b₀‖ ^ 2 := by nlinarith
    have hle' : -(‖b₀‖ ^ 2) ≤ (a₀ * ‖x‖ ^ 2 - ‖b₀‖ * ‖x‖) * (4 * a₀) := by linarith
    rw [← neg_div, div_le_iff₀ hmul]
    exact hle'
  linarith

/-- Lower bound `sqcqpOptVal ≤ sqcqpObj x` at any feasible point when the image is bounded
below. -/
theorem sqcqpOptVal_le_of_mem_sqcqpFeasible {a₀ : ℝ} {b₀ : E} {c₀ : ℝ}
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {x : E}
    (hbdd : BddBelow (sqcqpObj a₀ b₀ c₀ '' sqcqpFeasible a b c))
    (hx : x ∈ sqcqpFeasible a b c) :
    sqcqpOptVal a₀ b₀ c₀ a b c ≤ sqcqpObj a₀ b₀ c₀ x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Global solution set of an S-QCQP problem. -/
def sqcqpSolutionSet (a₀ : ℝ) (b₀ : E) (c₀ : ℝ) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) : Set E :=
  {x ∈ sqcqpFeasible a b c | IsMinOn (sqcqpObj a₀ b₀ c₀) (sqcqpFeasible a b c) x}

/-- Definitional formula for `sqcqpSolutionSet`. -/
theorem sqcqpSolutionSet_def (a₀ : ℝ) (b₀ : E) (c₀ : ℝ)
    (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    sqcqpSolutionSet a₀ b₀ c₀ a b c =
      {x ∈ sqcqpFeasible a b c | IsMinOn (sqcqpObj a₀ b₀ c₀) (sqcqpFeasible a b c) x} := by rfl

/-- Membership characterization for `sqcqpSolutionSet`. -/
@[simp]
theorem mem_sqcqpSolutionSet_iff {a₀ : ℝ} {b₀ : E} {c₀ : ℝ}
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {x : E} :
    x ∈ sqcqpSolutionSet a₀ b₀ c₀ a b c ↔
      x ∈ sqcqpFeasible a b c ∧ IsMinOn (sqcqpObj a₀ b₀ c₀) (sqcqpFeasible a b c) x := Iff.rfl

/-- Optimality characterization in terms of `sqcqpOptVal` when the objective image is bounded
below. -/
theorem mem_sqcqpSolutionSet_iff_optVal {a₀ : ℝ} {b₀ : E} {c₀ : ℝ}
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {x : E}
    (hbdd : BddBelow (sqcqpObj a₀ b₀ c₀ '' sqcqpFeasible a b c)) :
    x ∈ sqcqpSolutionSet a₀ b₀ c₀ a b c ↔
      x ∈ sqcqpFeasible a b c ∧ sqcqpObj a₀ b₀ c₀ x = sqcqpOptVal a₀ b₀ c₀ a b c := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm ?_ (sqcqpOptVal_le_of_mem_sqcqpFeasible hbdd hx)⟩
    exact le_csInf ⟨sqcqpObj a₀ b₀ c₀ x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
  · rintro ⟨hx, hval⟩
    exact ⟨hx, fun y hy ↦ hval.symm ▸ sqcqpOptVal_le_of_mem_sqcqpFeasible hbdd hy⟩

/-- Attainment of a global minimizer for `‖x - z‖^2` on any nonempty S-QCQP feasible set in a
finite-dimensional real inner product space. -/
theorem exists_mem_sqcqpSolutionSet_of_nonempty [FiniteDimensional ℝ E]
    (z : E) {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} (hne : (sqcqpFeasible a b c).Nonempty) :
    (sqcqpSolutionSet 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c).Nonempty := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    exists_isMinOn_quadObj_of_isClosed z (isClosed_sqcqpFeasible a b c) hne
  refine ⟨xStar, hxStar, fun y hy ↦ ?_⟩
  change sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) xStar ≤ sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) y
  rw [sqcqpObj_eq_two_mul_quadObj, sqcqpObj_eq_two_mul_quadObj]
  exact mul_le_mul_of_nonneg_left (hmin hy) (by positivity)

/-- Dimension condition (Condition ): the linear span of
`{b₀} ∪ range b` has dimension strictly less than `finrank ℝ E`. -/
def SatisfiesDimCond (b₀ : E) (b : ι → E) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ (insert b₀ (Set.range b))) < Module.finrank ℝ E

/-- Definitional formula for `SatisfiesDimCond`. -/
theorem satisfiesDimCond_def (b₀ : E) (b : ι → E) :
    SatisfiesDimCond b₀ b =
      (Module.finrank ℝ (Submodule.span ℝ (insert b₀ (Set.range b))) <
        Module.finrank ℝ E) := by rfl

/-- Characterization of `SatisfiesDimCond`. -/
@[simp]
theorem satisfiesDimCond_iff {b₀ : E} {b : ι → E} :
    SatisfiesDimCond b₀ b ↔
      Module.finrank ℝ (Submodule.span ℝ (insert b₀ (Set.range b))) <
        Module.finrank ℝ E := Iff.rfl

/-- Scaling `b₀` by a nonzero scalar preserves `SatisfiesDimCond`. -/
theorem satisfiesDimCond_smul_left {r : ℝ} (hr : r ≠ 0) (b₀ : E) (b : ι → E) :
    SatisfiesDimCond (r • b₀) b ↔ SatisfiesDimCond b₀ b := by
  have hspan : Submodule.span ℝ (insert (r • b₀) (Set.range b)) =
      Submodule.span ℝ (insert b₀ (Set.range b)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y (hy | hy)
      · rw [hy]
        exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ hy)
    · rw [Submodule.span_le]
      rintro y (hy | hy)
      · rw [hy]
        have hmem : r • b₀ ∈ Submodule.span ℝ (insert (r • b₀) (Set.range b)) :=
          Submodule.subset_span (Set.mem_insert _ _)
        simpa [inv_smul_smul₀ hr] using Submodule.smul_mem _ r⁻¹ hmem
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ hy)
  rw [satisfiesDimCond_iff, satisfiesDimCond_iff, hspan]

private lemma exists_unit_mem_orthogonal_of_satisfiesDimCond [FiniteDimensional ℝ E]
    {b₀ : E} {b : ι → E} (hdim : SatisfiesDimCond b₀ b) :
    ∃ u : E, u ∈ (Submodule.span ℝ (insert b₀ (Set.range b)))ᗮ ∧ ‖u‖ = 1 := by
  rw [satisfiesDimCond_iff] at hdim
  set V : Submodule ℝ E := Submodule.span ℝ (insert b₀ (Set.range b))
  have hadd := Submodule.finrank_add_finrank_orthogonal V
  have hpos : 0 < Module.finrank ℝ Vᗮ := by omega
  have hne_bot : Vᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨‖v‖⁻¹ • v, Vᗮ.smul_mem _ hv_mem, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- Under `SatisfiesDimCond b₀ b` in a finite-dimensional real inner product space, there exists a
unit vector orthogonal to `b₀` and every `b i`. -/
theorem exists_unit_orthogonal_of_satisfiesDimCond [FiniteDimensional ℝ E]
    {b₀ : E} {b : ι → E} (hdim : SatisfiesDimCond b₀ b) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪b₀, u⟫ = 0 ∧ ∀ i, ⟪b i, u⟫ = 0 := by
  obtain ⟨u, hu_orth, hu_norm⟩ := exists_unit_mem_orthogonal_of_satisfiesDimCond hdim
  refine ⟨u, hu_norm, ?_, fun i ↦ ?_⟩
  · exact hu_orth b₀ (Submodule.subset_span (Set.mem_insert _ _))
  · exact hu_orth (b i) (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

/-- If all curvatures `a i` are strictly positive over a finite index set in a nontrivial inner
product space, then Slater's strict feasibility condition holds. -/
theorem exists_slater_of_pos_curvatures [Nontrivial E] [Finite ι]
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ xTilde : E, ∀ i, sqcqpConstr a b c i xTilde < 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let t : ℝ := 1 + ∑ i : ι, (‖b i‖ + max (c i) 0 + 1) / a i
  have hterm_nonneg : ∀ i : ι, 0 ≤ (‖b i‖ + max (c i) 0 + 1) / a i := fun i ↦
    div_nonneg (by linarith [norm_nonneg (b i), le_max_right (c i) 0]) (ha i).le
  have ht_ge_one : 1 ≤ t := by
    have hsum : 0 ≤ ∑ i : ι, (‖b i‖ + max (c i) 0 + 1) / a i :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    dsimp only [t]
    linarith
  have ht_pos : 0 < t := by linarith
  refine ⟨t • u, fun i ↦ ?_⟩
  rw [sqcqpConstr_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos,
    real_inner_smul_right]
  have hlt : (‖b i‖ + max (c i) 0 + 1) / a i < t := by
    have hle : (‖b i‖ + max (c i) 0 + 1) / a i ≤
        ∑ j : ι, (‖b j‖ + max (c j) 0 + 1) / a j :=
      Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
    dsimp only [t]
    linarith
  have hmul_a : ‖b i‖ + max (c i) 0 + 1 < a i * t := by
    have h := (div_lt_iff₀ (ha i)).mp hlt
    linarith
  have hmul_t : (‖b i‖ + max (c i) 0 + 1) * t < a i * t ^ 2 := by
    have h := mul_lt_mul_of_pos_right hmul_a ht_pos
    linarith
  have hcs : ⟪b i, u⟫ ≤ ‖b i‖ := by
    simpa [hu] using real_inner_le_norm (b i) u
  have hcs_t : t * ⟪b i, u⟫ ≤ ‖b i‖ * t := by nlinarith
  have hc_le : c i ≤ max (c i) 0 * t := by
    have h1 : c i ≤ max (c i) 0 := le_max_left _ _
    have h2 : max (c i) 0 ≤ max (c i) 0 * t :=
      le_mul_of_one_le_right (le_max_right _ _) ht_ge_one
    linarith
  linarith

end SQCQPDefs

/-! ### Part 2: KKT Characterization for S-QCQP -/

section SQCQPKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Repaired KKT conditions for an S-QCQP problem at `xStar` with multiplier
`γ : ι → ℝ`, dropping the erroneous `γ ≠ 0` requirement of `arXiv:2409.14895v1`. -/
def SatisfiesSQCQPKKT [Fintype ι] (a₀ : ℝ) (b₀ : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ)
    (xStar : E) (γ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ γ i) ∧
  ((2 * a₀) • xStar + b₀ + ∑ i, γ i • (b i - (2 * a i) • xStar) = 0) ∧
  (∀ i, γ i * sqcqpConstr a b c i xStar = 0) ∧
  (0 ≤ a₀ - ∑ i, γ i * a i)

/-- Definitional formula for `SatisfiesSQCQPKKT`. -/
theorem satisfiesSQCQPKKT_def [Fintype ι] (a₀ : ℝ) (b₀ : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ)
    (xStar : E) (γ : ι → ℝ) :
    SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ =
      ((∀ i, 0 ≤ γ i) ∧
      ((2 * a₀) • xStar + b₀ + ∑ i, γ i • (b i - (2 * a i) • xStar) = 0) ∧
      (∀ i, γ i * sqcqpConstr a b c i xStar = 0) ∧
      (0 ≤ a₀ - ∑ i, γ i * a i)) := by rfl

/-- Characterization of `SatisfiesSQCQPKKT`. -/
@[simp]
theorem satisfiesSQCQPKKT_iff [Fintype ι] {a₀ : ℝ} {b₀ : E} {a : ι → ℝ} {b : ι → E} {c : ι → ℝ}
    {xStar : E} {γ : ι → ℝ} :
    SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ ↔
      (∀ i, 0 ≤ γ i) ∧
      ((2 * a₀) • xStar + b₀ + ∑ i, γ i • (b i - (2 * a i) • xStar) = 0) ∧
      (∀ i, γ i * sqcqpConstr a b c i xStar = 0) ∧
      (0 ≤ a₀ - ∑ i, γ i * a i) := Iff.rfl

private lemma kkt_stationarity_rewrite [Fintype ι] (a₀ : ℝ) (b₀ : E) (a : ι → ℝ) (b : ι → E)
    (xStar : E) (γ : ι → ℝ) :
    (2 * a₀) • xStar + b₀ + ∑ i, γ i • (b i - (2 * a i) • xStar) =
      (2 * (a₀ - ∑ i, γ i * a i)) • xStar + (b₀ + ∑ i, γ i • b i) := by
  have hsum : ∑ i, γ i • (b i - (2 * a i) • xStar) =
      (∑ i, γ i • b i) - (2 * ∑ i, γ i * a i) • xStar := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, mul_sub, sub_smul]
  abel

private lemma lagrangian_sub_eq_of_kkt [Fintype ι] {a₀ : ℝ} {b₀ : E} {c₀ : ℝ}
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {xStar : E} {γ : ι → ℝ}
    (hkkt : SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ) (x : E) :
    (sqcqpObj a₀ b₀ c₀ x + ∑ i, γ i * sqcqpConstr a b c i x) - sqcqpObj a₀ b₀ c₀ xStar =
      (a₀ - ∑ i, γ i * a i) * ‖x - xStar‖ ^ 2 := by
  rcases hkkt with ⟨_, hstat, hcomp, _⟩
  rw [kkt_stationarity_rewrite] at hstat
  set A : ℝ := a₀ - ∑ i, γ i * a i
  set B : E := b₀ + ∑ i, γ i • b i
  have hB : B = (-(2 * A)) • xStar := by
    have := eq_neg_of_add_eq_zero_right hstat
    simpa [neg_smul] using this
  have hcomp_sum : ∑ i, γ i * sqcqpConstr a b c i xStar = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcomp i
  have hexpand : ∀ y : E,
      sqcqpObj a₀ b₀ c₀ y + ∑ i, γ i * sqcqpConstr a b c i y =
        A * ‖y‖ ^ 2 + ⟪B, y⟫ + (c₀ + ∑ i, γ i * c i) := by
    intro y
    simp only [sqcqpObj_apply, sqcqpConstr_apply, A, B, inner_add_left, sum_inner,
      real_inner_smul_left]
    have hsplit : ∑ i, γ i * (-a i * ‖y‖ ^ 2 + ⟪b i, y⟫ + c i) =
        -(∑ i, γ i * a i) * ‖y‖ ^ 2 + (∑ i, γ i * ⟪b i, y⟫) + ∑ i, γ i * c i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 2
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    ring
  have hLx := hexpand x
  have hLxStar := hexpand xStar
  rw [hcomp_sum, add_zero] at hLxStar
  rw [hLx, hLxStar, hB, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm xStar x]
  ring

/-- KKT optimality implies the Lagrangian lower bound `q₀(x*) ≤ L(x, γ)` for all `x`. -/
theorem sqcqpObj_le_lagrangian_of_satisfiesSQCQPKKT [Fintype ι] {a₀ : ℝ} {b₀ : E} {c₀ : ℝ}
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {xStar : E} {γ : ι → ℝ}
    (hkkt : SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ) (x : E) :
    sqcqpObj a₀ b₀ c₀ xStar ≤ sqcqpObj a₀ b₀ c₀ x + ∑ i, γ i * sqcqpConstr a b c i x := by
  have hdiff := lagrangian_sub_eq_of_kkt (c₀ := c₀) hkkt x
  have hnn : 0 ≤ (a₀ - ∑ i, γ i * a i) * ‖x - xStar‖ ^ 2 :=
    mul_nonneg hkkt.2.2.2 (sq_nonneg _)
  linarith

/-- Sufficiency part of Theorem : a feasible point `xStar` satisfying
`SatisfiesSQCQPKKT` is a global minimizer of the S-QCQP problem (without requiring Slater's
condition or the dimension condition). -/
theorem sqcqp_kkt_sufficient [Fintype ι] {a₀ : ℝ} {b₀ : E} {c₀ : ℝ}
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {xStar : E} {γ : ι → ℝ}
    (hfeas : xStar ∈ sqcqpFeasible a b c)
    (hkkt : SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ) :
    xStar ∈ sqcqpSolutionSet a₀ b₀ c₀ a b c := by
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  change sqcqpObj a₀ b₀ c₀ xStar ≤ sqcqpObj a₀ b₀ c₀ x
  have hlag := sqcqpObj_le_lagrangian_of_satisfiesSQCQPKKT (c₀ := c₀) hkkt x
  have hnonpos : ∑ i, γ i * sqcqpConstr a b c i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hkkt.1 i) (hx i)
  linarith

private lemma quad_nonneg_imp_linear_eq_zero {p q : ℝ} (h : ∀ s : ℝ, 0 ≤ s * p + s ^ 2 * q) :
    p = 0 := by
  by_contra hp
  let d : ℝ := |q| + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hq : q ≤ d := by dsimp only [d]; linarith [le_abs_self q]
  let s : ℝ := -p / (2 * d)
  have hs := h s
  have hsq : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  have hle : s * p + s ^ 2 * q ≤ -(p ^ 2) / (4 * d) := by
    have hs2 : s ^ 2 * q ≤ s ^ 2 * d := mul_le_mul_of_nonneg_left hq (sq_nonneg s)
    have hcalc : s * p + s ^ 2 * d = -(p ^ 2) / (4 * d) := by
      dsimp only [s]
      field_simp [hd.ne']
      ring
    linarith
  have hneg : -(p ^ 2) / (4 * d) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- Convex separation multiplier extraction for a convex epigraph set `W` disjoint from `0`,
upward-closed in every coordinate, and satisfying a strict Slater condition on the second factor. -/
theorem separating_cone_multipliers [Fintype ι]
    {W : Set (WithLp 2 (ℝ × EuclideanSpace ℝ ι))}
    (hW_conv : Convex ℝ W) (hW_ne : W.Nonempty) (h0 : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) ∉ W)
    (hup_fst : ∀ w ∈ W, ∀ r : ℝ, 0 < r →
      WithLp.toLp 2 ((WithLp.ofLp w).fst + r, (WithLp.ofLp w).snd) ∈ W)
    (hup_snd : ∀ w ∈ W, ∀ (j : ι) (r : ℝ), 0 < r →
      ∃ w' ∈ W, (WithLp.ofLp w').fst = (WithLp.ofLp w).fst ∧
        (WithLp.ofLp w').snd.ofLp j = (WithLp.ofLp w).snd.ofLp j + r ∧
        ∀ i ≠ j, (WithLp.ofLp w').snd.ofLp i = (WithLp.ofLp w).snd.ofLp i)
    (hslater : ∃ w ∈ W, ∀ i, (WithLp.ofLp w).snd.ofLp i < 0) :
    ∃ γ : ι → ℝ, (∀ i, 0 ≤ γ i) ∧
      ∀ w ∈ W, 0 ≤ (WithLp.ofLp w).fst + ∑ i, γ i * (WithLp.ofLp w).snd.ofLp i := by
  classical
  obtain ⟨v, hv_ne, hv_nn⟩ := Convex.exists_ne_zero_forall_inner_nonneg hW_conv hW_ne h0
  let α : ℝ := (WithLp.ofLp v).fst
  let γ₀ : ι → ℝ := (WithLp.ofLp v).snd.ofLp
  have hpair : ∀ w ∈ W, 0 ≤ α * (WithLp.ofLp w).fst + ∑ i, γ₀ i * (WithLp.ofLp w).snd.ofLp i := by
    intro w hw
    have h := hv_nn w hw
    rw [WithLp.prod_inner_apply, real_inner_eq_re_inner,
      EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
      RCLike.re_to_real] at h
    have hcomm : ∑ i, (WithLp.ofLp w).snd.ofLp i * γ₀ i =
        ∑ i, γ₀ i * (WithLp.ofLp w).snd.ofLp i := by
      congr 1; ext i; ring
    have hmul : (WithLp.ofLp w).fst * α = α * (WithLp.ofLp w).fst := mul_comm _ _
    dsimp only [α, γ₀]
    linarith
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hα_nn : 0 ≤ α := by
    by_contra hlt
    push Not at hlt
    let s₀ := α * (WithLp.ofLp w₀).fst + ∑ i, γ₀ i * (WithLp.ofLp w₀).snd.ofLp i
    let r : ℝ := (|s₀| + 1) / (-α)
    have hr : 0 < r := div_pos (by positivity) (by linarith)
    have hmem := hup_fst w₀ hw₀ r hr
    have hnn := hpair _ hmem
    have hαr : α * r = -(|s₀| + 1) := by
      dsimp only [r]
      field_simp [hlt.ne]
    have h1 : α * ((WithLp.ofLp w₀).fst + r) + ∑ i, γ₀ i * (WithLp.ofLp w₀).snd.ofLp i =
        s₀ + α * r := by dsimp only [s₀]; ring
    linarith [le_abs_self s₀]
  have hγ₀_nn : ∀ j : ι, 0 ≤ γ₀ j := by
    intro j
    by_contra hlt
    push Not at hlt
    let s₀ := α * (WithLp.ofLp w₀).fst + ∑ i, γ₀ i * (WithLp.ofLp w₀).snd.ofLp i
    let r : ℝ := (|s₀| + 1) / (-γ₀ j)
    have hr : 0 < r := div_pos (by positivity) (by linarith)
    obtain ⟨w', hw', hfst, hj, hne⟩ := hup_snd w₀ hw₀ j r hr
    have hnn := hpair w' hw'
    rw [hfst] at hnn
    have hsum : ∑ i, γ₀ i * (WithLp.ofLp w').snd.ofLp i =
        (∑ i, γ₀ i * (WithLp.ofLp w₀).snd.ofLp i) + γ₀ j * r := by
      have h1 := (Finset.add_sum_erase Finset.univ
        (fun i ↦ γ₀ i * (WithLp.ofLp w').snd.ofLp i) (Finset.mem_univ j)).symm
      have h2 := (Finset.add_sum_erase Finset.univ
        (fun i ↦ γ₀ i * (WithLp.ofLp w₀).snd.ofLp i) (Finset.mem_univ j)).symm
      have herase : ∑ i ∈ Finset.univ.erase j, γ₀ i * (WithLp.ofLp w').snd.ofLp i =
          ∑ i ∈ Finset.univ.erase j, γ₀ i * (WithLp.ofLp w₀).snd.ofLp i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hne i (Finset.ne_of_mem_erase hi)]
      rw [h1, h2, hj, herase]
      ring
    rw [hsum] at hnn
    have hγr : γ₀ j * r = -(|s₀| + 1) := by
      dsimp only [r]
      field_simp [hlt.ne]
    linarith [le_abs_self s₀]
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hpos
    · exfalso
      have hγ_ne : ∃ j, γ₀ j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv_ne
        apply WithLp.ofLp_injective
        apply Prod.ext
        · exact hα0.symm
        · apply WithLp.ofLp_injective
          funext i
          exact hall i
      obtain ⟨j, hj⟩ := hγ_ne
      have hj_pos : 0 < γ₀ j := lt_of_le_of_ne (hγ₀_nn j) hj.symm
      obtain ⟨wS, hwS, hwS_neg⟩ := hslater
      have hnn := hpair wS hwS
      rw [← hα0, zero_mul, zero_add] at hnn
      have hsum_neg : ∑ i, γ₀ i * (WithLp.ofLp wS).snd.ofLp i < 0 := by
        have hle : ∑ i ∈ Finset.univ.erase j, γ₀ i * (WithLp.ofLp wS).snd.ofLp i ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦
            mul_nonpos_of_nonneg_of_nonpos (hγ₀_nn i) (hwS_neg i).le
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun i ↦ γ₀ i * (WithLp.ofLp wS).snd.ofLp i) (Finset.mem_univ j)
        have hterm : γ₀ j * (WithLp.ofLp wS).snd.ofLp j < 0 :=
          mul_neg_of_pos_of_neg hj_pos (hwS_neg j)
        linarith
      linarith
    · exact hpos
  refine ⟨fun i ↦ γ₀ i / α, fun i ↦ div_nonneg (hγ₀_nn i) hα_pos.le, fun w hw ↦ ?_⟩
  have h := hpair w hw
  have hdiv : 0 ≤ (α * (WithLp.ofLp w).fst + ∑ i, γ₀ i * (WithLp.ofLp w).snd.ofLp i) / α :=
    div_nonneg h hα_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div] at hdiv
  have heq : ∑ i, γ₀ i * (WithLp.ofLp w).snd.ofLp i / α =
      ∑ i, (γ₀ i / α) * (WithLp.ofLp w).snd.ofLp i := by
    congr 1; ext i; ring
  rwa [heq] at hdiv

/-- Necessity part of Theorem : under the dimension condition and Slater's
strict feasibility condition, every global minimizer `xStar` satisfies `SatisfiesSQCQPKKT`. -/
theorem sqcqp_kkt_necessary [FiniteDimensional ℝ E] [Fintype ι]
    {a₀ : ℝ} {b₀ : E} {c₀ : ℝ} {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {xStar : E}
    (hdim : SatisfiesDimCond b₀ b)
    (hslater : ∃ xTilde : E, ∀ i, sqcqpConstr a b c i xTilde < 0)
    (hopt : xStar ∈ sqcqpSolutionSet a₀ b₀ c₀ a b c) :
    ∃ γ : ι → ℝ, SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ := by
  classical
  set V : Submodule ℝ E := Submodule.span ℝ (insert b₀ (Set.range b))
  have hb₀_mem : b₀ ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hb_mem : ∀ i, b i ∈ V := fun i ↦
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  obtain ⟨u, hu_orth, hu_norm⟩ := exists_unit_mem_orthogonal_of_satisfiesDimCond hdim
  set fStar : ℝ := sqcqpObj a₀ b₀ c₀ xStar
  let W : Set (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :=
    {w | ∃ (y : V) (t : ℝ), ‖(y : E)‖ ^ 2 ≤ t ∧
      a₀ * t + ⟪b₀, (y : E)⟫ + c₀ - fStar < (WithLp.ofLp w).fst ∧
      ∀ i, -a i * t + ⟪b i, (y : E)⟫ + c i ≤ (WithLp.ofLp w).snd.ofLp i}
  have hW_conv : Convex ℝ W := by
    rintro w₁ ⟨y₁, t₁, hyt₁, hf₁, hc₁⟩ w₂ ⟨y₂, t₂, hyt₂, hf₂, hc₂⟩ p q hp hq hpq
    refine ⟨p • y₁ + q • y₂, p * t₁ + q * t₂, ?_, ?_, ?_⟩
    · have hnorm_le : ‖((p • y₁ + q • y₂ : V) : E)‖ ≤ p * ‖(y₁ : E)‖ + q * ‖(y₂ : E)‖ := by
        calc ‖p • (y₁ : E) + q • (y₂ : E)‖
            ≤ ‖p • (y₁ : E)‖ + ‖q • (y₂ : E)‖ := norm_add_le _ _
          _ = p * ‖(y₁ : E)‖ + q * ‖(y₂ : E)‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hp, abs_of_nonneg hq]
      have hsq_le : ‖((p • y₁ + q • y₂ : V) : E)‖ ^ 2 ≤
          (p * ‖(y₁ : E)‖ + q * ‖(y₂ : E)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hconv_sq : (p * ‖(y₁ : E)‖ + q * ‖(y₂ : E)‖) ^ 2 ≤
          p * ‖(y₁ : E)‖ ^ 2 + q * ‖(y₂ : E)‖ ^ 2 := by
        have hdiff : p * ‖(y₁ : E)‖ ^ 2 + q * ‖(y₂ : E)‖ ^ 2 -
            (p * ‖(y₁ : E)‖ + q * ‖(y₂ : E)‖) ^ 2 =
            p * q * (‖(y₁ : E)‖ - ‖(y₂ : E)‖) ^ 2 := by
          have hp1 : p = 1 - q := by linarith
          rw [hp1]; ring
        have hnn : 0 ≤ p * q * (‖(y₁ : E)‖ - ‖(y₂ : E)‖) ^ 2 := by positivity
        linarith
      nlinarith
    · have hlhs : a₀ * (p * t₁ + q * t₂) + ⟪b₀, ((p • y₁ + q • y₂ : V) : E)⟫ + c₀ - fStar =
          p * (a₀ * t₁ + ⟪b₀, (y₁ : E)⟫ + c₀ - fStar) +
            q * (a₀ * t₂ + ⟪b₀, (y₂ : E)⟫ + c₀ - fStar) := by
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, inner_add_right,
          real_inner_smul_right]
        have hc_eq : c₀ - fStar = p * (c₀ - fStar) + q * (c₀ - fStar) := by
          rw [← add_mul, hpq, one_mul]
        linarith
      rw [hlhs]
      have hrhs : (WithLp.ofLp (p • w₁ + q • w₂)).fst =
          p * (WithLp.ofLp w₁).fst + q * (WithLp.ofLp w₂).fst := rfl
      rw [hrhs]
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · have hq1 : q = 1 := by linarith
        subst hq1; simpa using hf₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hf₁ hp_pos)
          (mul_le_mul_of_nonneg_left hf₂.le hq)
    · intro i
      have hlhs : -a i * (p * t₁ + q * t₂) + ⟪b i, ((p • y₁ + q • y₂ : V) : E)⟫ + c i =
          p * (-a i * t₁ + ⟪b i, (y₁ : E)⟫ + c i) +
            q * (-a i * t₂ + ⟪b i, (y₂ : E)⟫ + c i) := by
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, inner_add_right,
          real_inner_smul_right]
        have hc_eq : c i = p * c i + q * c i := by rw [← add_mul, hpq, one_mul]
        linarith
      rw [hlhs]
      have hrhs : (WithLp.ofLp (p • w₁ + q • w₂)).snd.ofLp i =
          p * (WithLp.ofLp w₁).snd.ofLp i + q * (WithLp.ofLp w₂).snd.ofLp i := rfl
      rw [hrhs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hc₁ i) hp)
        (mul_le_mul_of_nonneg_left (hc₂ i) hq)
  have hproj_inner : ∀ (z : E) (v : E), v ∈ V → ⟪v, V.starProjection z⟫ = ⟪v, z⟫ := by
    intro z v hv
    have h0 := Submodule.starProjection_inner_eq_zero (K := V) z v hv
    rw [real_inner_comm, inner_sub_right] at h0
    linarith
  have hproj_norm : ∀ z : E, ‖V.starProjection z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection z V
    linarith [sq_nonneg ‖Vᗮ.starProjection z‖]
  let yStar : V := ⟨V.starProjection xStar, V.starProjection_apply_mem xStar⟩
  have hW_ne : W.Nonempty := by
    refine ⟨WithLp.toLp 2 (1, 0), yStar, ‖xStar‖ ^ 2, hproj_norm xStar, ?_, fun i ↦ ?_⟩
    · simp only [yStar]
      rw [hproj_inner xStar b₀ hb₀_mem]
      dsimp only [fStar]; rw [sqcqpObj_apply]; linarith
    · simp only [PiLp.zero_apply, yStar]
      rw [hproj_inner xStar (b i) (hb_mem i)]
      exact hopt.1 i
  have h0_not_mem : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) ∉ W := by
    rintro ⟨y, t, hyt, hlt, hc⟩
    let x : E := (y : E) + Real.sqrt (t - ‖(y : E)‖ ^ 2) • u
    have hyu : ⟪(y : E), u⟫ = 0 := hu_orth (y : E) y.2
    have hnorm_x : ‖x‖ ^ 2 = t := by
      dsimp only [x]
      rw [norm_add_sq_real, real_inner_smul_right, hyu, mul_zero, mul_zero, add_zero,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
      ring
    have hb₀_x : ⟪b₀, x⟫ = ⟪b₀, (y : E)⟫ := by
      dsimp only [x]
      rw [inner_add_right, real_inner_smul_right, hu_orth b₀ hb₀_mem, mul_zero, add_zero]
    have hb_x : ∀ i, ⟪b i, x⟫ = ⟪b i, (y : E)⟫ := by
      intro i
      dsimp only [x]
      rw [inner_add_right, real_inner_smul_right, hu_orth (b i) (hb_mem i), mul_zero, add_zero]
    have hx_feas : x ∈ sqcqpFeasible a b c := by
      intro i
      rw [sqcqpConstr_apply, hnorm_x, hb_x i]
      simpa using hc i
    have hx_lt : sqcqpObj a₀ b₀ c₀ x < fStar := by
      rw [sqcqpObj_apply, hnorm_x, hb₀_x]
      have hfst : (WithLp.ofLp (0 : WithLp 2 (ℝ × EuclideanSpace ℝ ι))).fst = 0 := rfl
      rw [hfst] at hlt
      linarith
    exact not_lt_of_ge (hopt.2 hx_feas) hx_lt
  have hslater_W : ∃ w ∈ W, ∀ i, (WithLp.ofLp w).snd.ofLp i < 0 := by
    obtain ⟨xTilde, hxTilde⟩ := hslater
    let yTilde : V := ⟨V.starProjection xTilde, V.starProjection_apply_mem xTilde⟩
    refine ⟨WithLp.toLp 2 (sqcqpObj a₀ b₀ c₀ xTilde - fStar + 1,
      WithLp.toLp 2 (fun i ↦ sqcqpConstr a b c i xTilde)), ?_, fun i ↦ ?_⟩
    · refine ⟨yTilde, ‖xTilde‖ ^ 2, hproj_norm xTilde, ?_, fun i ↦ ?_⟩
      · simp only [yTilde]
        rw [hproj_inner xTilde b₀ hb₀_mem, sqcqpObj_apply]
        linarith
      · simp only [yTilde]
        rw [hproj_inner xTilde (b i) (hb_mem i), sqcqpConstr_apply]
    · exact hxTilde i
  obtain ⟨γ, hγ_nn, hsep⟩ := separating_cone_multipliers hW_conv hW_ne h0_not_mem
    (fun w ⟨y, t, hyt, hlt, hc⟩ r hr ↦ ⟨y, t, hyt, by simpa using lt_add_of_lt_of_pos hlt hr, hc⟩)
    (fun w ⟨y, t, hyt, hlt, hc⟩ j r hr ↦ by
      refine ⟨WithLp.toLp 2 ((WithLp.ofLp w).fst,
        WithLp.toLp 2 (fun i ↦ if i = j then (WithLp.ofLp w).snd.ofLp i + r
          else (WithLp.ofLp w).snd.ofLp i)),
        ⟨y, t, hyt, hlt, fun i ↦ ?_⟩, rfl, by simp, fun i hi ↦ by simp [hi]⟩
      by_cases h : i = j
      · simp only [h, ↓reduceIte]
        linarith [hc j]
      · simp only [h, ↓reduceIte]
        exact hc i)
    hslater_W
  set A : ℝ := a₀ - ∑ i, γ i * a i
  set B : E := b₀ + ∑ i, γ i • b i
  set C : ℝ := c₀ + ∑ i, γ i * c i
  have hB_mem : B ∈ V := V.add_mem hb₀_mem (V.sum_mem fun i _ ↦ V.smul_mem _ (hb_mem i))
  have hlb : ∀ (y : V) (t : ℝ), ‖(y : E)‖ ^ 2 ≤ t → fStar ≤ A * t + ⟪B, (y : E)⟫ + C := by
    intro y t hyt
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (fStar - (A * t + ⟪B, (y : E)⟫ + C)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let w : WithLp 2 (ℝ × EuclideanSpace ℝ ι) :=
      WithLp.toLp 2 (a₀ * t + ⟪b₀, (y : E)⟫ + c₀ - fStar + ε,
        WithLp.toLp 2 (fun i ↦ -a i * t + ⟪b i, (y : E)⟫ + c i))
    have hw : w ∈ W := ⟨y, t, hyt, by simp [w, hε], fun i ↦ by simp [w]⟩
    have hnn := hsep w hw
    simp only [w] at hnn
    have hrew : (a₀ * t + ⟪b₀, (y : E)⟫ + c₀ - fStar + ε) +
        ∑ i, γ i * (-a i * t + ⟪b i, (y : E)⟫ + c i) =
        (A * t + ⟪B, (y : E)⟫ + C) - fStar + ε := by
      simp only [A, B, C, inner_add_left, sum_inner, real_inner_smul_left]
      have hsplit : ∑ i, γ i * (-a i * t + ⟪b i, (y : E)⟫ + c i) =
          -(∑ i, γ i * a i) * t + (∑ i, γ i * ⟪b i, (y : E)⟫) + ∑ i, γ i * c i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 2
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit]; ring
    rw [hrew] at hnn
    dsimp only [ε] at hnn
    linarith
  have hA_nn : 0 ≤ A := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := (|C - fStar| + 1) / (-A)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have h := hlb 0 t (by simpa using ht)
    simp only [Submodule.coe_zero, inner_zero_right, add_zero] at h
    have hAt : A * t = -(|C - fStar| + 1) := by
      dsimp only [t]
      field_simp [hlt.ne]
    linarith [le_abs_self (C - fStar)]
  have hB_yStar : ⟪B, (yStar : E)⟫ = ⟪B, xStar⟫ := hproj_inner xStar B hB_mem
  have heval_xStar : A * ‖xStar‖ ^ 2 + ⟪B, (yStar : E)⟫ + C =
      fStar + ∑ i, γ i * sqcqpConstr a b c i xStar := by
    rw [hB_yStar]
    simp only [A, B, C, fStar, sqcqpObj_apply, sqcqpConstr_apply, inner_add_left, sum_inner,
      real_inner_smul_left]
    have hsplit : ∑ i, γ i * (-a i * ‖xStar‖ ^ 2 + ⟪b i, xStar⟫ + c i) =
        -(∑ i, γ i * a i) * ‖xStar‖ ^ 2 + (∑ i, γ i * ⟪b i, xStar⟫) + ∑ i, γ i * c i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 2
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]; ring
  have hcomp_sum_nn : 0 ≤ ∑ i, γ i * sqcqpConstr a b c i xStar := by
    have h := hlb yStar (‖xStar‖ ^ 2) (hproj_norm xStar)
    linarith
  have hcomp : ∀ i, γ i * sqcqpConstr a b c i xStar = 0 := by
    have hnonpos : ∀ i ∈ (Finset.univ : Finset ι), γ i * sqcqpConstr a b c i xStar ≤ 0 :=
      fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hγ_nn i) (hopt.1 i)
    have hsum0 : ∑ i, γ i * sqcqpConstr a b c i xStar = 0 :=
      le_antisymm (Finset.sum_nonpos hnonpos) hcomp_sum_nn
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 i (Finset.mem_univ i)
  have heq_xStar : A * ‖xStar‖ ^ 2 + ⟪B, (yStar : E)⟫ + C = fStar := by
    rw [heval_xStar, Finset.sum_eq_zero fun i _ ↦ hcomp i, add_zero]
  have hpyth : ‖xStar‖ ^ 2 = ‖(yStar : E)‖ ^ 2 + ‖xStar - (yStar : E)‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection xStar V
    rwa [Submodule.starProjection_orthogonal_val] at h
  have heq_xStar_split : A * ‖(yStar : E)‖ ^ 2 + A * ‖xStar - (yStar : E)‖ ^ 2 +
      ⟪B, (yStar : E)⟫ + C = fStar := by
    rw [hpyth, mul_add] at heq_xStar
    exact heq_xStar
  have horth_vanish : A * ‖xStar - (yStar : E)‖ ^ 2 = 0 := by
    have h := hlb yStar (‖(yStar : E)‖ ^ 2) le_rfl
    have hle : A * ‖xStar - (yStar : E)‖ ^ 2 ≤ 0 := by linarith
    exact le_antisymm hle (mul_nonneg hA_nn (sq_nonneg _))
  have hsmul_eq : (2 * A) • xStar = (2 * A) • (yStar : E) := by
    rcases mul_eq_zero.mp horth_vanish with hA0 | hnorm0
    · simp [hA0]
    · have hx_eq : xStar = (yStar : E) :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      rw [hx_eq]
  have hV_stat : (2 * A) • (yStar : E) + B = 0 := by
    have heq_yStar : A * ‖(yStar : E)‖ ^ 2 + ⟪B, (yStar : E)⟫ + C = fStar := by
      linarith [heq_xStar_split, horth_vanish]
    let d : V := ⟨(2 * A) • (yStar : E) + B,
      V.add_mem (V.smul_mem _ yStar.2) hB_mem⟩
    have hquad : ∀ s : ℝ, 0 ≤ s * ⟪(2 * A) • (yStar : E) + B, (d : E)⟫ +
        s ^ 2 * (A * ‖(d : E)‖ ^ 2) := by
      intro s
      have h := hlb (yStar + s • d) (‖((yStar + s • d : V) : E)‖ ^ 2) le_rfl
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at h
      rw [norm_add_sq_real (yStar : E), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right (yStar : E), inner_add_right B, real_inner_smul_right B] at h
      have hexp : ⟪(2 * A) • (yStar : E) + B, (d : E)⟫ =
          2 * A * ⟪(yStar : E), (d : E)⟫ + ⟪B, (d : E)⟫ := by
        rw [inner_add_left, real_inner_smul_left]
      rw [hexp]
      nlinarith
    have hzero := quad_nonneg_imp_linear_eq_zero hquad
    have hnorm0 : ‖(2 * A) • (yStar : E) + B‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hzero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  refine ⟨γ, hγ_nn, ?_, hcomp, hA_nn⟩
  rw [kkt_stationarity_rewrite, hsmul_eq]
  exact hV_stat

/-- Combined Theorem : under the dimension condition and Slater's
condition, a feasible point `xStar` is globally optimal if and only if there exists `γ`
satisfying `SatisfiesSQCQPKKT`. -/
theorem sqcqp_kkt_iff [FiniteDimensional ℝ E] [Fintype ι]
    {a₀ : ℝ} {b₀ : E} {c₀ : ℝ} {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {xStar : E}
    (hdim : SatisfiesDimCond b₀ b)
    (hslater : ∃ xTilde : E, ∀ i, sqcqpConstr a b c i xTilde < 0)
    (hfeas : xStar ∈ sqcqpFeasible a b c) :
    xStar ∈ sqcqpSolutionSet a₀ b₀ c₀ a b c ↔
      ∃ γ : ι → ℝ, SatisfiesSQCQPKKT a₀ b₀ a b c xStar γ :=
  ⟨sqcqp_kkt_necessary hdim hslater, fun ⟨_, hkkt⟩ ↦ sqcqp_kkt_sufficient hfeas hkkt⟩

/-- Counterexample to the `γ ≠ 0` requirement in Theorem :
on `ℝ^2` with `q₀(x) = ‖x‖^2` and a single inactive constraint `q₁(x) = -‖x‖^2 - 1 ≤ 0`, both the
dimension condition and Slater's condition hold and `x* = 0` is the unique global minimizer, yet
every multiplier `γ` satisfying the KKT conditions must be `0`. -/
theorem counterexample_sqcqpcharcter_gamma_ne_zero :
    let b₀ : EuclideanSpace ℝ (Fin 2) := 0
    let a : Fin 1 → ℝ := ![1]
    let b : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let c : Fin 1 → ℝ := ![-1]
    SatisfiesDimCond b₀ b ∧
    (∃ xTilde : EuclideanSpace ℝ (Fin 2), ∀ i, sqcqpConstr a b c i xTilde < 0) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ sqcqpSolutionSet 1 b₀ 0 a b c ∧
    (∀ γ : Fin 1 → ℝ, SatisfiesSQCQPKKT 1 b₀ a b c 0 γ → γ = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satisfiesDimCond_iff]
    have hspan : Submodule.span ℝ
        (insert (0 : EuclideanSpace ℝ (Fin 2)) (Set.range (![0] : Fin 1 → _))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro x (rfl | ⟨i, rfl⟩)
      · rfl
      · fin_cases i; rfl
    rw [hspan, finrank_bot, finrank_euclideanSpace_fin]
    norm_num
  · refine ⟨0, fun i ↦ ?_⟩
    fin_cases i
    simp [sqcqpConstr_apply]
  · refine ⟨fun i ↦ ?_, fun x _ ↦ ?_⟩
    · fin_cases i
      simp [sqcqpConstr_apply]
    · change sqcqpObj 1 (0 : EuclideanSpace ℝ (Fin 2)) 0 0 ≤
        sqcqpObj 1 (0 : EuclideanSpace ℝ (Fin 2)) 0 x
      simp only [sqcqpObj_apply, norm_zero, sq, mul_zero, inner_zero_left, add_zero, one_mul]
      exact mul_self_nonneg ‖x‖
  · intro γ hkkt
    have h0 := hkkt.2.2.1 0
    simp only [sqcqpConstr_apply, Matrix.cons_val_zero, norm_zero, sq, mul_zero,
      inner_zero_left, add_zero, zero_add] at h0
    ext i
    fin_cases i
    change γ 0 = 0
    linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `SatisfiesDimCond`, Slater's
condition, `SatisfiesSQCQPKKT`, and `sqcqp_kkt_iff`: on `ℝ^3` with two quadratic constraints
`q₁(x) = -‖x‖^2 + 2 x₀ + 3` and `q₂(x) = -‖x‖^2 + x₁ + 1` and center `z = (2, 0, 0)`, the span of
`{-2 z, b₁, b₂}` has dimension strictly between `0` and `3`, Slater's condition holds, the first
constraint is active at `x* = (3, 0, 0) ≠ 0`, `γ = (1 / 2, 0)` satisfies `SatisfiesSQCQPKKT` with
`γ₁ > 0`, and `x*` is a global minimizer of `sqcqpObj 1 ((-2) • z) (‖z‖^2)` on
`sqcqpFeasible a b c`. -/
theorem witness_sqcqp_kkt_nondegenerate :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let z : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e₀
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e₀, e₁]
    let c : Fin 2 → ℝ := ![3, 1]
    let xStar : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e₀
    let γ : Fin 2 → ℝ := ![1 / 2, 0]
    z ≠ 0 ∧
    (∀ i, 0 < a i) ∧
    (∀ i, b i ≠ 0) ∧
    0 < Module.finrank ℝ (Submodule.span ℝ (insert ((-2 : ℝ) • z) (Set.range b))) ∧
    SatisfiesDimCond ((-2 : ℝ) • z) b ∧
    (∃ xHat : EuclideanSpace ℝ (Fin 3), ∀ i, sqcqpConstr a b c i xHat < 0) ∧
    xStar ∈ sqcqpFeasible a b c ∧
    xStar ≠ 0 ∧
    sqcqpConstr a b c 0 xStar = 0 ∧
    SatisfiesSQCQPKKT 1 ((-2 : ℝ) • z) a b c xStar γ ∧
    (∃ i, 0 < γ i) ∧
    IsMinOn (sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2)) (sqcqpFeasible a b c) xStar := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set z : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e₀
  set a : Fin 2 → ℝ := ![1, 1]
  set b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e₀, e₁]
  set c : Fin 2 → ℝ := ![3, 1]
  set xStar : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e₀
  set γ : Fin 2 → ℝ := ![1 / 2, 0]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₀_norm] at this
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [e₁] at this
  have he₂_ne : e₂ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [e₂] at this
  have hinner00 : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hinner10 : ⟪e₁, e₀⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hinner02 : ⟪e₀, e₂⟫ = 0 := by
    simp [e₀, e₂, EuclideanSpace.inner_single_left]
  have hinner12 : ⟪e₁, e₂⟫ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have hz_ne : z ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have ha_pos : ∀ i, 0 < a i := by
    intro i; fin_cases i <;> simp [a]
  have hb_ne : ∀ i, b i ≠ 0 := by
    intro i; fin_cases i
    · exact smul_ne_zero (by norm_num) he₀_ne
    · exact he₁_ne
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ (insert ((-2 : ℝ) • z) (Set.range b))
  have hV_pos : 0 < Module.finrank ℝ V := by
    have hne : V ≠ ⊥ := by
      intro hbot
      have hmem : b 1 ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self 1))
      rw [hbot] at hmem
      exact hb_ne 1 hmem
    by_contra hle
    have h0 : Module.finrank ℝ V = 0 := by omega
    exact hne (Submodule.finrank_eq_zero.mp h0)
  have hdim : SatisfiesDimCond ((-2 : ℝ) • z) b := by
    rw [satisfiesDimCond_iff]
    have he₂_orth : e₂ ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro y (rfl | ⟨i, rfl⟩)
        · simp [z, real_inner_smul_left, hinner02]
        · fin_cases i
          · simp [b, real_inner_smul_left, hinner02]
          · simp [b, hinner12]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [real_inner_smul_left, hx, mul_zero]
    have hVorth_ne : Vᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot] at he₂_orth
      exact he₂_ne he₂_orth
    have hVorth_pos : 0 < Module.finrank ℝ Vᗮ := by
      by_contra hle
      have h0 : Module.finrank ℝ Vᗮ = 0 := by omega
      exact hVorth_ne (Submodule.finrank_eq_zero.mp h0)
    have hadd := Submodule.finrank_add_finrank_orthogonal V
    change Module.finrank ℝ V < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    omega
  have ha1 : a 1 = 1 := rfl
  have hb1 : b 1 = e₁ := rfl
  have hc1 : c 1 = 1 := rfl
  have hslater : ∃ xHat : EuclideanSpace ℝ (Fin 3), ∀ i, sqcqpConstr a b c i xHat < 0 := by
    refine ⟨(4 : ℝ) • e₀, fun i ↦ ?_⟩
    fin_cases i
    · change sqcqpConstr a b c 0 ((4 : ℝ) • e₀) < 0
      simp only [sqcqpConstr_apply, a, b, c, Matrix.cons_val_zero, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, hinner00]
      norm_num
    · change sqcqpConstr a b c 1 ((4 : ℝ) • e₀) < 0
      simp only [sqcqpConstr_apply, ha1, hb1, hc1, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        real_inner_smul_right, hinner10]
      norm_num
  have hactive : sqcqpConstr a b c 0 xStar = 0 := by
    simp only [sqcqpConstr_apply, a, b, c, xStar, Matrix.cons_val_zero, norm_smul, he₀_norm,
      mul_one, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, hinner00]
    norm_num
  have hfeas : xStar ∈ sqcqpFeasible a b c := by
    intro i; fin_cases i
    · exact hactive.le
    · change sqcqpConstr a b c 1 xStar ≤ 0
      simp only [sqcqpConstr_apply, ha1, hb1, hc1, xStar, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, real_inner_smul_right, hinner10]
      norm_num
  have hxStar_ne : xStar ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hkkt : SatisfiesSQCQPKKT 1 ((-2 : ℝ) • z) a b c xStar γ := by
    rw [satisfiesSQCQPKKT_iff]
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [γ]
    · simp only [Fin.sum_univ_two, a, b, γ, z, xStar, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_smul, smul_sub, smul_smul]
      module
    · fin_cases i
      · change γ 0 * sqcqpConstr a b c 0 xStar = 0
        rw [hactive, mul_zero]
      · simp [γ]
    · simp only [Fin.sum_univ_two, a, γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hγ_pos : ∃ i, 0 < γ i := ⟨0, by simp [γ]⟩
  have hmin : IsMinOn (sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2)) (sqcqpFeasible a b c) xStar :=
    ((sqcqp_kkt_iff hdim hslater hfeas).mpr ⟨γ, hkkt⟩).2
  exact ⟨hz_ne, ha_pos, hb_ne, hV_pos, hdim, hslater, hfeas, hxStar_ne, hactive, hkkt, hγ_pos, hmin⟩

end SQCQPKKT

end Papers.arxiv_2409_14895
