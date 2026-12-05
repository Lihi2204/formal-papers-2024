module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v1, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03023.Basic
public import Papers.arxiv_2410_03023.ClippingAndSmoothness
public import Papers.arxiv_2410_03023.Applications.GraphLaplacian
public import Papers.arxiv_2410_03023.Applications.NetworkFlows
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Benchmark Instantiation: Budget Sets, MCCF, MaxFlow, and $\lambda_2$ in `(CAoLF)`

This module formalizes Section 5 of Latypov and Dorn (`arXiv:2410.03023v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), instantiating `(SWCM)` and `(CAoLF)` on the
three network optimization benchmarks:

- **Budget feasible set**: `budgetSet` ($K = \{b \ge 0 : c_b^\top b \le B\}$), nonemptiness,
  convexity, compactness for positive prices $c_b$, and closure of the nonnegativity orthant
  under coordinatewise gray-region projection `projGray`.
- **MCCF wiring**: coordinatewise decreasing monotonicity of `mccfOptCost`, soundness of
  `(CAoLF)` feasibility for `(SWCM)` on `PiLp 1` and `EuclideanSpace ℝ`, and existence of an
  optimal `(CAoLF)` capacity allocation on `budgetSet`.
- **Maximization-competitiveness bridges**: the general `(1 - γ) * v ≤ g b` and shifted-loss
  competitiveness theorems for coordinatewise increasing Lipschitz objectives, specialized to
  `maxFlowValue` (`p = 1, 2`) and `weightedAlgebraicConnectivity` $\lambda_2$ (`p = 1, 2, ∞`),
  along with a combined multi-metric `(CAoLF)` existence and competitiveness theorem over
  `budgetSet`.
- **Concrete non-degenerate triangle instantiation**: an explicit connected `K₃` graph
  (`triangleGraph`, `triangleGraph_card`), directed quiver (`triangleQuiver`) on `Fin 3` with
  strictly positive routing costs, rental penalties, budget prices, positive demands, strictly
  positive reference `MaxFlow` and $\lambda_2$, and simultaneous `(CAoLF)` optimal
  competitiveness (`triangle_multiMetric_caolf_optimal`).

## Main declarations

- `budgetSet`, `budgetSet_nonempty`, `budgetSet_convex`, `budgetSet_compact`,
  `nonneg_hybrid_mem_orthant`.
- `hasCoordMonotonicityPiLp_mccfOptCost`, `mccf_caolfFeasible_implies_swcmFeasible`,
  `exists_isCaolfOptimal_mccf`, `exists_isCaolfOptimal_mccf_swcm_piLp1`,
  `exists_isCaolfOptimal_mccf_swcm_euclidean`.
- `le_of_norm_clipLiteral_decreasing_le`,
  `sub_le_one_add_mul_of_norm_clipLiteral_decreasing_le`,
  `maxFlowValue_competitiveness_piLp1`, `maxFlowValue_competitiveness_euclidean`,
  `weightedAlgebraicConnectivity_competitiveness_L1`,
  `weightedAlgebraicConnectivity_competitiveness_L2`,
  `weightedAlgebraicConnectivity_competitiveness_Linf`.
- `undirWeight`, `multiMetricCaolf_competitiveness_piLp1`,
  `multiMetricCaolf_competitiveness_euclidean`, `exists_isCaolfOptimal_multiMetric_euclidean`.
- `triangleGraph`, `triangleGraph_connected`, `triangleGraph_card`, `triangleQuiver`,
  `one_le_mccfOptCost_triangle`, `three_le_maxFlowValue_triangleRef1`, `triangle_lambda2_pos`,
  `triangle_multiMetric_caolf_optimal`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2410_03023

open Finset TauCeti

/-! ### 1. Budget Feasible Set and Nonnegativity Orthant Closure -/

section BudgetSet

variable {ι : Type*}

/-- Budget-constrained nonnegative capacity feasible set
`K = {b : (∀ j, 0 ≤ b.ofLp j) ∧ ∑ j, c_b j * b.ofLp j ≤ B}` in `PiLp p (fun _ : ι ↦ ℝ)`. -/
def budgetSet [Fintype ι] (p : ℝ≥0∞) (c_b : ι → ℝ) (B : ℝ) :
    Set (PiLp p (fun _ : ι ↦ ℝ)) :=
  {b | (∀ j, 0 ≤ b.ofLp j) ∧ ∑ j, c_b j * b.ofLp j ≤ B}

/-- Definitional equality for `budgetSet`. -/
theorem budgetSet_def [Fintype ι] (p : ℝ≥0∞) (c_b : ι → ℝ) (B : ℝ) :
    budgetSet p c_b B = {b | (∀ j, 0 ≤ b.ofLp j) ∧ ∑ j, c_b j * b.ofLp j ≤ B} :=
  (rfl)

/-- Membership characterization for `budgetSet`. -/
@[simp, grind =]
theorem mem_budgetSet_iff [Fintype ι] {p : ℝ≥0∞} {c_b : ι → ℝ} {B : ℝ}
    {b : PiLp p (fun _ : ι ↦ ℝ)} :
    b ∈ budgetSet p c_b B ↔ (∀ j, 0 ≤ b.ofLp j) ∧ ∑ j, c_b j * b.ofLp j ≤ B :=
  Iff.rfl

/-- Every vector in `budgetSet p c_b B` lies in the nonnegativity orthant. -/
theorem budgetSet_subset_nonneg [Fintype ι] (p : ℝ≥0∞) (c_b : ι → ℝ) (B : ℝ) :
    budgetSet p c_b B ⊆ {b : PiLp p (fun _ : ι ↦ ℝ) | ∀ j, 0 ≤ b.ofLp j} :=
  fun _ hb ↦ hb.1

/-- Nonemptiness of `budgetSet p c_b B` whenever the budget `B` is nonnegative. -/
theorem budgetSet_nonempty [Fintype ι] {p : ℝ≥0∞} {c_b : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    (budgetSet p c_b B).Nonempty := by
  refine ⟨0, fun _ ↦ le_rfl, ?_⟩
  simpa using hB

/-- Convexity of `budgetSet p c_b B`. -/
theorem budgetSet_convex [Fintype ι] (p : ℝ≥0∞) (c_b : ι → ℝ) (B : ℝ) :
    Convex ℝ (budgetSet p c_b B) := by
  intro x hx y hy a b ha hb hab
  rw [mem_budgetSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · change 0 ≤ a * x.ofLp j + b * y.ofLp j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · have hsum :
        (∑ j, c_b j * (a • x + b • y).ofLp j) =
          a * (∑ j, c_b j * x.ofLp j) + b * (∑ j, c_b j * y.ofLp j) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    calc
      a * (∑ j, c_b j * x.ofLp j) + b * (∑ j, c_b j * y.ofLp j)
        ≤ a * B + b * B :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = (a + b) * B := by ring
      _ = B := by rw [hab, one_mul]

/-- Closedness of `budgetSet p c_b B` in `PiLp p`. -/
theorem budgetSet_isClosed [Fintype ι] (p : ℝ≥0∞) (c_b : ι → ℝ) (B : ℝ) :
    IsClosed (budgetSet p c_b B) := by
  have h1 : IsClosed {b : PiLp p (fun _ : ι ↦ ℝ) | ∀ j, 0 ≤ b.ofLp j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j)
  have hlin : Continuous (fun b : PiLp p (fun _ : ι ↦ ℝ) ↦ ∑ j, c_b j * b.ofLp j) :=
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j)
  have h2 : IsClosed {b : PiLp p (fun _ : ι ↦ ℝ) | ∑ j, c_b j * b.ofLp j ≤ B} :=
    isClosed_le hlin continuous_const
  exact h1.inter h2

/-- Compactness of `budgetSet p c_b B` when all budget prices `c_b j` are strictly positive. -/
theorem budgetSet_compact [Fintype ι] {p : ℝ≥0∞} {c_b : ι → ℝ} (hc : ∀ j, 0 < c_b j) (B : ℝ) :
    IsCompact (budgetSet p c_b B) := by
  let box : Set (ι → ℝ) := Set.Icc (0 : ι → ℝ) (fun j ↦ B / c_b j)
  have hbox : IsCompact (WithLp.toLp p '' box) :=
    isCompact_Icc.image (PiLp.continuous_toLp p (fun _ : ι ↦ ℝ))
  refine hbox.of_isClosed_subset (budgetSet_isClosed p c_b B) fun b hb ↦ ?_
  rw [mem_budgetSet_iff] at hb
  refine ⟨b.ofLp, ⟨hb.1, fun j ↦ ?_⟩, rfl⟩
  have hterm : c_b j * b.ofLp j ≤ ∑ k, c_b k * b.ofLp k :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (hc k).le (hb.1 k)) (Finset.mem_univ j)
  exact (le_div_iff₀' (hc j)).mpr (hterm.trans hb.2)

/-- The nonnegativity orthant is closed under `projGray dir b_ref b` when both `b_ref` and `b` are
nonnegative. -/
theorem nonneg_projGray (dir : ι → CoordMonotonicity) {b_ref b : ι → ℝ}
    (h_ref : ∀ j, 0 ≤ b_ref j) (hb : ∀ j, 0 ≤ b j) (j : ι) :
    0 ≤ projGray dir b_ref b j := by
  rcases projGray_apply_eq_or dir b_ref b j with h | h <;> rw [h]
  · exact h_ref j
  · exact hb j

/-- Projecting a nonnegative `PiLp` vector against a nonnegative reference vector stays in the
nonnegativity orthant. -/
theorem projGray_mem_nonnegOrthant {p : ℝ≥0∞} (dir : ι → CoordMonotonicity)
    {b_ref b : PiLp p (fun _ : ι ↦ ℝ)}
    (h_ref : ∀ j, 0 ≤ b_ref.ofLp j) (hb : ∀ j, 0 ≤ b.ofLp j) :
    WithLp.toLp p (projGray dir b_ref.ofLp b.ofLp) ∈
      {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j, 0 ≤ x.ofLp j} :=
  fun j ↦ nonneg_projGray dir h_ref hb j

/-- Every coordinatewise hybrid vector between a nonnegative reference vector `b_ref` and
`projGray dir b_ref b` for nonnegative `b` stays in the nonnegativity orthant. -/
theorem nonneg_hybrid_mem_orthant {p : ℝ≥0∞} (dir : ι → CoordMonotonicity)
    {b_ref b : PiLp p (fun _ : ι ↦ ℝ)}
    (h_ref : ∀ j, 0 ≤ b_ref.ofLp j) (hb : ∀ j, 0 ≤ b.ofLp j)
    {z : ι → ℝ}
    (hz : ∀ j, z j = b_ref.ofLp j ∨ z j = projGray dir b_ref.ofLp b.ofLp j) :
    WithLp.toLp p z ∈ {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j, 0 ≤ x.ofLp j} := by
  intro j
  rcases hz j with hzj | hzj <;> rw [WithLp.ofLp_toLp, hzj]
  · exact h_ref j
  · exact nonneg_projGray dir h_ref hb j

end BudgetSet

/-! ### 2. Wiring `MCCF` into `(CAoLF)` and `(SWCM)` -/

section MccfWiring

variable {V : Type*} {Q : V → V → Type*} {κ : Type*}
  [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype κ]

/-- `mccfOptCost` (viewed via `lpToAssignment`) has coordinatewise decreasing monotonicity on
`Set.univ` in `PiLp p` when routing and rental costs `c, cₐ` are nonnegative. -/
theorem hasCoordMonotonicityPiLp_mccfOptCost (p : ℝ≥0∞) {c cₐ : Assignment Q ℝ}
    (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ) (d : κ → V → ℝ) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .decreasing) Set.univ
      (fun x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        mccfOptCost Q c cₐ d (lpToAssignment x)) := by
  rw [hasCoordMonotonicityPiLp_iff]
  intro j x _ y _ heq hle
  refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
  refine mccfOptCost_antitone hc hcₐ d fun u v e ↦ ?_
  rw [lpToAssignment_apply, lpToAssignment_apply]
  by_cases hje : (⟨u, v, e⟩ : Σ u v, Q u v) = j
  · subst hje; exact hle
  · exact (heq ⟨u, v, e⟩ hje).le

/-- General `(CAoLF)`-to-`(SWCM)` soundness for `MCCF` on `PiLp p` (`1 ≤ p`) given
`LipschitzOnWith` bounds for each scenario. -/
theorem mccf_caolfFeasible_implies_swcmFeasible {ι' : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set (PiLp p (fun _ : Σ u v, Q u v ↦ ℝ))} {c cₐ : Assignment Q ℝ}
    (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ) (D : ι' → κ → V → ℝ)
    (b_ref : ι' → PiLp p (fun _ : Σ u v, Q u v ↦ ℝ)) {v M : ι' → ℝ}
    (hM : ∀ i, 0 < M i)
    (hlip : ∀ i, LipschitzOnWith (Real.toNNReal (M i))
      (fun x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        mccfOptCost Q c cₐ (D i) (lpToAssignment x)) Set.univ)
    (hv : ∀ i, v i = mccfOptCost Q c cₐ (D i) (lpToAssignment (b_ref i)))
    {γ : ℝ} {b : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ)}
    (h : CaolfFeasible p K (fun _ _ ↦ .decreasing) b_ref v M γ b) :
    SwcmFeasible K (fun i x ↦ mccfOptCost Q c cₐ (D i) (lpToAssignment x)) v γ b := by
  refine swcmFeasible_iff.mpr ⟨h.mem, h.nonneg, fun i ↦ ?_⟩
  exact le_one_add_mul_of_norm_clipLiteral_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
    (hasCoordMonotonicityPiLp_mccfOptCost p hc hcₐ (D i)) (hM i) (hlip i) (hv i)
    (h.norm_clipLiteral_le i)

private lemma lipschitzOnWith_mccfOptCost_piLp1_of_le {c cₐ : Assignment Q ℝ}
    (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ) (d : κ → V → ℝ) {M : ℝ} (hM : 0 < M)
    (hM_bound : ∀ u v (e : Q u v), cₐ e ≤ M) :
    LipschitzOnWith (Real.toNNReal M)
      (fun x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        mccfOptCost Q c cₐ d (lpToAssignment x)) Set.univ := by
  refine (lipschitzWith_mccfOptCost_piLp1 hc hcₐ d).lipschitzOnWith.weaken ?_
  refine Finset.sup_le fun a _ ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hcₐ a.1 a.2.1 a.2.2),
    Real.coe_toNNReal _ hM.le]
  exact hM_bound a.1 a.2.1 a.2.2

private lemma lipschitzOnWith_mccfOptCost_euclidean_of_le {c cₐ : Assignment Q ℝ}
    (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ) (d : κ → V → ℝ) {M : ℝ} (hM : 0 < M)
    (hM_bound : ‖assignmentToLp 2 cₐ‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal M)
      (fun x : EuclideanSpace ℝ (Σ u v, Q u v) ↦
        mccfOptCost Q c cₐ d (lpToAssignment x)) Set.univ := by
  refine (lipschitzWith_mccfOptCost_euclidean hc hcₐ d).lipschitzOnWith.weaken ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM.le]
  exact hM_bound

/-- Soundness of `(CAoLF)` feasibility for `(SWCM)` on `PiLp 1` for `MCCF` scenarios `D`. -/
theorem mccf_caolfFeasible_implies_swcmFeasible_piLp1 {ι' : Type*}
    {K : Set (PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ))} {c cₐ : Assignment Q ℝ}
    (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ) (D : ι' → κ → V → ℝ)
    (b_ref : ι' → PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ)) {v M : ι' → ℝ}
    (hM : ∀ i, 0 < M i) (hM_bound : ∀ i u v (e : Q u v), cₐ e ≤ M i)
    (hv : ∀ i, v i = mccfOptCost Q c cₐ (D i) (lpToAssignment (b_ref i)))
    {γ : ℝ} {b : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ)}
    (h : CaolfFeasible 1 K (fun _ _ ↦ .decreasing) b_ref v M γ b) :
    SwcmFeasible K (fun i x ↦ mccfOptCost Q c cₐ (D i) (lpToAssignment x)) v γ b :=
  mccf_caolfFeasible_implies_swcmFeasible hc hcₐ D b_ref hM
    (fun i ↦ lipschitzOnWith_mccfOptCost_piLp1_of_le hc hcₐ (D i) (hM i) (hM_bound i)) hv h

/-- Soundness of `(CAoLF)` feasibility for `(SWCM)` on `EuclideanSpace ℝ` for `MCCF` scenarios
`D`. -/
theorem mccf_caolfFeasible_implies_swcmFeasible_euclidean {ι' : Type*}
    {K : Set (EuclideanSpace ℝ (Σ u v, Q u v))} {c cₐ : Assignment Q ℝ}
    (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ) (D : ι' → κ → V → ℝ)
    (b_ref : ι' → EuclideanSpace ℝ (Σ u v, Q u v)) {v M : ι' → ℝ}
    (hM : ∀ i, 0 < M i) (hM_bound : ∀ i, ‖assignmentToLp 2 cₐ‖ ≤ M i)
    (hv : ∀ i, v i = mccfOptCost Q c cₐ (D i) (lpToAssignment (b_ref i)))
    {γ : ℝ} {b : EuclideanSpace ℝ (Σ u v, Q u v)}
    (h : CaolfFeasible 2 K (fun _ _ ↦ .decreasing) b_ref v M γ b) :
    SwcmFeasible K (fun i x ↦ mccfOptCost Q c cₐ (D i) (lpToAssignment x)) v γ b :=
  mccf_caolfFeasible_implies_swcmFeasible hc hcₐ D b_ref hM
    (fun i ↦ lipschitzOnWith_mccfOptCost_euclidean_of_le hc hcₐ (D i) (hM i) (hM_bound i))
    hv h

/-- Existence of an optimal `(CAoLF)` capacity allocation for `MCCF` over `budgetSet p c_b B`. -/
theorem exists_isCaolfOptimal_mccf {ι' : Type*} [Finite ι'] [Nonempty ι']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {c_b : (Σ u v, Q u v) → ℝ} (hc_b : ∀ a, 0 < c_b a)
    {B : ℝ} (hB : 0 ≤ B) (b_ref : ι' → PiLp p (fun _ : Σ u v, Q u v ↦ ℝ))
    {v M : ι' → ℝ} (hv : ∀ i, 0 < v i) (hM : ∀ i, 0 < M i) :
    ∃ γStar bStar,
      IsCaolfOptimal p (budgetSet p c_b B) (fun _ _ ↦ .decreasing) b_ref v M γStar bStar :=
  exists_isCaolfOptimal (budgetSet_nonempty hB) (budgetSet_compact hc_b B)
    (fun _ _ ↦ .decreasing) b_ref hM hv

/-- Existence of an optimal `(CAoLF)` allocation over `budgetSet 1 c_b B` satisfying `(SWCM)`
competitiveness for all `MCCF` scenarios `D`. -/
theorem exists_isCaolfOptimal_mccf_swcm_piLp1 {ι' : Type*} [Finite ι'] [Nonempty ι']
    {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    {c_b : (Σ u v, Q u v) → ℝ} (hc_b : ∀ a, 0 < c_b a) {B : ℝ} (hB : 0 ≤ B)
    (D : ι' → κ → V → ℝ) (b_ref : ι' → PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ))
    {v M : ι' → ℝ} (hv : ∀ i, v i = mccfOptCost Q c cₐ (D i) (lpToAssignment (b_ref i)))
    (hv_pos : ∀ i, 0 < v i) (hM : ∀ i, 0 < M i) (hM_bound : ∀ i u v (e : Q u v), cₐ e ≤ M i) :
    ∃ γStar bStar,
      IsCaolfOptimal 1 (budgetSet 1 c_b B) (fun _ _ ↦ .decreasing) b_ref v M γStar bStar ∧
        SwcmFeasible (budgetSet 1 c_b B)
          (fun i x ↦ mccfOptCost Q c cₐ (D i) (lpToAssignment x)) v γStar bStar := by
  obtain ⟨γStar, bStar, hopt⟩ :=
    exists_isCaolfOptimal_mccf hc_b hB b_ref hv_pos hM
  exact ⟨γStar, bStar, hopt,
    mccf_caolfFeasible_implies_swcmFeasible_piLp1 hc hcₐ D b_ref hM hM_bound hv hopt.feasible⟩

/-- Existence of an optimal `(CAoLF)` allocation over `budgetSet 2 c_b B` in `EuclideanSpace ℝ`
satisfying `(SWCM)` competitiveness for all `MCCF` scenarios `D`. -/
theorem exists_isCaolfOptimal_mccf_swcm_euclidean {ι' : Type*} [Finite ι'] [Nonempty ι']
    {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    {c_b : (Σ u v, Q u v) → ℝ} (hc_b : ∀ a, 0 < c_b a) {B : ℝ} (hB : 0 ≤ B)
    (D : ι' → κ → V → ℝ) (b_ref : ι' → EuclideanSpace ℝ (Σ u v, Q u v))
    {v M : ι' → ℝ} (hv : ∀ i, v i = mccfOptCost Q c cₐ (D i) (lpToAssignment (b_ref i)))
    (hv_pos : ∀ i, 0 < v i) (hM : ∀ i, 0 < M i)
    (hM_bound : ∀ i, ‖assignmentToLp 2 cₐ‖ ≤ M i) :
    ∃ γStar bStar,
      IsCaolfOptimal 2 (budgetSet 2 c_b B) (fun _ _ ↦ .decreasing) b_ref v M γStar bStar ∧
        SwcmFeasible (budgetSet 2 c_b B)
          (fun i x ↦ mccfOptCost Q c cₐ (D i) (lpToAssignment x)) v γStar bStar := by
  obtain ⟨γStar, bStar, hopt⟩ :=
    exists_isCaolfOptimal_mccf hc_b hB b_ref hv_pos hM
  exact ⟨γStar, bStar, hopt,
    mccf_caolfFeasible_implies_swcmFeasible_euclidean hc hcₐ D b_ref hM hM_bound hv
      hopt.feasible⟩

end MccfWiring

/-! ### 3. Maximization-Competitiveness Bridges for `MaxFlow` and $\lambda_2$ -/

section MaximizationCompetitiveness

variable {ι : Type*}

/-- Negating a coordinatewise increasing function yields a coordinatewise decreasing function. -/
theorem hasCoordMonotonicityPiLp_neg_of_increasing {p : ℝ≥0∞}
    {S : Set (PiLp p (fun _ : ι ↦ ℝ))} {g : PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    (hg : HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S g) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .decreasing) S (-g) := by
  rw [hasCoordMonotonicityPiLp_iff] at hg ⊢
  intro j x hx y hy heq hle
  refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
  exact neg_le_neg ((hg j x hx y hy heq hle).1 rfl)

/-- Shifting a negated coordinatewise increasing function by a constant `C` preserves
coordinatewise decreasing monotonicity. -/
theorem hasCoordMonotonicityPiLp_const_sub_of_increasing {p : ℝ≥0∞}
    {S : Set (PiLp p (fun _ : ι ↦ ℝ))} {g : PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    (hg : HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S g) (C : ℝ) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .decreasing) S (fun x ↦ C - g x) := by
  rw [hasCoordMonotonicityPiLp_iff] at hg ⊢
  intro j x hx y hy heq hle
  refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
  exact sub_le_sub_left ((hg j x hx y hy heq hle).1 rfl) C

private lemma lipschitzOnWith_const_sub {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0}
    {g : α → ℝ} {S : Set α} (hg : LipschitzOnWith K g S) (C : ℝ) :
    LipschitzOnWith K (fun x ↦ C - g x) S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h : dist (C - g x) (C - g y) = dist (g x) (g y) := by
    simp only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
  rw [h]
  exact hg.dist_le_mul x hx y hy

/-- General `(CAoLF)` maximization-competitiveness bridge: if `g` is coordinatewise increasing on
`S` and `M`-Lipschitz on `S`, then controlling the decreasing-clipping norm
`‖clipLiteral (fun _ ↦ .decreasing) b b_ref‖ ≤ (γ * v) / M` (with `v = g b_ref`) guarantees
`(1 - γ) * v ≤ g b`. -/
theorem le_of_norm_clipLiteral_decreasing_le [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (PiLp p (fun _ : ι ↦ ℝ))} {g : PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {b_ref b : PiLp p (fun _ : ι ↦ ℝ)} {M γ v : ℝ} (hb : b ∈ S)
    (hmem : ∀ z : ι → ℝ,
      (∀ j : ι, z j = b_ref.ofLp j ∨
        z j = projGray (fun _ ↦ .decreasing) b_ref.ofLp b.ofLp j) →
      WithLp.toLp p z ∈ S)
    (hmono : HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S g) (hM : 0 < M)
    (hlip : LipschitzOnWith (Real.toNNReal M) g S) (hv : v = g b_ref)
    (hclip : ‖WithLp.toLp p (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * v) / M) :
    (1 - γ) * v ≤ g b := by
  let y : PiLp p (fun _ : ι ↦ ℝ) :=
    WithLp.toLp p (projGray (fun _ ↦ .decreasing) b_ref.ofLp b.ofLp)
  have hyS : y ∈ S := hmem _ fun _ ↦ Or.inr rfl
  have hneg : (-g) y ≤ (-g) b_ref :=
    apply_projGray_le_of_hasCoordMonotonicityPiLp
      (hasCoordMonotonicityPiLp_neg_of_increasing hmono) hmem
  have hgy : v ≤ g y := by
    rw [hv]
    exact neg_le_neg_iff.mp hneg
  have hsub : b - y = WithLp.toLp p (clipSigned (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp) := by
    change WithLp.toLp p (b.ofLp - projGray (fun _ ↦ .decreasing) b_ref.ofLp b.ofLp) = _
    rw [sub_projGray_eq_clipSigned]
  have hnorm : ‖y - b‖ ≤ (γ * v) / M := by
    rw [norm_sub_rev, hsub, norm_toLp_clipSigned_eq_clipLiteral]
    exact hclip
  have hdiff : g y - g b ≤ γ * v := by
    have h1 : g y - g b ≤ |g y - g b| := le_abs_self _
    have h2 : |g y - g b| ≤ M * ‖y - b‖ :=
      (lipschitzOnWith_iff_abs_sub_le hM.le).mp hlip y hyS b hb
    have h3 : M * ‖y - b‖ ≤ M * ((γ * v) / M) := mul_le_mul_of_nonneg_left hnorm hM.le
    have h4 : M * ((γ * v) / M) = γ * v := mul_div_cancel₀ _ hM.ne'
    exact h1.trans (h2.trans (h3.trans_eq h4))
  linarith

/-- Shifted-loss `(SWCM)` competitiveness bridge for a coordinatewise increasing `M`-Lipschitz
function `g` on `S`: controlling the decreasing-clipping norm relative to `vLoss = C - g b_ref`
guarantees `C - g b ≤ (1 + γ) * (C - g b_ref)`. -/
theorem sub_le_one_add_mul_of_norm_clipLiteral_decreasing_le [Fintype ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : Set (PiLp p (fun _ : ι ↦ ℝ))} {g : PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {b_ref b : PiLp p (fun _ : ι ↦ ℝ)} {C M γ vLoss : ℝ} (hb : b ∈ S)
    (hmem : ∀ z : ι → ℝ,
      (∀ j : ι, z j = b_ref.ofLp j ∨
        z j = projGray (fun _ ↦ .decreasing) b_ref.ofLp b.ofLp j) →
      WithLp.toLp p z ∈ S)
    (hmono : HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S g) (hM : 0 < M)
    (hlip : LipschitzOnWith (Real.toNNReal M) g S) (hv : vLoss = C - g b_ref)
    (hclip : ‖WithLp.toLp p (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * vLoss) / M) :
    C - g b ≤ (1 + γ) * (C - g b_ref) := by
  have h := le_one_add_mul_of_norm_clipLiteral_le hb hmem
    (hasCoordMonotonicityPiLp_const_sub_of_increasing hmono C) hM
    (lipschitzOnWith_const_sub hlip C) hv hclip
  simpa only [hv] using h

end MaximizationCompetitiveness

section MaxFlowSpecialization

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- `maxFlowValue` is coordinatewise increasing on any subset `S` of `PiLp p`. -/
theorem hasCoordMonotonicityPiLp_maxFlowValue (p : ℝ≥0∞)
    (S : Set (PiLp p (fun _ : Σ u v, Q u v ↦ ℝ))) (s t : V) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S
      (fun x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        maxFlowValue Q (lpToAssignment x) s t) := by
  rw [hasCoordMonotonicityPiLp_iff]
  intro j x _ y _ heq hle
  refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
  refine maxFlowValue_mono (fun u v e ↦ ?_) s t
  rw [lpToAssignment_apply, lpToAssignment_apply]
  by_cases hje : (⟨u, v, e⟩ : Σ u v, Q u v) = j
  · subst hje; exact hle
  · exact (heq ⟨u, v, e⟩ hje).le

/-- `-maxFlowValue` is coordinatewise decreasing on any subset `S` of `PiLp p`. -/
theorem hasCoordMonotonicityPiLp_neg_maxFlowValue (p : ℝ≥0∞)
    (S : Set (PiLp p (fun _ : Σ u v, Q u v ↦ ℝ))) (s t : V) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .decreasing) S
      (fun x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        -maxFlowValue Q (lpToAssignment x) s t) :=
  hasCoordMonotonicityPiLp_neg_of_increasing (hasCoordMonotonicityPiLp_maxFlowValue p S s t)

private lemma lipschitzOnWith_maxFlowValue_piLp1_nonneg (s t : V) {M : ℝ} (hM : 1 ≤ M) :
    LipschitzOnWith (Real.toNNReal M)
      (fun x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) ↦ maxFlowValue Q (lpToAssignment x) s t)
      {x | ∀ j, 0 ≤ x.ofLp j} := by
  have hset :
      {x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) | ∀ j, 0 ≤ x.ofLp j} =
        {x | 0 ≤ lpToAssignment x} := by
    ext x
    constructor
    · intro hx u v e
      simpa [lpToAssignment_apply] using hx ⟨u, v, e⟩
    · intro hx a
      simpa [lpToAssignment_apply] using hx a.1 a.2.1 a.2.2
  rw [hset]
  refine (lipschitzOnWith_maxFlowValue_piLp1 s t).weaken ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (zero_le_one.trans hM)]
  exact hM

private lemma lipschitzOnWith_maxFlowValue_euclidean_nonneg (s t : V) {M : ℝ} (hM : 0 < M)
    (hM_bound : Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M) :
    LipschitzOnWith (Real.toNNReal M)
      (fun x : EuclideanSpace ℝ (Σ u v, Q u v) ↦ maxFlowValue Q (lpToAssignment x) s t)
      {x | ∀ j, 0 ≤ x.ofLp j} := by
  have hset :
      {x : EuclideanSpace ℝ (Σ u v, Q u v) | ∀ j, 0 ≤ x.ofLp j} = {x | 0 ≤ x} :=
    rfl
  rw [hset]
  refine (lipschitzOnWith_maxFlowValue_euclidean s t).weaken ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Real.coe_toNNReal _ hM.le]
  exact hM_bound

/-- Maximization-competitiveness for `maxFlowValue` on the nonnegativity orthant in `PiLp 1`. -/
theorem maxFlowValue_competitiveness_piLp1 {s t : V}
    {b_ref b : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ)}
    (hb : ∀ j, 0 ≤ b.ofLp j) (h_ref : ∀ j, 0 ≤ b_ref.ofLp j)
    {M γ v : ℝ} (hM : 1 ≤ M) (hv : v = maxFlowValue Q (lpToAssignment b_ref) s t)
    (hclip : ‖WithLp.toLp 1 (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * v) / M) :
    (1 - γ) * v ≤ maxFlowValue Q (lpToAssignment b) s t :=
  le_of_norm_clipLiteral_decreasing_le hb
    (fun _ hz ↦ nonneg_hybrid_mem_orthant (fun _ ↦ .decreasing) h_ref hb hz)
    (hasCoordMonotonicityPiLp_maxFlowValue 1 _ s t) (zero_lt_one.trans_le hM)
    (lipschitzOnWith_maxFlowValue_piLp1_nonneg s t hM) hv hclip

/-- Maximization-competitiveness for `maxFlowValue` on the nonnegativity orthant in
`EuclideanSpace ℝ`. -/
theorem maxFlowValue_competitiveness_euclidean {s t : V}
    {b_ref b : EuclideanSpace ℝ (Σ u v, Q u v)}
    (hb : ∀ j, 0 ≤ b.ofLp j) (h_ref : ∀ j, 0 ≤ b_ref.ofLp j)
    {M γ v : ℝ} (hM : 0 < M) (hM_bound : Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M)
    (hv : v = maxFlowValue Q (lpToAssignment b_ref) s t)
    (hclip : ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * v) / M) :
    (1 - γ) * v ≤ maxFlowValue Q (lpToAssignment b) s t :=
  le_of_norm_clipLiteral_decreasing_le hb
    (fun _ hz ↦ nonneg_hybrid_mem_orthant (fun _ ↦ .decreasing) h_ref hb hz)
    (hasCoordMonotonicityPiLp_maxFlowValue 2 _ s t) hM
    (lipschitzOnWith_maxFlowValue_euclidean_nonneg s t hM hM_bound) hv hclip

/-- Shifted-loss `(SWCM)` competitiveness for `C - maxFlowValue` on `PiLp 1`. -/
theorem maxFlowValue_shifted_competitiveness_piLp1 {s t : V}
    {b_ref b : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ)}
    (hb : ∀ j, 0 ≤ b.ofLp j) (h_ref : ∀ j, 0 ≤ b_ref.ofLp j)
    {C M γ vLoss : ℝ} (hM : 1 ≤ M) (hv : vLoss = C - maxFlowValue Q (lpToAssignment b_ref) s t)
    (hclip : ‖WithLp.toLp 1 (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * vLoss) / M) :
    C - maxFlowValue Q (lpToAssignment b) s t ≤
      (1 + γ) * (C - maxFlowValue Q (lpToAssignment b_ref) s t) :=
  sub_le_one_add_mul_of_norm_clipLiteral_decreasing_le hb
    (fun _ hz ↦ nonneg_hybrid_mem_orthant (fun _ ↦ .decreasing) h_ref hb hz)
    (hasCoordMonotonicityPiLp_maxFlowValue 1 _ s t) (zero_lt_one.trans_le hM)
    (lipschitzOnWith_maxFlowValue_piLp1_nonneg s t hM) hv hclip

/-- Shifted-loss `(SWCM)` competitiveness for `C - maxFlowValue` on `EuclideanSpace ℝ`. -/
theorem maxFlowValue_shifted_competitiveness_euclidean {s t : V}
    {b_ref b : EuclideanSpace ℝ (Σ u v, Q u v)}
    (hb : ∀ j, 0 ≤ b.ofLp j) (h_ref : ∀ j, 0 ≤ b_ref.ofLp j)
    {C M γ vLoss : ℝ} (hM : 0 < M) (hM_bound : Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M)
    (hv : vLoss = C - maxFlowValue Q (lpToAssignment b_ref) s t)
    (hclip : ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * vLoss) / M) :
    C - maxFlowValue Q (lpToAssignment b) s t ≤
      (1 + γ) * (C - maxFlowValue Q (lpToAssignment b_ref) s t) :=
  sub_le_one_add_mul_of_norm_clipLiteral_decreasing_le hb
    (fun _ hz ↦ nonneg_hybrid_mem_orthant (fun _ ↦ .decreasing) h_ref hb hz)
    (hasCoordMonotonicityPiLp_maxFlowValue 2 _ s t) hM
    (lipschitzOnWith_maxFlowValue_euclidean_nonneg s t hM hM_bound) hv hclip

end MaxFlowSpecialization

section AlgebraicConnectivitySpecialization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `weightedAlgebraicConnectivity` is coordinatewise increasing on `PiLp p` edge capacities. -/
theorem hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity (p : ℝ≥0∞)
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Set (PiLp p (fun _ : G.edgeFinset ↦ ℝ)))
    (hcard : 2 ≤ Fintype.card V) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S
      (fun x : PiLp p (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) := by
  rw [hasCoordMonotonicityPiLp_iff]
  intro j x _ y _ heq hle
  refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
  refine weightedAlgebraicConnectivity_mono G (fun e he ↦ ?_) hcard
  rw [edgeCapacityExt_of_mem G x he, edgeCapacityExt_of_mem G y he]
  by_cases hje : (⟨e, he⟩ : G.edgeFinset) = j
  · subst hje; exact hle
  · exact (heq ⟨e, he⟩ hje).le

/-- `-weightedAlgebraicConnectivity` is coordinatewise decreasing on `PiLp p` edge capacities. -/
theorem hasCoordMonotonicityPiLp_neg_weightedAlgebraicConnectivity (p : ℝ≥0∞)
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Set (PiLp p (fun _ : G.edgeFinset ↦ ℝ)))
    (hcard : 2 ≤ Fintype.card V) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .decreasing) S
      (fun x : PiLp p (fun _ : G.edgeFinset ↦ ℝ) ↦
        -weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) :=
  hasCoordMonotonicityPiLp_neg_of_increasing
    (hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity p G S hcard)

/-- Maximization-competitiveness for `weightedAlgebraicConnectivity` on `PiLp 1`. -/
theorem weightedAlgebraicConnectivity_competitiveness_L1 (G : SimpleGraph V)
    [Fintype G.edgeSet] (hcard : 2 ≤ Fintype.card V)
    {b_ref b : PiLp 1 (fun _ : G.edgeFinset ↦ ℝ)} {M γ v : ℝ} (hM : 2 ≤ M)
    (hv : v = weightedAlgebraicConnectivity G (edgeCapacityExt G b_ref) hcard)
    (hclip : ‖WithLp.toLp 1 (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * v) / M) :
    (1 - γ) * v ≤ weightedAlgebraicConnectivity G (edgeCapacityExt G b) hcard := by
  have hlip : LipschitzOnWith (Real.toNNReal M)
      (fun x : PiLp 1 (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) Set.univ := by
    refine (lipschitzOnWith_weightedAlgebraicConnectivity_L1 G hcard Set.univ).weaken ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_ofNat, Real.coe_toNNReal _ (by linarith)]
    exact hM
  exact le_of_norm_clipLiteral_decreasing_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
    (hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity 1 G Set.univ hcard)
    (by linarith) hlip hv hclip

/-- Maximization-competitiveness for `weightedAlgebraicConnectivity` on `EuclideanSpace ℝ`. -/
theorem weightedAlgebraicConnectivity_competitiveness_L2 (G : SimpleGraph V)
    [Fintype G.edgeSet] (hcard : 2 ≤ Fintype.card V)
    {b_ref b : EuclideanSpace ℝ G.edgeFinset} {M γ v : ℝ} (hM : 0 < M)
    (hM_bound : 2 * Real.sqrt G.edgeFinset.card ≤ M)
    (hv : v = weightedAlgebraicConnectivity G (edgeCapacityExt G b_ref) hcard)
    (hclip : ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * v) / M) :
    (1 - γ) * v ≤ weightedAlgebraicConnectivity G (edgeCapacityExt G b) hcard := by
  have hlip : LipschitzOnWith (Real.toNNReal M)
      (fun x : EuclideanSpace ℝ G.edgeFinset ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) Set.univ := by
    refine (lipschitzOnWith_weightedAlgebraicConnectivity_L2 G hcard Set.univ).weaken ?_
    exact NNReal.coe_le_coe.mp (by
      change 2 * Real.sqrt G.edgeFinset.card ≤ (Real.toNNReal M : ℝ)
      rw [Real.coe_toNNReal _ hM.le]
      exact hM_bound)
  exact le_of_norm_clipLiteral_decreasing_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
    (hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity 2 G Set.univ hcard)
    hM hlip hv hclip

/-- Maximization-competitiveness for `weightedAlgebraicConnectivity` on `PiLp ⊤`. -/
theorem weightedAlgebraicConnectivity_competitiveness_Linf (G : SimpleGraph V)
    [Fintype G.edgeSet] (hcard : 2 ≤ Fintype.card V)
    {b_ref b : PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ)} {M γ v : ℝ} (hM : 0 < M)
    (hM_bound : 2 * (G.edgeFinset.card : ℝ) ≤ M)
    (hv : v = weightedAlgebraicConnectivity G (edgeCapacityExt G b_ref) hcard)
    (hclip : ‖WithLp.toLp ⊤ (clipLiteral (fun _ ↦ .decreasing) b.ofLp b_ref.ofLp)‖ ≤
      (γ * v) / M) :
    (1 - γ) * v ≤ weightedAlgebraicConnectivity G (edgeCapacityExt G b) hcard := by
  have hlip : LipschitzOnWith (Real.toNNReal M)
      (fun x : PiLp ⊤ (fun _ : G.edgeFinset ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (edgeCapacityExt G x) hcard) Set.univ := by
    refine (lipschitzOnWith_weightedAlgebraicConnectivity_Linf G hcard Set.univ).weaken ?_
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hM.le] using hM_bound)
  exact le_of_norm_clipLiteral_decreasing_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
    (hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity ⊤ G Set.univ hcard)
    hM hlip hv hclip

/-- Total undirected bandwidth on `e : Sym2 V` obtained by summing directed arc capacities over
all arcs in `Q` with endpoints `e`. -/
def undirWeight (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (x : (Σ u v, Q u v) → ℝ) (e : Sym2 V) : ℝ :=
  ∑ a : Σ u v, Q u v, if s(a.1, a.2.1) = e then x a else 0

/-- Definitional equality for `undirWeight`. -/
theorem undirWeight_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (x : (Σ u v, Q u v) → ℝ) :
    undirWeight Q x = fun e ↦ ∑ a : Σ u v, Q u v, if s(a.1, a.2.1) = e then x a else 0 :=
  (rfl)

/-- Evaluation rule for `undirWeight`. -/
@[simp, grind =]
theorem undirWeight_apply (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (x : (Σ u v, Q u v) → ℝ) (e : Sym2 V) :
    undirWeight Q x e = ∑ a : Σ u v, Q u v, if s(a.1, a.2.1) = e then x a else 0 :=
  (rfl)

/-- Monotonicity of `undirWeight` in the directed arc capacities. -/
theorem undirWeight_mono (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    {x y : (Σ u v, Q u v) → ℝ} (hxy : ∀ a, x a ≤ y a) (e : Sym2 V) :
    undirWeight Q x e ≤ undirWeight Q y e := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs
  · exact hxy a
  · exact le_rfl

/-- `weightedAlgebraicConnectivity` composed with `undirWeight` is coordinatewise increasing in
directed arc capacities on `PiLp p`. -/
theorem hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity_undirWeight (p : ℝ≥0∞)
    (G : SimpleGraph V) (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (S : Set (PiLp p (fun _ : Σ u v, Q u v ↦ ℝ))) (hcard : 2 ≤ Fintype.card V) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .increasing) S
      (fun x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [hasCoordMonotonicityPiLp_iff]
  intro j x _ y _ heq hle
  refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
  refine weightedAlgebraicConnectivity_mono G (fun e _ ↦ undirWeight_mono Q (fun a ↦ ?_) e) hcard
  by_cases hja : a = j
  · subst hja; exact hle
  · exact (heq a hja).le

private lemma sum_edgeFinset_abs_undirWeight_sub_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (x y : (Σ u v, Q u v) → ℝ) :
    ∑ e ∈ G.edgeFinset, |undirWeight Q x e - undirWeight Q y e| ≤
      ∑ a : Σ u v, Q u v, |x a - y a| := by
  calc
    ∑ e ∈ G.edgeFinset, |undirWeight Q x e - undirWeight Q y e|
      = ∑ e ∈ G.edgeFinset,
          |∑ a : Σ u v, Q u v, if s(a.1, a.2.1) = e then x a - y a else 0| := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [undirWeight_apply, undirWeight_apply, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> ring
    _ ≤ ∑ e ∈ G.edgeFinset,
          ∑ a : Σ u v, Q u v, |if s(a.1, a.2.1) = e then x a - y a else 0| :=
          Finset.sum_le_sum fun e _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Σ u v, Q u v, ∑ e ∈ G.edgeFinset,
          if s(a.1, a.2.1) = e then |x a - y a| else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
    _ ≤ ∑ a : Σ u v, Q u v, |x a - y a| := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases ha : s(a.1, a.2.1) ∈ G.edgeFinset
          · rw [Finset.sum_eq_single_of_mem s(a.1, a.2.1) ha]
            · simp
            · intro e _ hne
              exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
          · have hzero :
                (∑ e ∈ G.edgeFinset, if s(a.1, a.2.1) = e then |x a - y a| else 0) = 0 :=
              Finset.sum_eq_zero fun e he ↦
                ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ he) ha
            rw [hzero]
            exact abs_nonneg _

/-- Global `2`-Lipschitz continuity of `λ₂(G, undirWeight Q x)` on `PiLp 1`. -/
theorem lipschitzWith_weightedAlgebraicConnectivity_undirWeight_L1 (G : SimpleGraph V)
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (hcard : 2 ≤ Fintype.card V) :
    LipschitzWith 2
      (fun x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat, PiLp.dist_eq_of_L1]
  calc
    |weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard -
        weightedAlgebraicConnectivity G (undirWeight Q y.ofLp) hcard|
      ≤ 2 * ∑ e ∈ G.edgeFinset, |undirWeight Q x.ofLp e - undirWeight Q y.ofLp e| :=
        abs_weightedAlgebraicConnectivity_sub_le G _ _ hcard
    _ ≤ 2 * ∑ a : Σ u v, Q u v, |x.ofLp a - y.ofLp a| := by
        gcongr
        exact sum_edgeFinset_abs_undirWeight_sub_le G Q x.ofLp y.ofLp
    _ = 2 * ∑ a : Σ u v, Q u v, dist (x a) (y a) := by
        simp [Real.dist_eq]

/-- Global `(2 * √|A|)`-Lipschitz continuity of `λ₂(G, undirWeight Q x)` on `EuclideanSpace`. -/
theorem lipschitzWith_weightedAlgebraicConnectivity_undirWeight_L2 (G : SimpleGraph V)
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (hcard : 2 ≤ Fintype.card V) :
    LipschitzWith (⟨2 * Real.sqrt (Fintype.card (Σ u v, Q u v)), by positivity⟩ : NNReal)
      (fun x : EuclideanSpace ℝ (Σ u v, Q u v) ↦
        weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, PiLp.dist_eq_of_L2]
  change |weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard -
      weightedAlgebraicConnectivity G (undirWeight Q y.ofLp) hcard| ≤
    (2 * Real.sqrt (Fintype.card (Σ u v, Q u v))) *
      Real.sqrt (∑ a : Σ u v, Q u v, dist (x a) (y a) ^ 2)
  have hcs : (∑ a : Σ u v, Q u v, |x.ofLp a - y.ofLp a|) ^ 2 ≤
      (Fintype.card (Σ u v, Q u v) : ℝ) * ∑ a : Σ u v, Q u v, dist (x a) (y a) ^ 2 := by
    simpa [Real.dist_eq, Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Σ u v, Q u v)))
        (f := fun a ↦ |x.ofLp a - y.ofLp a|))
  have hsum_le : ∑ a : Σ u v, Q u v, |x.ofLp a - y.ofLp a| ≤
      Real.sqrt (Fintype.card (Σ u v, Q u v)) *
        Real.sqrt (∑ a : Σ u v, Q u v, dist (x a) (y a) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  calc
    |weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard -
        weightedAlgebraicConnectivity G (undirWeight Q y.ofLp) hcard|
      ≤ 2 * ∑ e ∈ G.edgeFinset, |undirWeight Q x.ofLp e - undirWeight Q y.ofLp e| :=
        abs_weightedAlgebraicConnectivity_sub_le G _ _ hcard
    _ ≤ 2 * ∑ a : Σ u v, Q u v, |x.ofLp a - y.ofLp a| := by
        gcongr
        exact sum_edgeFinset_abs_undirWeight_sub_le G Q x.ofLp y.ofLp
    _ ≤ 2 * (Real.sqrt (Fintype.card (Σ u v, Q u v)) *
          Real.sqrt (∑ a : Σ u v, Q u v, dist (x a) (y a) ^ 2)) := by
        gcongr
    _ = 2 * Real.sqrt (Fintype.card (Σ u v, Q u v)) *
          Real.sqrt (∑ a : Σ u v, Q u v, dist (x a) (y a) ^ 2) := by ring

end AlgebraicConnectivitySpecialization

/-! ### 4. Combined Multi-Metric `(CAoLF)` over `budgetSet` -/

section MultiMetricCaolf

variable {V : Type*} {Q : V → V → Type*} {κ ιMccf ιFlow ιLam : Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)] [Fintype κ]

/-- Multi-metric `(CAoLF)` feasibility over `budgetSet 1 c_b B` simultaneously implies `(SWCM)`
competitiveness for `MCCF` and `(1 - γ)` maximization-competitiveness for `MaxFlow` and
`λ₂` on `PiLp 1`. -/
theorem multiMetricCaolf_competitiveness_piLp1 (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (c_b : (Σ u v, Q u v) → ℝ) (B : ℝ)
    (d : ιMccf → κ → V → ℝ) (st : ιFlow → V × V)
    (b_ref : (ιMccf ⊕ ιFlow ⊕ ιLam) → PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ))
    (href_nn : ∀ j a, 0 ≤ (b_ref (.inr (.inl j))).ofLp a)
    {v M : (ιMccf ⊕ ιFlow ⊕ ιLam) → ℝ}
    (hv_mccf : ∀ i, v (.inl i) =
      mccfOptCost Q c cₐ (d i) (lpToAssignment (b_ref (.inl i))))
    (hv_flow : ∀ j, v (.inr (.inl j)) =
      maxFlowValue Q (lpToAssignment (b_ref (.inr (.inl j)))) (st j).1 (st j).2)
    (hv_lam : ∀ k, v (.inr (.inr k)) =
      weightedAlgebraicConnectivity G (undirWeight Q (b_ref (.inr (.inr k))).ofLp) hcard)
    (hM_mccf : ∀ i, 0 < M (.inl i))
    (hM_mccf_bound : ∀ i u v (e : Q u v), cₐ e ≤ M (.inl i))
    (hM_flow : ∀ j, 1 ≤ M (.inr (.inl j)))
    (hM_lam : ∀ k, 2 ≤ M (.inr (.inr k)))
    {γ : ℝ} {b : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ)}
    (hfeas : CaolfFeasible 1 (budgetSet 1 c_b B) (fun _ _ ↦ .decreasing) b_ref v M γ b) :
    b ∈ budgetSet 1 c_b B ∧ 0 ≤ γ ∧
      (∀ i, mccfOptCost Q c cₐ (d i) (lpToAssignment b) ≤ (1 + γ) * v (.inl i)) ∧
      (∀ j, (1 - γ) * v (.inr (.inl j)) ≤ maxFlowValue Q (lpToAssignment b) (st j).1 (st j).2) ∧
      (∀ k, (1 - γ) * v (.inr (.inr k)) ≤
        weightedAlgebraicConnectivity G (undirWeight Q b.ofLp) hcard) := by
  refine ⟨hfeas.mem, hfeas.nonneg, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · exact le_one_add_mul_of_norm_clipLiteral_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
      (hasCoordMonotonicityPiLp_mccfOptCost 1 hc hcₐ (d i)) (hM_mccf i)
      (lipschitzOnWith_mccfOptCost_piLp1_of_le hc hcₐ (d i) (hM_mccf i) (hM_mccf_bound i))
      (hv_mccf i) (hfeas.norm_clipLiteral_le (.inl i))
  · exact maxFlowValue_competitiveness_piLp1 (budgetSet_subset_nonneg 1 c_b B hfeas.mem)
      (href_nn j) (hM_flow j) (hv_flow j) (hfeas.norm_clipLiteral_le (.inr (.inl j)))
  · have hlip : LipschitzOnWith (Real.toNNReal (M (.inr (.inr k))))
        (fun x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) ↦
          weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard) Set.univ := by
      refine (lipschitzWith_weightedAlgebraicConnectivity_undirWeight_L1 G Q
        hcard).lipschitzOnWith.weaken ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_ofNat, Real.coe_toNNReal _ (by linarith [hM_lam k])]
      exact hM_lam k
    exact le_of_norm_clipLiteral_decreasing_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
      (hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity_undirWeight 1 G Q Set.univ hcard)
      (by linarith [hM_lam k]) hlip (hv_lam k) (hfeas.norm_clipLiteral_le (.inr (.inr k)))

/-- Multi-metric `(CAoLF)` feasibility over `budgetSet 2 c_b B` in `EuclideanSpace ℝ`
simultaneously implies `(SWCM)` competitiveness for `MCCF` and `(1 - γ)`
maximization-competitiveness for `MaxFlow` and `λ₂`. -/
theorem multiMetricCaolf_competitiveness_euclidean (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (c_b : (Σ u v, Q u v) → ℝ) (B : ℝ)
    (d : ιMccf → κ → V → ℝ) (st : ιFlow → V × V)
    (b_ref : (ιMccf ⊕ ιFlow ⊕ ιLam) → EuclideanSpace ℝ (Σ u v, Q u v))
    (href_nn : ∀ j a, 0 ≤ (b_ref (.inr (.inl j))).ofLp a)
    {v M : (ιMccf ⊕ ιFlow ⊕ ιLam) → ℝ}
    (hv_mccf : ∀ i, v (.inl i) =
      mccfOptCost Q c cₐ (d i) (lpToAssignment (b_ref (.inl i))))
    (hv_flow : ∀ j, v (.inr (.inl j)) =
      maxFlowValue Q (lpToAssignment (b_ref (.inr (.inl j)))) (st j).1 (st j).2)
    (hv_lam : ∀ k, v (.inr (.inr k)) =
      weightedAlgebraicConnectivity G (undirWeight Q (b_ref (.inr (.inr k))).ofLp) hcard)
    (hM_mccf : ∀ i, 0 < M (.inl i))
    (hM_mccf_bound : ∀ i, ‖assignmentToLp 2 cₐ‖ ≤ M (.inl i))
    (hM_flow : ∀ j, 0 < M (.inr (.inl j)))
    (hM_flow_bound : ∀ j, Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M (.inr (.inl j)))
    (hM_lam : ∀ k, 0 < M (.inr (.inr k)))
    (hM_lam_bound : ∀ k, 2 * Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M (.inr (.inr k)))
    {γ : ℝ} {b : EuclideanSpace ℝ (Σ u v, Q u v)}
    (hfeas : CaolfFeasible 2 (budgetSet 2 c_b B) (fun _ _ ↦ .decreasing) b_ref v M γ b) :
    b ∈ budgetSet 2 c_b B ∧ 0 ≤ γ ∧
      (∀ i, mccfOptCost Q c cₐ (d i) (lpToAssignment b) ≤ (1 + γ) * v (.inl i)) ∧
      (∀ j, (1 - γ) * v (.inr (.inl j)) ≤ maxFlowValue Q (lpToAssignment b) (st j).1 (st j).2) ∧
      (∀ k, (1 - γ) * v (.inr (.inr k)) ≤
        weightedAlgebraicConnectivity G (undirWeight Q b.ofLp) hcard) := by
  refine ⟨hfeas.mem, hfeas.nonneg, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · exact le_one_add_mul_of_norm_clipLiteral_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
      (hasCoordMonotonicityPiLp_mccfOptCost 2 hc hcₐ (d i)) (hM_mccf i)
      (lipschitzOnWith_mccfOptCost_euclidean_of_le hc hcₐ (d i) (hM_mccf i) (hM_mccf_bound i))
      (hv_mccf i) (hfeas.norm_clipLiteral_le (.inl i))
  · exact maxFlowValue_competitiveness_euclidean (budgetSet_subset_nonneg 2 c_b B hfeas.mem)
      (href_nn j) (hM_flow j) (hM_flow_bound j) (hv_flow j)
      (hfeas.norm_clipLiteral_le (.inr (.inl j)))
  · have hlip : LipschitzOnWith (Real.toNNReal (M (.inr (.inr k))))
        (fun x : EuclideanSpace ℝ (Σ u v, Q u v) ↦
          weightedAlgebraicConnectivity G (undirWeight Q x.ofLp) hcard) Set.univ := by
      refine (lipschitzWith_weightedAlgebraicConnectivity_undirWeight_L2 G Q
        hcard).lipschitzOnWith.weaken ?_
      exact NNReal.coe_le_coe.mp (by
        change 2 * Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤
          (Real.toNNReal (M (.inr (.inr k))) : ℝ)
        rw [Real.coe_toNNReal _ (hM_lam k).le]
        exact hM_lam_bound k)
    exact le_of_norm_clipLiteral_decreasing_le (Set.mem_univ b) (fun _ _ ↦ Set.mem_univ _)
      (hasCoordMonotonicityPiLp_weightedAlgebraicConnectivity_undirWeight 2 G Q Set.univ hcard)
      (hM_lam k) hlip (hv_lam k) (hfeas.norm_clipLiteral_le (.inr (.inr k)))

/-- Existence of a combined multi-metric `(CAoLF)` optimum over `budgetSet 2 c_b B` in
`EuclideanSpace ℝ` satisfying simultaneous `(SWCM)` and `(1 - γStar)` competitiveness bounds for
`MCCF`, `MaxFlow`, and `λ₂`. -/
theorem exists_isCaolfOptimal_multiMetric_euclidean [Finite ιMccf] [Finite ιFlow] [Finite ιLam]
    [Nonempty (ιMccf ⊕ ιFlow ⊕ ιLam)] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    {c_b : (Σ u v, Q u v) → ℝ} (hc_b : ∀ a, 0 < c_b a) {B : ℝ} (hB : 0 ≤ B)
    (d : ιMccf → κ → V → ℝ) (st : ιFlow → V × V)
    (b_ref : (ιMccf ⊕ ιFlow ⊕ ιLam) → EuclideanSpace ℝ (Σ u v, Q u v))
    (href_nn : ∀ j a, 0 ≤ (b_ref (.inr (.inl j))).ofLp a)
    {v M : (ιMccf ⊕ ιFlow ⊕ ιLam) → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_mccf : ∀ i, v (.inl i) =
      mccfOptCost Q c cₐ (d i) (lpToAssignment (b_ref (.inl i))))
    (hv_flow : ∀ j, v (.inr (.inl j)) =
      maxFlowValue Q (lpToAssignment (b_ref (.inr (.inl j)))) (st j).1 (st j).2)
    (hv_lam : ∀ k, v (.inr (.inr k)) =
      weightedAlgebraicConnectivity G (undirWeight Q (b_ref (.inr (.inr k))).ofLp) hcard)
    (hM_mccf : ∀ i, 0 < M (.inl i))
    (hM_mccf_bound : ∀ i, ‖assignmentToLp 2 cₐ‖ ≤ M (.inl i))
    (hM_flow : ∀ j, 0 < M (.inr (.inl j)))
    (hM_flow_bound : ∀ j, Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M (.inr (.inl j)))
    (hM_lam : ∀ k, 0 < M (.inr (.inr k)))
    (hM_lam_bound : ∀ k, 2 * Real.sqrt (Fintype.card (Σ u v, Q u v)) ≤ M (.inr (.inr k))) :
    ∃ γStar bStar,
      IsCaolfOptimal 2 (budgetSet 2 c_b B) (fun _ _ ↦ .decreasing) b_ref v M γStar bStar ∧
        bStar ∈ budgetSet 2 c_b B ∧ 0 ≤ γStar ∧
        (∀ i, mccfOptCost Q c cₐ (d i) (lpToAssignment bStar) ≤ (1 + γStar) * v (.inl i)) ∧
        (∀ j, (1 - γStar) * v (.inr (.inl j)) ≤
          maxFlowValue Q (lpToAssignment bStar) (st j).1 (st j).2) ∧
        (∀ k, (1 - γStar) * v (.inr (.inr k)) ≤
          weightedAlgebraicConnectivity G (undirWeight Q bStar.ofLp) hcard) := by
  have hM_pos : ∀ i : ιMccf ⊕ ιFlow ⊕ ιLam, 0 < M i := by
    rintro (i | j | k)
    · exact hM_mccf i
    · exact hM_flow j
    · exact hM_lam k
  obtain ⟨γStar, bStar, hopt⟩ :=
    exists_isCaolfOptimal (budgetSet_nonempty (p := 2) hB) (budgetSet_compact hc_b B)
      (fun _ _ ↦ .decreasing) b_ref hM_pos hv_pos
  refine ⟨γStar, bStar, hopt, multiMetricCaolf_competitiveness_euclidean G hcard hc hcₐ c_b B d st
    b_ref href_nn hv_mccf hv_flow hv_lam hM_mccf hM_mccf_bound hM_flow hM_flow_bound hM_lam
    hM_lam_bound hopt.feasible⟩

end MultiMetricCaolf

/-! ### 5. Concrete Non-Degenerate `Fin 3` Triangle Network and Graph Instantiation -/

section TriangleInstantiation

/-- Concrete connected undirected triangle graph `K₃` on `Fin 3`. -/
def triangleGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.completeGraph (Fin 3)

/-- Definitional equality for `triangleGraph`. -/
theorem triangleGraph_def : triangleGraph = SimpleGraph.completeGraph (Fin 3) :=
  (rfl)

/-- `triangleGraph` (`K₃`) is connected. -/
theorem triangleGraph_connected : triangleGraph.Connected :=
  SimpleGraph.connected_top

/-- `Fin 3` satisfies the minimum-vertex requirement `2 ≤ Fintype.card (Fin 3)` for `λ₂`. -/
theorem triangleGraph_card : 2 ≤ Fintype.card (Fin 3) := by
  decide

/-- Bidirectional directed quiver over `Fin 3` with one directed arc for each ordered pair of
distinct vertices `u ≠ v`. -/
abbrev triangleQuiver (u v : Fin 3) : Type :=
  PLift (u ≠ v)

private lemma card_triangleQuiver_sigma :
    Fintype.card (Σ u v, triangleQuiver u v) = 6 := by
  rw [Fintype.card_sigma]
  decide

private lemma sum_triangleQuiver_const (g : Fin 3 → Fin 3 → ℝ) :
    (∑ u : Fin 3, ∑ v : Fin 3, ∑ _e : triangleQuiver u v, g u v) =
      g 0 1 + g 0 2 + g 1 0 + g 1 2 + g 2 0 + g 2 1 := by
  have hterm : ∀ u v : Fin 3,
      (∑ _e : triangleQuiver u v, g u v) = if u ≠ v then g u v else 0 := fun u v ↦ by
    by_cases huv : u ≠ v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
      have : Unique (triangleQuiver u v) := ⟨⟨PLift.up huv⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
      have : IsEmpty (triangleQuiver u v) := ⟨fun e ↦ huv e.down⟩
      exact Fintype.sum_empty _
  simp only [hterm, Fin.sum_univ_three, ne_eq, Fin.isValue]
  norm_num
  ring

/-- Strictly positive routing cost assignment `c = 1` on `triangleQuiver`. -/
def triangleRoutingCost : Assignment triangleQuiver ℝ :=
  fun _ _ _ ↦ 1

/-- Evaluation rule for `triangleRoutingCost`. -/
@[simp, grind =]
theorem triangleRoutingCost_apply {u v : Fin 3} (e : triangleQuiver u v) :
    triangleRoutingCost e = 1 :=
  (rfl)

/-- Nonnegativity of `triangleRoutingCost`. -/
theorem triangleRoutingCost_nonneg : 0 ≤ triangleRoutingCost :=
  fun _ _ _ ↦ zero_le_one

/-- Strictly positive in-period capacity rental penalty `cₐ = 2` on `triangleQuiver` (more
expensive than initial reservation `c_b = 1`). -/
def triangleRentalCost : Assignment triangleQuiver ℝ :=
  fun _ _ _ ↦ 2

/-- Evaluation rule for `triangleRentalCost`. -/
@[simp, grind =]
theorem triangleRentalCost_apply {u v : Fin 3} (e : triangleQuiver u v) :
    triangleRentalCost e = 2 :=
  (rfl)

/-- Nonnegativity of `triangleRentalCost`. -/
theorem triangleRentalCost_nonneg : 0 ≤ triangleRentalCost :=
  fun _ _ _ ↦ by norm_num

/-- Strictly positive pre-period capacity price `c_b = 1` on `triangleQuiver`. -/
def triangleBudgetPrice : (Σ u v, triangleQuiver u v) → ℝ :=
  fun _ ↦ 1

/-- Evaluation rule for `triangleBudgetPrice`. -/
@[simp, grind =]
theorem triangleBudgetPrice_apply (a : Σ u v, triangleQuiver u v) :
    triangleBudgetPrice a = 1 :=
  (rfl)

/-- Strict positivity of `triangleBudgetPrice`. -/
theorem triangleBudgetPrice_pos (a : Σ u v, triangleQuiver u v) :
    0 < triangleBudgetPrice a := by
  rw [triangleBudgetPrice_apply]
  exact zero_lt_one

/-- Unit pairwise demand matrix `D_{ij} = 1` (`i ≠ j`) on `Fin 3`. -/
def triangleDemand : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ if i ≠ j then 1 else 0

/-- Evaluation rule for `triangleDemand`. -/
@[simp, grind =]
theorem triangleDemand_apply (i j : Fin 3) :
    triangleDemand i j = if i ≠ j then 1 else 0 :=
  (rfl)

/-- Vertex-excess matrix `d_{iv} = -(demandSupply triangleDemand i v)` for `MCCF` on `Fin 3`. -/
def triangleExcess : Fin 3 → Fin 3 → ℝ :=
  fun i v ↦ -demandSupply triangleDemand i v

/-- Evaluation rule for `triangleExcess`. -/
@[simp, grind =]
theorem triangleExcess_apply (i v : Fin 3) :
    triangleExcess i v = -demandSupply triangleDemand i v :=
  (rfl)

private def triangleDirectFlow (i : Fin 3) : Assignment triangleQuiver ℝ :=
  fun u v _ ↦ if u = i ∧ v ≠ i then 1 else 0

private lemma triangleDirectFlow_excessAt (i v : Fin 3) :
    excessAt (triangleDirectFlow i) v = triangleExcess i v := by
  rw [excessAt_def, triangleExcess_apply]
  have hin : ∀ w u : Fin 3,
      (∑ _e : triangleQuiver w u, triangleDirectFlow i _e) =
        if w ≠ u ∧ w = i ∧ u ≠ i then (1 : ℝ) else 0 := fun w u ↦ by
    by_cases hwu : w ≠ u
    · have : Unique (triangleQuiver w u) := ⟨⟨PLift.up hwu⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
      dsimp only [triangleDirectFlow]
      by_cases hwi : w = i ∧ u ≠ i
      · simp [hwi, hwi.2.symm]
      · simp [hwu, hwi]
    · have : IsEmpty (triangleQuiver w u) := ⟨fun e ↦ hwu e.down⟩
      rw [Fintype.sum_empty]
      simp [hwu]
  simp only [hin, Fin.sum_univ_three, demandSupply_def, triangleDemand_apply]
  fin_cases i <;> fin_cases v <;> norm_num [Fin.sum_univ_three]

/-- Uncapacitated feasibility and strict positivity `1 ≤ mccfOptCost` on `triangleQuiver` for
any edge capacity vector `b`. -/
theorem one_le_mccfOptCost_triangle (b : Assignment triangleQuiver ℝ) :
    1 ≤ mccfOptCost triangleQuiver triangleRoutingCost triangleRentalCost triangleExcess b := by
  have hfeas0 : ∃ F : Fin 3 → Assignment triangleQuiver ℝ,
      (∀ k u v (e : triangleQuiver u v), 0 ≤ F k e) ∧
        (∀ k v, excessAt (F k) v = triangleExcess k v) := by
    refine ⟨triangleDirectFlow, fun k u v e ↦ ?_, triangleDirectFlow_excessAt⟩
    dsimp only [triangleDirectFlow]
    split_ifs <;> norm_num
  obtain ⟨F₀, y₀, hF₀⟩ := mccfFeasible_nonempty (Q := triangleQuiver) hfeas0 b
  have hne : ({r : ℝ | ∃ F y, MccfFeasible triangleQuiver triangleExcess b F y ∧
      mccfCost triangleRoutingCost triangleRentalCost F y = r}).Nonempty :=
    ⟨_, F₀, y₀, hF₀, rfl⟩
  rw [mccfOptCost_def]
  refine le_csInf hne ?_
  rintro r ⟨F, y, hfeas, rfl⟩
  obtain ⟨hF, hy, -, hex⟩ := (mccfFeasible_iff triangleQuiver triangleExcess b F y).mp hfeas
  have h2 : excessAt (F 0) 2 = 1 := by
    rw [hex 0 2, triangleExcess_apply,
      demandSupply_of_ne triangleDemand (by decide : (0 : Fin 3) ≠ 2),
      neg_neg, triangleDemand_apply]
    simp
  have hin2 : 1 ≤ inflowAt (F 0) 2 := by
    have hout : 0 ≤ outflowAt (F 0) 2 := by
      rw [outflowAt_eq_sum]
      exact Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun e _ ↦ hF 0 2 w e
    rw [excessAt_eq_inflowAt_sub_outflowAt] at h2
    linarith
  have hcost0 : inflowAt (F 0) 2 ≤ assignmentCost triangleRoutingCost (F 0) := by
    rw [inflowAt_eq_sum, assignmentCost_def]
    calc
      ∑ w : Fin 3, ∑ e : triangleQuiver w 2, F 0 e
        ≤ ∑ w : Fin 3, ∑ v : Fin 3, ∑ e : triangleQuiver w v, F 0 e := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            exact Finset.single_le_sum
              (f := fun v : Fin 3 ↦ ∑ e : triangleQuiver w v, F 0 e)
              (fun v _ ↦ Finset.sum_nonneg fun e _ ↦ hF 0 w v e) (Finset.mem_univ (2 : Fin 3))
      _ = ∑ w : Fin 3, ∑ v : Fin 3, ∑ e : triangleQuiver w v,
            F 0 e • triangleRoutingCost e := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦
              Finset.sum_congr rfl fun e _ ↦ by
                rw [triangleRoutingCost_apply, smul_eq_mul, mul_one]
  have hsumF : assignmentCost triangleRoutingCost (F 0) ≤
      ∑ k : Fin 3, assignmentCost triangleRoutingCost (F k) := by
    refine Finset.single_le_sum
      (f := fun k : Fin 3 ↦ assignmentCost triangleRoutingCost (F k))
      (fun k _ ↦ ?_) (Finset.mem_univ (0 : Fin 3))
    rw [assignmentCost_def]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun e _ ↦ by
        rw [smul_eq_mul, triangleRoutingCost_apply]; linarith [hF k u v e]
  have hycost : 0 ≤ assignmentCost triangleRentalCost y := by
    rw [assignmentCost_def]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      by rw [smul_eq_mul, triangleRentalCost_apply]; linarith [hy u v e]
  rw [mccfCost_def]
  linarith

/-- Uniform positive reference capacity allocation `b₀ = 1` on `triangleQuiver` (`∑ b₀ = 6`). -/
noncomputable def triangleRef0 : EuclideanSpace ℝ (Σ u v, triangleQuiver u v) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Forward-weighted positive reference capacity allocation `b₁` (`3/2` on `u < v`, `1/2` on
`v < u`, `∑ b₁ = 6`) on `triangleQuiver`. -/
noncomputable def triangleRef1 : EuclideanSpace ℝ (Σ u v, triangleQuiver u v) :=
  WithLp.toLp 2 (fun a : Σ u v, triangleQuiver u v ↦ if a.1 < a.2.1 then (3 / 2 : ℝ) else 1 / 2)

/-- Membership of `triangleRef0` in `budgetSet 2 triangleBudgetPrice 6`. -/
theorem triangleRef0_mem_budgetSet :
    triangleRef0 ∈ budgetSet 2 triangleBudgetPrice 6 := by
  rw [mem_budgetSet_iff]
  refine ⟨fun _ ↦ by simp [triangleRef0], ?_⟩
  simp only [triangleBudgetPrice_apply, one_mul, triangleRef0, WithLp.ofLp_toLp,
    Fintype.sum_sigma]
  rw [sum_triangleQuiver_const]
  norm_num

/-- Membership of `triangleRef1` in `budgetSet 2 triangleBudgetPrice 6`. -/
theorem triangleRef1_mem_budgetSet :
    triangleRef1 ∈ budgetSet 2 triangleBudgetPrice 6 := by
  rw [mem_budgetSet_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · dsimp only [triangleRef1]
    split_ifs <;> norm_num
  · simp only [triangleBudgetPrice_apply, one_mul, triangleRef1, WithLp.ofLp_toLp,
      Fintype.sum_sigma]
    rw [sum_triangleQuiver_const (fun u v ↦ if u < v then (3 / 2 : ℝ) else 1 / 2)]
    norm_num

private noncomputable def triangleFlow02Fun : Assignment triangleQuiver ℝ :=
  fun u v _ ↦ if (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then (3 / 2 : ℝ) else 0

private noncomputable def triangleFlow02 : Flow (lpToAssignment triangleRef1) 0 2 where
  toFun := triangleFlow02Fun
  mem_Icc := by
    refine ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩
    · dsimp only [triangleFlow02Fun]
      split_ifs <;> norm_num
    · rw [lpToAssignment_apply]
      dsimp only [triangleFlow02Fun, triangleRef1]
      split_ifs <;> norm_num at *
      omega
  conserve v hv0 hv2 := by
    fin_cases v
    · exact absurd rfl hv0
    · rw [excessAt_def]
      have hin : ∀ w u : Fin 3,
          (∑ _e : triangleQuiver w u, triangleFlow02Fun _e) =
            if w ≠ u ∧ ((w = 0 ∧ u = 2) ∨ (w = 0 ∧ u = 1) ∨ (w = 1 ∧ u = 2)) then
              (3 / 2 : ℝ)
            else 0 := fun w u ↦ by
        by_cases hwu : w ≠ u
        · have : Unique (triangleQuiver w u) := ⟨⟨PLift.up hwu⟩, fun _ ↦ rfl⟩
          rw [Fintype.sum_unique]
          dsimp only [triangleFlow02Fun]
          split_ifs <;> simp_all
        · have : IsEmpty (triangleQuiver w u) := ⟨fun e ↦ hwu e.down⟩
          rw [Fintype.sum_empty]
          simp [hwu]
      simp only [hin, Fin.sum_univ_three, Fin.isValue]
      norm_num
    · exact absurd rfl hv2
  excessAt_sink_nonneg := by
    rw [excessAt_def]
    have hin : ∀ w u : Fin 3,
        (∑ _e : triangleQuiver w u, triangleFlow02Fun _e) =
          if w ≠ u ∧ ((w = 0 ∧ u = 2) ∨ (w = 0 ∧ u = 1) ∨ (w = 1 ∧ u = 2)) then
            (3 / 2 : ℝ)
          else 0 := fun w u ↦ by
      by_cases hwu : w ≠ u
      · have : Unique (triangleQuiver w u) := ⟨⟨PLift.up hwu⟩, fun _ ↦ rfl⟩
        rw [Fintype.sum_unique]
        dsimp only [triangleFlow02Fun]
        split_ifs <;> simp_all
      · have : IsEmpty (triangleQuiver w u) := ⟨fun e ↦ hwu e.down⟩
        rw [Fintype.sum_empty]
        simp [hwu]
    simp only [hin, Fin.sum_univ_three, Fin.isValue]
    norm_num

/-- Lower bound `3 ≤ maxFlowValue` from vertex `0` to vertex `2` at `triangleRef1`. -/
theorem three_le_maxFlowValue_triangleRef1 :
    3 ≤ maxFlowValue triangleQuiver (lpToAssignment triangleRef1) 0 2 := by
  have hval : triangleFlow02.val = 3 := by
    rw [BoundedFlow.val_def, excessAt_def]
    change (∑ w : Fin 3, ∑ _e : triangleQuiver w 2, triangleFlow02Fun _e) -
      ∑ w : Fin 3, ∑ _e : triangleQuiver 2 w, triangleFlow02Fun _e = 3
    have hin : ∀ w u : Fin 3,
        (∑ _e : triangleQuiver w u, triangleFlow02Fun _e) =
          if w ≠ u ∧ ((w = 0 ∧ u = 2) ∨ (w = 0 ∧ u = 1) ∨ (w = 1 ∧ u = 2)) then
            (3 / 2 : ℝ)
          else 0 := fun w u ↦ by
      by_cases hwu : w ≠ u
      · have : Unique (triangleQuiver w u) := ⟨⟨PLift.up hwu⟩, fun _ ↦ rfl⟩
        rw [Fintype.sum_unique]
        dsimp only [triangleFlow02Fun]
        split_ifs <;> simp_all
      · have : IsEmpty (triangleQuiver w u) := ⟨fun e ↦ hwu e.down⟩
        rw [Fintype.sum_empty]
        simp [hwu]
    simp only [hin, Fin.sum_univ_three, Fin.isValue]
    norm_num
  exact hval ▸ flow_val_le_maxFlowValue triangleFlow02

/-- Strict positivity of `λ₂` of `triangleGraph` at `triangleRef0`. -/
theorem triangle_lambda2_pos :
    0 < weightedAlgebraicConnectivity triangleGraph
      (undirWeight triangleQuiver triangleRef0.ofLp) triangleGraph_card := by
  have : Fintype triangleGraph.edgeSet := Fintype.ofFinite triangleGraph.edgeSet
  refine weightedAlgebraicConnectivity_pos_of_connected triangleGraph triangleGraph_connected _
    (fun e he ↦ ?_) triangleGraph_card
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij : i ≠ j := by
      have hadj : triangleGraph.Adj i j := triangleGraph.mem_edgeFinset.mp he
      exact hadj.ne
    rw [undirWeight_apply]
    let arc : Σ u v, triangleQuiver u v := ⟨i, j, PLift.up hij⟩
    have hpos_term :
        (0 : ℝ) < if s(arc.1, arc.2.1) = s(i, j) then triangleRef0.ofLp arc else 0 := by
      simp [arc, triangleRef0]
    refine hpos_term.trans_le (Finset.single_le_sum (f := fun a : Σ u v, triangleQuiver u v ↦
      if s(a.1, a.2.1) = s(i, j) then triangleRef0.ofLp a else 0)
      (fun a _ ↦ ?_) (Finset.mem_univ arc))
    split_ifs <;> simp [triangleRef0]

/-- Concrete multi-metric `(CAoLF)` instantiation on the `Fin 3` triangle network and graph `K₃`
over `budgetSet 2 triangleBudgetPrice 6`: attains an optimal `(γStar, bStar)` with
`0 ≤ γStar < 1`, non-zero benchmarks for `MCCF`, `MaxFlow`, and `λ₂`, and simultaneous
competitiveness guarantees for all three objectives. -/
theorem triangle_multiMetric_caolf_optimal :
    let b_ref : (Unit ⊕ Unit ⊕ Unit) → EuclideanSpace ℝ (Σ u v, triangleQuiver u v) :=
      Sum.elim (fun _ ↦ triangleRef0)
        (Sum.elim (fun _ ↦ triangleRef1) (fun _ ↦ triangleRef0))
    let v : (Unit ⊕ Unit ⊕ Unit) → ℝ :=
      Sum.elim
        (fun _ ↦ mccfOptCost triangleQuiver triangleRoutingCost triangleRentalCost
          triangleExcess (lpToAssignment triangleRef0))
        (Sum.elim
          (fun _ ↦ maxFlowValue triangleQuiver (lpToAssignment triangleRef1) 0 2)
          (fun _ ↦ weightedAlgebraicConnectivity triangleGraph
            (undirWeight triangleQuiver triangleRef0.ofLp) triangleGraph_card))
    let M : (Unit ⊕ Unit ⊕ Unit) → ℝ :=
      Sum.elim (fun _ ↦ ‖assignmentToLp 2 triangleRentalCost‖)
        (Sum.elim
          (fun _ ↦ Real.sqrt (Fintype.card (Σ u v, triangleQuiver u v)))
          (fun _ ↦ 2 * Real.sqrt (Fintype.card (Σ u v, triangleQuiver u v))))
    ∃ γStar bStar,
      IsCaolfOptimal 2 (budgetSet 2 triangleBudgetPrice 6) (fun _ _ ↦ .decreasing)
        b_ref v M γStar bStar ∧
        bStar ∈ budgetSet 2 triangleBudgetPrice 6 ∧ 0 ≤ γStar ∧ γStar < 1 ∧
        0 < v (.inl ()) ∧ 0 < v (.inr (.inl ())) ∧ 0 < v (.inr (.inr ())) ∧
        mccfOptCost triangleQuiver triangleRoutingCost triangleRentalCost triangleExcess
          (lpToAssignment bStar) ≤ (1 + γStar) * v (.inl ()) ∧
        (1 - γStar) * v (.inr (.inl ())) ≤
          maxFlowValue triangleQuiver (lpToAssignment bStar) 0 2 ∧
        (1 - γStar) * v (.inr (.inr ())) ≤
          weightedAlgebraicConnectivity triangleGraph
            (undirWeight triangleQuiver bStar.ofLp) triangleGraph_card := by
  intro b_ref v M
  let d : Unit → Fin 3 → Fin 3 → ℝ := fun _ ↦ triangleExcess
  let st : Unit → Fin 3 × Fin 3 := fun _ ↦ (0, 2)
  have hv_pos : ∀ i : Unit ⊕ Unit ⊕ Unit, 0 < v i := by
    rintro (⟨⟩ | ⟨⟩ | ⟨⟩)
    · exact zero_lt_one.trans_le (one_le_mccfOptCost_triangle _)
    · exact (by norm_num : (0 : ℝ) < 3).trans_le three_le_maxFlowValue_triangleRef1
    · exact triangle_lambda2_pos
  have hM_norm_ca : ‖assignmentToLp 2 triangleRentalCost‖ = 2 * Real.sqrt 6 := by
    rw [norm_assignmentToLp_two]
    have hsum : (∑ u : Fin 3, ∑ v : Fin 3, ∑ e : triangleQuiver u v,
        (triangleRentalCost e) ^ 2) = 24 := by
      simp only [triangleRentalCost_apply]
      rw [sum_triangleQuiver_const (fun _ _ ↦ (2 : ℝ) ^ 2)]
      norm_num
    rw [hsum]
    have h24 : (24 : ℝ) = 2 ^ 2 * 6 := by norm_num
    rw [h24, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hM_mccf : ∀ i : Unit, 0 < M (.inl i) := fun _ ↦ by
    change 0 < ‖assignmentToLp 2 triangleRentalCost‖
    rw [hM_norm_ca]
    positivity
  have hM_flow : ∀ j : Unit, 0 < M (.inr (.inl j)) := fun _ ↦ by
    change 0 < Real.sqrt (Fintype.card (Σ u v, triangleQuiver u v))
    rw [card_triangleQuiver_sigma]
    positivity
  have hM_lam : ∀ k : Unit, 0 < M (.inr (.inr k)) := fun _ ↦ by
    change 0 < 2 * Real.sqrt (Fintype.card (Σ u v, triangleQuiver u v))
    rw [card_triangleQuiver_sigma]
    positivity
  have href_nn : ∀ j a, 0 ≤ (b_ref (.inr (.inl j))).ofLp a := fun _ a ↦ by
    dsimp only [b_ref, Sum.elim, triangleRef1]
    split_ifs <;> norm_num
  obtain ⟨γStar, bStar, hopt, hbMem, hγnn, hmccf, hflow, hlam⟩ :=
    exists_isCaolfOptimal_multiMetric_euclidean triangleGraph triangleGraph_card
      triangleRoutingCost_nonneg triangleRentalCost_nonneg triangleBudgetPrice_pos
      (by norm_num : (0 : ℝ) ≤ 6) d st b_ref href_nn hv_pos (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hM_mccf (fun _ ↦ le_rfl) hM_flow (fun _ ↦ le_rfl) hM_lam (fun _ ↦ le_rfl)
  have hfeas0 : CaolfFeasible 2 (budgetSet 2 triangleBudgetPrice 6) (fun _ _ ↦ .decreasing)
      b_ref v M (Real.sqrt 2 / 2) triangleRef0 := by
    refine caolfFeasible_iff.mpr ⟨triangleRef0_mem_budgetSet, by positivity, ?_⟩
    rintro (⟨⟩ | ⟨⟩ | ⟨⟩)
    · have h0 : clipLiteral (fun _ ↦ .decreasing) triangleRef0.ofLp triangleRef0.ofLp = 0 :=
        clipLiteral_self _ _
      change ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing)
        triangleRef0.ofLp triangleRef0.ofLp)‖ ≤ _
      rw [h0]
      simp only [WithLp.toLp_zero, norm_zero]
      exact div_nonneg (mul_nonneg (by positivity) (hv_pos (.inl ())).le) (hM_mccf ()).le
    · change ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing)
          triangleRef0.ofLp triangleRef1.ofLp)‖ ≤
        ((Real.sqrt 2 / 2) * v (.inr (.inl ()))) /
          Real.sqrt (Fintype.card (Σ u v, triangleQuiver u v))
      have hnorm : ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing)
          triangleRef0.ofLp triangleRef1.ofLp)‖ = Real.sqrt 3 / 2 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : (∑ a : Σ u v, triangleQuiver u v,
            ‖(WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing)
              triangleRef0.ofLp triangleRef1.ofLp)) a‖ ^ 2) = 3 / 4 := by
          have hitem : ∀ a : Σ u v, triangleQuiver u v,
              ‖(WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing)
                triangleRef0.ofLp triangleRef1.ofLp)) a‖ ^ 2 =
                if a.1 < a.2.1 then (1 / 4 : ℝ) else 0 := fun a ↦ by
            simp only [Real.norm_eq_abs, sq_abs, clipLiteral_apply,
              triangleRef0, triangleRef1, WithLp.ofLp_toLp]
            split_ifs <;> norm_num
          simp_rw [hitem]
          simp only [Fintype.sum_sigma]
          rw [sum_triangleQuiver_const (fun u v ↦ if u < v then (1 / 4 : ℝ) else 0)]
          norm_num
        rw [hsum, Real.sqrt_div (by norm_num), (by norm_num : (4 : ℝ) = 2 ^ 2),
          Real.sqrt_sq (by norm_num)]
      rw [hnorm, card_triangleQuiver_sigma, Nat.cast_ofNat]
      have hv3 : (3 : ℝ) ≤ v (.inr (.inl ())) := three_le_maxFlowValue_triangleRef1
      have hsq : Real.sqrt 3 / 2 ≤ ((Real.sqrt 2 / 2) * 3) / Real.sqrt 6 := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
          rw [← Real.sqrt_mul (by norm_num), (by norm_num : (3 : ℝ) * 6 = 3 ^ 2 * 2),
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith
      refine hsq.trans ?_
      gcongr
    · have h0 : clipLiteral (fun _ ↦ .decreasing) triangleRef0.ofLp triangleRef0.ofLp = 0 :=
        clipLiteral_self _ _
      change ‖WithLp.toLp 2 (clipLiteral (fun _ ↦ .decreasing)
        triangleRef0.ofLp triangleRef0.ofLp)‖ ≤ _
      rw [h0]
      simp only [WithLp.toLp_zero, norm_zero]
      exact div_nonneg (mul_nonneg (by positivity) (hv_pos (.inr (.inr ()))).le)
        (hM_lam ()).le
  have hγ_le : γStar ≤ Real.sqrt 2 / 2 := hopt.le_gamma hfeas0
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hγ_lt : γStar < 1 := by linarith
  exact ⟨γStar, bStar, hopt, hbMem, hγnn, hγ_lt, hv_pos (.inl ()), hv_pos (.inr (.inl ())),
    hv_pos (.inr (.inr ())), hmccf (), hflow (), hlam ()⟩

end TriangleInstantiation

end Papers.arxiv_2410_03023
