module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
   "Global minimization of a minimum of a finite collection of functions", arXiv:2412.04625,
   https://arxiv.org/abs/2412.04625v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Minimum-Structured Preliminaries, Subproblems, and Clarke Analysis

This module establishes the Euclidean, simplex, and Clarke subdifferential preliminaries,
extended-real subproblem formulations, upper and lower model bounds, and the core `MSProblem`
carrier, active sets, feasible-set partition, nondifferentiability, and nonconvexity results
from Sections 1–2.3 of Guillaume Van Dessel and François Glineur, *"Global minimization of a
minimum of a finite collection of functions"* (`arXiv:2412.04625v1`), proved under standard Lean
axioms. Local optimality conditions and global subproblem oracles live in
`Papers.arxiv_2412_04625.LocalOptimality`.

## Main declarations

- **Euclidean preliminaries, simplices, and Clarke subdifferentials**: `lpClosedBall`,
  `lpClosedBall_two_eq_closedBall`, `mem_lpClosedBall_top_iff`, `onesVec`, `effDom`, `simplexSet`,
  `mem_simplexSet_iff`, `ofLp_mem_stdSimplex_iff`,
  `convexHull_eq_simplexSet_comb`, `convexHull_range_eq_stdSimplex`,
  `convexHull_range_eq_simplexSet`, `bouligandGradSet`,
  `clarkeGradSubdiff_eq_convexHull_bouligandGradSet`,
  `not_hasStrictFDerivAt_of_nontrivial_clarkeGradSubdiff`,
  `not_contDiffAt_one_of_nontrivial_clarkeGradSubdiff`,
  `exists_locallyLipschitz_differentiableAt_nontrivial_clarkeGradSubdiff`.
- **Extended-real subproblems and upper/lower model bounds**: `implicitDomain`, `extSubObj`,
  `extFullObj`, `effDom_extSubObj`, `effDom_extFullObj_eq_iUnion_inter`,
  `effDom_extFullObj_eq_inter_iUnion`, `effDom_extFullObj_of_forall_effDom_eq_univ`,
  `extFullObj_lt_top_of_subset_effDom`, `effDom_extSubObj_univ_subset`,
  `effDom_extSubObj_univ_eq_of_forall_eq_univ`, `extFullObj_le_extSubObj_univ`,
  `iInf_extSubObj_eq_iInf_singleton`, `iInf_extFullObj_le_iInf_extSubObj_univ`,
  `extSubObj_univ_le_extFullObj`, `effDom_extFullObj_subset_effDom_extSubObj_univ`,
  `extSubObj_univ_eq_extFullObj_of_mem`, `extFullObj_eq_top_and_extSubObj_lt_top_of_mem_diff`,
  `iInf_extSubObj_univ_le_iInf_extFullObj`.
- **Core `MSProblem` carrier, active sets, nonsmoothness, and nonconvexity**: `MSProblem`,
  `MSProblem.domSet`, `MSProblem.fullDom`, `MSProblem.feasibleSet`, `MSProblem.fullFeasible`,
  `MSProblem.minPiece`, `MSProblem.subObj`, `MSProblem.obj`, `MSProblem.oracleVal`,
  `MSProblem.pieceVal`, `MSProblem.optVal`, `MSProblem.upperBoundVal`, `MSProblem.lowerBoundVal`,
  `MSProblem.activeSet`, `MSProblem.exactActiveSet`, `MSProblem.continuousOn_minPiece`,
  `MSProblem.exists_ball_exactActiveSet_subset_activeSet`, `MSProblem.activeRegion`,
  `MSProblem.exists_partition_fullFeasible_minPiece_eq`,
  `MSProblem.not_differentiableAt_minPiece_of_active_grad_ne`,
  `MSProblem.clarkeGradSubdiff_minPiece_eq_convexHull`, `MSProblem.pieceSublevel`,
  `MSProblem.not_convexOn_minPiece_of_not_convex_pieceSublevel`,
  `MSProblem.not_convex_pieceSublevel_of_not_segment_subset`.

## Source correspondence

- Section 1 (`Eq. (MS)`–`Eq. (5)`, `interacttfssample.tex:105–140`): `implicitDomain`,
  `extSubObj`, `extFullObj`, `MSProblem`, `MSProblem.oracleVal`, `MSProblem.pieceVal`,
  `MSProblem.optVal`, `MSProblem.oracleVal_eq_iInf_singleton`, `MSProblem.optVal_eq_iInf_pieceVal`.
- Section 1.3 (`Eq. (13)`–`Eq. (17)`, `interacttfssample.tex:238–264`): `lpClosedBall`, `onesVec`,
  `effDom`, `simplexSet`, `bouligandGradSet`, `clarkeGradSubdiff_eq_convexHull_bouligandGradSet`,
  `MSProblem.activeSet`, `MSProblem.exactActiveSet`,
  `MSProblem.exists_ball_exactActiveSet_subset_activeSet`.
- Section 2.1 (`Eq. (23)`–`Eq. (27)`, `interacttfssample.tex:329–346`):
  `effDom_extFullObj_eq_iUnion_inter`, `effDom_extFullObj_eq_inter_iUnion`,
  `extFullObj_lt_top_of_subset_effDom`, `MSProblem.optVal_eq_iInf_fullFeasible`,
  `MSProblem.exists_partition_fullFeasible_minPiece_eq`,
  `MSProblem.clarkeGradSubdiff_minPiece_eq_convexHull`, `MSProblem.pieceSublevel`.
- Section 2.3 (`Eq. (33)`–`Eq. (36)`, `interacttfssample.tex:453–470`):
  `extFullObj_le_extSubObj_univ`, `iInf_extSubObj_eq_iInf_singleton`,
  `extSubObj_univ_le_extFullObj`, `iInf_extSubObj_univ_le_iInf_extFullObj`,
  `MSProblem.upperBoundVal`, `MSProblem.lowerBoundVal`.

## Formalization Notes

- Section 1.3, Remark 1 (`interacttfssample.tex:265` in `arXiv:2412.04625v1`): states that for
  locally Lipschitz $h : \mathbb{R}^d \to \mathbb{R}$, if $\partial_C h(x)$ is not a singleton then
  $h$ is not differentiable at $x$. Under plain Fréchet differentiability this requires strict
  differentiability (or $C^1$ regularity): $h(x) = x_0^2 \sin(1 / x_0)$ on $\mathbb{R}^1$
  ($h(0) = 0$) is locally Lipschitz and Fréchet differentiable at $0$ yet has
  $\{-e_0, e_0\} \subseteq \partial_C h(0)$
  (`exists_locallyLipschitz_differentiableAt_nontrivial_clarkeGradSubdiff`). Both the sharp strict
  differentiability / $C^1$ repair (`not_hasStrictFDerivAt_of_nontrivial_clarkeGradSubdiff`,
  `not_contDiffAt_one_of_nontrivial_clarkeGradSubdiff`) and the smooth-piece minimum
  nondifferentiability consequence (`MSProblem.not_differentiableAt_minPiece_of_active_grad_ne`)
  hold unconditionally.
- Section 2.1 (`interacttfssample.tex:351`): prose remarks that nonconvexity of
  $\mathcal{S}_{\{\tilde{i}\}, \nu} \setminus \mathcal{S}_{[n] \setminus \{\tilde{i}\}, \nu}$
  implies nonconvexity of $\mathcal{S}_{[n], \nu}$ (false when the subtracted sublevel lies inside);
  `Problem.lean` omits this step and proves nonconvexity directly from the segment witness
  (`not_convex_pieceSublevel_of_not_segment_subset`).
-/

public section

open Filter Set Function Convexity
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2412_04625

/-! ### 1. Euclidean Preliminaries, Simplices, Convex Hulls, and Clarke Subdifferentials -/

/-- Closed $\ell_p$ ball $\mathbb{B}_p(\bar{x}; R) = \{x \in \mathbb{R}^d \mid
\|x - \bar{x}\|_p \le R\}$. -/
@[expose]
def lpClosedBall {d : ℕ} (p : ℝ≥0∞) (xBar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖WithLp.toLp p (x - xBar).ofLp‖ ≤ R}

/-- Definitional unfolding of `lpClosedBall`. -/
theorem lpClosedBall_def {d : ℕ} (p : ℝ≥0∞) (xBar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    lpClosedBall p xBar R = {x | ‖WithLp.toLp p (x - xBar).ofLp‖ ≤ R} := by rfl

/-- Membership characterization for `lpClosedBall`. -/
@[simp, grind =]
theorem mem_lpClosedBall_iff {d : ℕ} {p : ℝ≥0∞} {xBar x : EuclideanSpace ℝ (Fin d)} {R : ℝ} :
    x ∈ lpClosedBall p xBar R ↔ ‖WithLp.toLp p (x - xBar).ofLp‖ ≤ R := by rfl

/-- For $p = 2$, `lpClosedBall 2 xBar R` coincides with `Metric.closedBall xBar R`. -/
@[simp]
theorem lpClosedBall_two_eq_closedBall {d : ℕ} (xBar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    lpClosedBall 2 xBar R = Metric.closedBall xBar R := by
  ext x; simp [lpClosedBall, Metric.mem_closedBall, dist_eq_norm]

/-- For $p = \infty$ and $R \ge 0$, `x ∈ lpClosedBall ⊤ xBar R` iff $|x_l - \bar{x}_l| \le R$ for
all $l$. -/
theorem mem_lpClosedBall_top_iff {d : ℕ} {xBar x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R) :
    x ∈ lpClosedBall ⊤ xBar R ↔ ∀ l : Fin d, |x l - xBar l| ≤ R := by
  rw [mem_lpClosedBall_iff, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hR]
  simp [Real.norm_eq_abs]

/-- The all-ones vector $\mathbf{1}_d \in \mathbb{R}^d$. -/
@[expose]
noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 (fun _ ↦ 1) := by rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply {d : ℕ} (i : Fin d) : onesVec d i = 1 := by rfl

/-- Euclidean inner product with `onesVec` sums the coordinates. -/
@[simp]
theorem inner_onesVec_left {N : ℕ} (q : EuclideanSpace ℝ (Fin N)) :
    ⟪onesVec N, q⟫_ℝ = ∑ i : Fin N, q i := by simp [onesVec, PiLp.inner_apply]

/-- Natural effective domain $\{x \in \mathbb{R}^d \mid h(x) < \infty\}$ of $h : \mathbb{R}^d \to
\mathrm{EReal}$. -/
@[expose]
def effDom {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EReal) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | h x < ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EReal) :
    effDom h = {x | h x < ⊤} := by rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ effDom h ↔ h x < ⊤ := by rfl

/-- Standard simplex $\Delta^N = \{q \in \mathbb{R}^N \mid \langle \mathbf{1}_N, q \rangle = 1,\,
q \ge \mathbf{0}_N\}$. -/
@[expose]
def simplexSet (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {q | ⟪onesVec N, q⟫_ℝ = 1 ∧ ∀ i : Fin N, 0 ≤ q i}

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def (N : ℕ) :
    simplexSet N = {q | ⟪onesVec N, q⟫_ℝ = 1 ∧ ∀ i : Fin N, 0 ≤ q i} := by rfl

/-- Membership characterization for `simplexSet`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {N : ℕ} {q : EuclideanSpace ℝ (Fin N)} :
    q ∈ simplexSet N ↔ ⟪onesVec N, q⟫_ℝ = 1 ∧ ∀ i : Fin N, 0 ≤ q i := by rfl

/-- Bridge between `simplexSet N` and the weight vectors of `Convexity.StdSimplex ℝ (Fin N)`. -/
theorem ofLp_mem_stdSimplex_iff {N : ℕ} {q : EuclideanSpace ℝ (Fin N)} :
    q.ofLp ∈ Set.range (fun t : StdSimplex ℝ (Fin N) ↦ ⇑t.weights) ↔ q ∈ simplexSet N := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff, mem_simplexSet_iff, inner_onesVec_left, and_comm]

/-- Finite-family simplex characterization of the convex hull of $X \subseteq \mathbb{R}^d$. -/
theorem convexHull_eq_simplexSet_comb {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    convexHull ℝ X = {x | ∃ (N : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin d))
      (q : EuclideanSpace ℝ (Fin N)), (∀ s, g s ∈ X) ∧ q ∈ simplexSet N ∧ x = ∑ s, q s • g s} := by
  ext x
  rw [mem_convexHull_iff_exists_fintype, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, z ∘ e.symm, WithLp.toLp 2 (w ∘ e.symm), fun s ↦ hz (e.symm s), ?_, ?_⟩
    · rw [mem_simplexSet_iff, inner_onesVec_left]
      exact ⟨(Equiv.sum_comp e.symm w).trans hw₁, fun s ↦ hw₀ (e.symm s)⟩
    · exact (Equiv.sum_comp e.symm fun i ↦ w i • z i).symm
  · rintro ⟨N, g, q, hg, hq, rfl⟩
    rw [mem_simplexSet_iff, inner_onesVec_left] at hq
    exact ⟨Fin N, inferInstance, q.ofLp, g, hq.2, hq.1, hg, rfl⟩

/-- Explicit standard-simplex convex-combination representation of $\mathrm{conv}(
\{g^{(s)}\}_{s=1}^N)$ via `Convexity.StdSimplex ℝ (Fin N)`. -/
theorem convexHull_range_eq_stdSimplex {d N : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin d)) :
    convexHull ℝ (Set.range g) =
      {x | ∃ q : StdSimplex ℝ (Fin N), x = ∑ s, q.weights s • g s} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨s, rfl⟩
    let qs : StdSimplex ℝ (Fin N) := StdSimplex.single s
    refine ⟨qs, ?_⟩
    have hsingle : ∀ j : Fin N, qs.weights j = if j = s then 1 else 0 := fun j ↦ by
      simp [qs, StdSimplex.single, Finsupp.single_apply, eq_comm]
    simp [hsingle]
  · rintro x ⟨qx, rfl⟩ y ⟨qy, rfl⟩ a b ha hb hab
    obtain ⟨qz, hqz⟩ := StdSimplex.convex_range_toFun_comp_weights ℝ (Fin N)
      ⟨qx, rfl⟩ ⟨qy, rfl⟩ ha hb hab
    refine ⟨qz, ?_⟩
    have hcoord : ∀ s : Fin N, qz.weights s = a * qx.weights s + b * qy.weights s := fun s ↦ by
      have hs := congrFun hqz s
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs
    simp only [hcoord, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  · rintro x ⟨q, rfl⟩
    exact mem_convexHull_of_exists_fintype q.weights g q.weights_nonneg q.total_of_fintype
      (fun s ↦ Set.mem_range_self s) rfl

/-- `simplexSet` version of `convexHull_range_eq_stdSimplex` on `EuclideanSpace ℝ (Fin N)`. -/
theorem convexHull_range_eq_simplexSet {d N : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin d)) :
    convexHull ℝ (Set.range g) = {x | ∃ q ∈ simplexSet N, x = ∑ s, q s • g s} := by
  rw [convexHull_range_eq_stdSimplex]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨WithLp.toLp 2 ⇑q.weights, ofLp_mem_stdSimplex_iff.mp ⟨q, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨qt, hqt⟩ := ofLp_mem_stdSimplex_iff.mpr hq
    exact ⟨qt, by simp [hqt]⟩

/-- Bouligand limiting gradient set $D_h(x) = \{g \in \mathbb{R}^d \mid \exists x_k \to x,\,
\nabla h(x_k) \to g\}$. -/
def bouligandGradSet {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {g | ∃ xk : ℕ → EuclideanSpace ℝ (Fin d), Tendsto xk atTop (𝓝 x) ∧
    (∀ k, DifferentiableAt ℝ h (xk k)) ∧ Tendsto (fun k ↦ gradient h (xk k)) atTop (𝓝 g)}

/-- Definitional unfolding of `bouligandGradSet`. -/
theorem bouligandGradSet_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bouligandGradSet h x = {g | ∃ xk : ℕ → EuclideanSpace ℝ (Fin d), Tendsto xk atTop (𝓝 x) ∧
      (∀ k, DifferentiableAt ℝ h (xk k)) ∧ Tendsto (fun k ↦ gradient h (xk k)) atTop (𝓝 g)} := by
  rfl

/-- Membership characterization for `bouligandGradSet`. -/
@[simp, grind =]
theorem mem_bouligandGradSet_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} :
    g ∈ bouligandGradSet h x ↔ ∃ xk : ℕ → EuclideanSpace ℝ (Fin d), Tendsto xk atTop (𝓝 x) ∧
      (∀ k, DifferentiableAt ℝ h (xk k)) ∧ Tendsto (fun k ↦ gradient h (xk k)) atTop (𝓝 g) :=
  by rfl

private lemma bouligandGradSet_eq_image_bouligandJacobian {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bouligandGradSet h x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearEquiv.toLinearMap ''
        VariationalAnalysis.bouligandJacobian h x := by
  let Φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  ext g
  simp only [mem_bouligandGradSet_iff, Set.mem_image, VariationalAnalysis.mem_bouligandJacobian_iff]
  constructor
  · rintro ⟨xk, hxk, hdiff, hgrad⟩
    refine ⟨Φ g, ⟨xk, hxk, hdiff, ?_⟩, Φ.symm_apply_apply g⟩
    exact ((Φ.continuous.tendsto g).comp hgrad).congr fun k ↦ by simp [Φ, gradient]
  · rintro ⟨L, ⟨xk, hxk, hdiff, hfderiv⟩, rfl⟩
    exact ⟨xk, hxk, hdiff, (Φ.symm.continuous.tendsto L).comp hfderiv⟩

/-- **Rademacher / Bouligand representation of the Clarke generalized gradient**: for $h$ locally
Lipschitz at $x \in \mathbb{R}^d$, $\partial_C h(x) = \mathrm{conv}(D_h(x))$. -/
theorem clarkeGradSubdiff_eq_convexHull_bouligandGradSet {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hh : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    VariationalAnalysis.clarkeGradSubdiff h x = convexHull ℝ (bouligandGradSet h x) := by
  let Φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  rw [bouligandGradSet_eq_image_bouligandJacobian, ← LinearMap.image_convexHull,
    ← VariationalAnalysis.clarkeJacobian_def,
    VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hh]
  ext g
  simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff, Set.mem_image]
  exact ⟨fun hg ↦ ⟨innerSL ℝ g, hg, Φ.symm_apply_apply g⟩,
    fun ⟨L, hL, hLg⟩ ↦ hLg ▸ (show innerSL ℝ (Φ.symm L) = L from Φ.apply_symm_apply L).symm ▸ hL⟩

/-- If $\partial_C h(x)$ is not a singleton, then $h$ is not strictly Fréchet differentiable at
$x$. -/
theorem not_hasStrictFDerivAt_of_nontrivial_clarkeGradSubdiff {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hnt : (VariationalAnalysis.clarkeGradSubdiff h x).Nontrivial)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ¬ HasStrictFDerivAt h L x := fun hstrict ↦ by
  let Φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hL : L = innerSL ℝ (Φ.symm L) := (Φ.apply_symm_apply L).symm
  rw [hL] at hstrict
  exact Set.not_nontrivial_singleton (hstrict.clarkeGradSubdiff_eq_singleton ▸ hnt)

/-- If $\partial_C h(x)$ is not a singleton, then $h$ is not $C^1$ at $x$. -/
theorem not_contDiffAt_one_of_nontrivial_clarkeGradSubdiff {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hnt : (VariationalAnalysis.clarkeGradSubdiff h x).Nontrivial) :
    ¬ ContDiffAt ℝ 1 h x := fun hc1 ↦
  not_hasStrictFDerivAt_of_nontrivial_clarkeGradSubdiff hnt (fderiv ℝ h x)
    (hc1.hasStrictFDerivAt_fderiv one_ne_zero)

private noncomputable def dampedOscReal (t : ℝ) : ℝ := t ^ 2 * Real.sin t⁻¹

private lemma hasDerivAt_dampedOscReal_zero : HasDerivAt dampedOscReal 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_)
    (continuous_abs.tendsto' 0 0 abs_zero)
  simp only [dampedOscReal, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, smul_zero,
    Real.norm_eq_abs]
  by_cases ht : t = 0
  · simp [ht]
  · have hcancel : |t|⁻¹ * |t| ^ 2 = |t| := by
      have ha : |t| ≠ 0 := abs_ne_zero.mpr ht
      field_simp [ha]
    rw [abs_mul, abs_pow, ← mul_assoc, hcancel]
    exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one t⁻¹)

private lemma hasDerivAt_dampedOscReal_of_ne {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt dampedOscReal (2 * t * Real.sin t⁻¹ - Real.cos t⁻¹) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin s⁻¹) (Real.cos t⁻¹ * -(t ^ 2)⁻¹) t :=
    (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht)
  have hmul := hpow.mul hsin
  have hval : 2 * t * Real.sin t⁻¹ + t ^ 2 * (Real.cos t⁻¹ * -(t ^ 2)⁻¹) =
      2 * t * Real.sin t⁻¹ - Real.cos t⁻¹ := by
    have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [hsq]; ring
  rwa [hval] at hmul

private lemma differentiable_dampedOscReal : Differentiable ℝ dampedOscReal := fun t ↦
  if ht : t = 0 then (ht ▸ hasDerivAt_dampedOscReal_zero).differentiableAt
  else (hasDerivAt_dampedOscReal_of_ne ht).differentiableAt

private lemma abs_deriv_dampedOscReal_le (t : ℝ) : |deriv dampedOscReal t| ≤ 2 * |t| + 1 := by
  by_cases ht : t = 0
  · subst ht; rw [hasDerivAt_dampedOscReal_zero.deriv]; simp
  · rw [(hasDerivAt_dampedOscReal_of_ne ht).deriv]
    have h2 : |2 * t * Real.sin t⁻¹| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    linarith [abs_sub (2 * t * Real.sin t⁻¹) (Real.cos t⁻¹), Real.abs_cos_le_one t⁻¹]

private lemma locallyLipschitz_dampedOscReal : LocallyLipschitz dampedOscReal := fun t₀ ↦ by
  let K : ℝ≥0 := ⟨2 * (|t₀| + 1) + 1, by positivity⟩
  refine ⟨K, Metric.ball t₀ 1, Metric.ball_mem_nhds t₀ zero_lt_one, ?_⟩
  refine (convex_ball t₀ 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun t _ ↦ differentiable_dampedOscReal t) fun t ht ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have hK : (K : ℝ) = 2 * (|t₀| + 1) + 1 := rfl
  have hd : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
  linarith [abs_deriv_dampedOscReal_le t, abs_sub_abs_le_abs_sub t t₀, hK]

/-- **Counterexample to plain Fréchet differentiability from nontrivial Clarke gradient**: on
$\mathbb{R}^1$, $h(x) = x_0^2 \sin(1 / x_0)$ ($h(0) = 0$) is locally Lipschitz and Fréchet
differentiable at $0$, yet $\partial_C h(0)$ is nontrivial (containing $-e_0$ and $+e_0$). -/
theorem exists_locallyLipschitz_differentiableAt_nontrivial_clarkeGradSubdiff :
    ∃ h : EuclideanSpace ℝ (Fin 1) → ℝ,
      LocallyLipschitz h ∧ DifferentiableAt ℝ h 0 ∧
        (VariationalAnalysis.clarkeGradSubdiff h 0).Nontrivial := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := dampedOscReal ∘ proj0
  have hproj_eq : proj0 = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0 := by
    ext v; simp [proj0, e0, EuclideanSpace.inner_single_left]
  have hhasGrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt h (deriv dampedOscReal (proj0 x) • e0) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, ← hproj_eq]
    have hd := (differentiable_dampedOscReal (proj0 x)).hasDerivAt.hasFDerivAt.comp x
      proj0.hasFDerivAt
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (deriv dampedOscReal (proj0 x)) ∘L proj0 =
        deriv dampedOscReal (proj0 x) • proj0 := by
      ext v; simp [smul_eq_mul, mul_comm]
    rwa [hlin] at hd
  have hlip : LocallyLipschitz h :=
    locallyLipschitz_dampedOscReal.comp proj0.lipschitzWith.locallyLipschitz
  have hclarke := clarkeGradSubdiff_eq_convexHull_bouligandGradSet
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hlip 0)
  have hinv_tend : Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * Real.pi)⁻¹
  have hmem_neg : -e0 ∈ bouligandGradSet h 0 := by
    let tk : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹
    have htk_pos : ∀ k, 0 < tk k := fun k ↦ by positivity
    have htk_tend : Tendsto tk atTop (𝓝 0) := hinv_tend.congr fun k ↦ by
      dsimp [tk]; push_cast; field_simp
    refine ⟨fun k ↦ tk k • e0, by simpa using htk_tend.smul_const e0,
      fun k ↦ (hhasGrad _).differentiableAt, ?_⟩
    have hgrad_eq : ∀ k, gradient h (tk k • e0) = -e0 := fun k ↦ by
      rw [(hhasGrad (tk k • e0)).gradient]
      have hp : proj0 (tk k • e0) = tk k := by simp [proj0, e0]
      have hsin0 : Real.sin ((k + 1 : ℕ) * (2 * Real.pi)) = 0 := by
        simpa using Real.sin_add_nat_mul_two_pi 0 (k + 1)
      rw [hp, (hasDerivAt_dampedOscReal_of_ne (htk_pos k).ne').deriv, inv_inv, hsin0,
        Real.cos_nat_mul_two_pi]
      simp
    simp [hgrad_eq]
  have hmem_pos : e0 ∈ bouligandGradSet h 0 := by
    let sk : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi)⁻¹
    have hsk_pos : ∀ k, 0 < sk k := fun k ↦ by positivity
    have hsk_tend : Tendsto sk atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hsk_pos k).le) (fun k ↦ by
        have hle : ((k : ℝ) + 1) * (2 * Real.pi) ≤
            ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by
          push_cast; linarith [Real.pi_pos]
        calc sk k ≤ (((k : ℝ) + 1) * (2 * Real.pi))⁻¹ := inv_anti₀ (by positivity) hle
          _ = (2 * Real.pi)⁻¹ * ((k : ℝ) + 1)⁻¹ := by
              rw [mul_inv_rev, mul_comm (2 * Real.pi)⁻¹]) hinv_tend
    refine ⟨fun k ↦ sk k • e0, by simpa using hsk_tend.smul_const e0,
      fun k ↦ (hhasGrad _).differentiableAt, ?_⟩
    have hgrad_eq : ∀ k, gradient h (sk k • e0) = e0 := fun k ↦ by
      rw [(hhasGrad (sk k • e0)).gradient]
      have hp : proj0 (sk k • e0) = sk k := by simp [proj0, e0]
      have hinv : (sk k)⁻¹ = Real.pi + (k + 1 : ℕ) * (2 * Real.pi) := by rw [inv_inv, add_comm]
      have hcos : Real.cos (Real.pi + (k + 1 : ℕ) * (2 * Real.pi)) = -1 := by
        rw [add_comm]; exact Real.cos_nat_mul_two_pi_add_pi (k + 1)
      rw [hp, (hasDerivAt_dampedOscReal_of_ne (hsk_pos k).ne').deriv, hinv,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi, hcos]
      simp
    simp [hgrad_eq]
  refine ⟨h, hlip, (hhasGrad 0).differentiableAt, -e0, ?_, e0, ?_, fun heq ↦ ?_⟩
  · rw [hclarke]; exact subset_convexHull ℝ _ hmem_neg
  · rw [hclarke]; exact subset_convexHull ℝ _ hmem_pos
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [e0] at h0; linarith

/-! ### 2. Extended-Real Subproblems, Domains, and Upper/Lower Model Bounds -/

/-- Implicit constraint domain $\mathcal{D}^{(S)} = \{x \in \mathbb{R}^d \mid \forall j \in S,\,
c^{(j)}(x) \le 0\}$. -/
@[expose]
def implicitDomain {d m : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Finset (Fin m)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j ∈ S, c j x ≤ 0}

/-- Definitional unfolding of `implicitDomain`. -/
theorem implicitDomain_def {d m : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Finset (Fin m)) : implicitDomain c S = {x | ∀ j ∈ S, c j x ≤ 0} := by rfl

/-- Membership characterization for `implicitDomain`. -/
@[simp, grind =]
theorem mem_implicitDomain_iff {d m : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ implicitDomain c S ↔ ∀ j ∈ S, c j x ≤ 0 := by rfl

/-- `implicitDomain c ∅ = Set.univ`. -/
@[simp]
theorem implicitDomain_empty {d m : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    implicitDomain c ∅ = Set.univ := by ext x; simp

/-- Antitonicity of `implicitDomain c` in the constraint index subset $S$. -/
theorem implicitDomain_antitone {d m : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    Antitone (implicitDomain c) := fun _ _ hS _ hx j hj ↦ hx j (hS hj)

/-- `implicitDomain` turns finite unions of constraint subsets into set intersections. -/
theorem implicitDomain_union {d m : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (S₁ S₂ : Finset (Fin m)) :
    implicitDomain c (S₁ ∪ S₂) = implicitDomain c S₁ ∩ implicitDomain c S₂ := by
  ext x
  simp only [mem_implicitDomain_iff, Set.mem_inter_iff, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), fun j hj ↦ h j (Or.inr hj)⟩,
    fun ⟨h₁, h₂⟩ j hj ↦ hj.elim (h₁ j) (h₂ j)⟩

/-- Extended-real subproblem objective $F^{(H, S)}(x) = \inf_{i \in H} f^{(i)}(x)$ on
$\mathcal{D}^{(S)}$ and $\infty$ outside $\mathcal{D}^{(S)}$. -/
noncomputable def extSubObj {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n)) (S : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : EReal := by
  classical
  exact if x ∈ implicitDomain c S then ⨅ i ∈ H, f i x else ⊤

/-- Formula for `extSubObj` on `implicitDomain c S`. -/
@[simp]
theorem extSubObj_of_mem {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n)) (S : Finset (Fin m))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ implicitDomain c S) :
    extSubObj f c H S x = ⨅ i ∈ H, f i x := by
  classical simp [extSubObj, hx]

/-- Outside `implicitDomain c S`, `extSubObj` evaluates to `⊤`. -/
@[simp]
theorem extSubObj_of_notMem {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n)) (S : Finset (Fin m))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ implicitDomain c S) :
    extSubObj f c H S x = ⊤ := by
  classical simp [extSubObj, hx]

/-- Pointwise decomposition $F^{(H, S)}(x) = \inf_{i \in H} F^{(\{i\}, S)}(x)$. -/
theorem extSubObj_eq_iInf_singleton {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n)) (S : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    extSubObj f c H S x = ⨅ i ∈ H, extSubObj f c {i} S x := by
  by_cases hx : x ∈ implicitDomain c S <;> simp [hx]

/-- Full extended-real objective $F := F^{([n], [m])}$. -/
noncomputable def extFullObj {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → EReal :=
  extSubObj f c Finset.univ Finset.univ

/-- Definitional unfolding of `extFullObj`. -/
theorem extFullObj_def {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    extFullObj f c = extSubObj f c Finset.univ Finset.univ := by rfl

/-- Exact effective domain of `extSubObj f c H S`. -/
theorem effDom_extSubObj {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n)) (S : Finset (Fin m)) :
    effDom (extSubObj f c H S) = implicitDomain c S ∩ ⋃ i ∈ H, effDom (f i) := by
  ext x; by_cases hx : x ∈ implicitDomain c S <;> simp [effDom, hx, iInf_lt_iff]

/-- Domain identity $\mathrm{dom}\,F = \bigcup_{i=1}^n (\mathcal{D}^{([m])} \cap
\mathrm{dom}\,f^{(i)})$. -/
theorem effDom_extFullObj_eq_iUnion_inter {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    effDom (extFullObj f c) = ⋃ i : Fin n, (implicitDomain c Finset.univ ∩ effDom (f i)) := by
  rw [extFullObj_def, effDom_extSubObj]; ext x; simp

/-- Factored domain identity $\mathrm{dom}\,F = \mathcal{D}^{([m])} \cap \bigcup_{i=1}^n
\mathrm{dom}\,f^{(i)}$. -/
theorem effDom_extFullObj_eq_inter_iUnion {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    effDom (extFullObj f c) = implicitDomain c Finset.univ ∩ ⋃ i : Fin n, effDom (f i) := by
  rw [extFullObj_def, effDom_extSubObj]; ext x; simp

/-- When $n \ge 1$ and every piece has full natural domain $\mathbb{R}^d$,
$\mathrm{dom}\,F = \mathcal{D}^{([m])}$. -/
theorem effDom_extFullObj_of_forall_effDom_eq_univ {d n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → EReal} {c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, effDom (f i) = Set.univ) :
    effDom (extFullObj f c) = implicitDomain c Finset.univ := by
  have i₀ : Fin n := ⟨0, NeZero.pos n⟩
  rw [effDom_extFullObj_eq_inter_iUnion]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, hf, Set.mem_univ, exists_const, and_true]

/-- When $n \ge 1$ and $\mathcal{X} \subseteq \mathrm{dom}\,f^{(i)}$ for all $i$, every
$x \in \mathcal{X} \cap \mathcal{D}^{([m])}$ satisfies $F(x) < \infty$. -/
theorem extFullObj_lt_top_of_subset_effDom {d n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → EReal} {c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : ∀ i, X ⊆ effDom (f i))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X ∩ implicitDomain c Finset.univ) :
    extFullObj f c x < ⊤ := by
  have i₀ : Fin n := ⟨0, NeZero.pos n⟩
  rw [← mem_effDom_iff, effDom_extFullObj_eq_inter_iUnion]
  exact ⟨hx.2, Set.mem_iUnion.mpr ⟨i₀, hX i₀ hx.1⟩⟩

/-- Upper-model domain inclusion $\mathrm{dom}\,F^{(H, [m])} \subseteq \mathrm{dom}\,F$. -/
theorem effDom_extSubObj_univ_subset {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n)) :
    effDom (extSubObj f c H Finset.univ) ⊆ effDom (extFullObj f c) := by
  rw [effDom_extSubObj, effDom_extFullObj_eq_inter_iUnion]
  rintro x ⟨hc, hxH⟩
  obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hxH
  exact ⟨hc, Set.mem_iUnion.mpr ⟨i, hi⟩⟩

/-- Equality $\mathrm{dom}\,F^{(H, [m])} = \mathrm{dom}\,F$ when $H$ is nonempty and all pieces in
$H$ have full natural domain. -/
theorem effDom_extSubObj_univ_eq_of_forall_eq_univ {d n m : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → EReal} {c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {H : Finset (Fin n)} (hH : H.Nonempty) (hf : ∀ i ∈ H, effDom (f i) = Set.univ) :
    effDom (extSubObj f c H Finset.univ) = effDom (extFullObj f c) := by
  refine Subset.antisymm (effDom_extSubObj_univ_subset f c H) ?_
  obtain ⟨i₀, hi₀⟩ := hH
  rw [effDom_extSubObj, effDom_extFullObj_eq_inter_iUnion]
  exact fun x ⟨hc, _⟩ ↦ ⟨hc, Set.mem_iUnion₂.mpr ⟨i₀, hi₀, by rw [hf i₀ hi₀]; trivial⟩⟩

/-- **Upper-model inequality**: $F(x) \le F^{(H, [m])}(x)$ for every $H \subseteq [n]$ and $x$. -/
theorem extFullObj_le_extSubObj_univ {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (H : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    extFullObj f c x ≤ extSubObj f c H Finset.univ x := by
  by_cases hx : x ∈ implicitDomain c Finset.univ
  · simp only [extFullObj_def, extSubObj_of_mem _ _ _ _ hx]
    exact le_iInf₂ fun i _ ↦ iInf₂_le i (Finset.mem_univ i)
  · simp [extFullObj_def, hx]

/-- Subproblem infimum decomposition $\inf_{x \in \mathcal{X}} F^{(H, S)}(x) =
\inf_{i \in H} \inf_{x \in \mathcal{X}} F^{(\{i\}, S)}(x)$. -/
theorem iInf_extSubObj_eq_iInf_singleton {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (H : Finset (Fin n)) (S : Finset (Fin m)) :
    (⨅ x ∈ X, extSubObj f c H S x) = ⨅ i ∈ H, ⨅ x ∈ X, extSubObj f c {i} S x := by
  simp_rw [extSubObj_eq_iInf_singleton f c H S]
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun i hi ↦ le_iInf₂ fun x hx ↦ iInf₂_le_of_le x hx (iInf₂_le i hi)
  · exact le_iInf₂ fun x hx ↦ le_iInf₂ fun i hi ↦ iInf₂_le_of_le i hi (iInf₂_le x hx)

/-- **Upper bound on optimal value**: $\inf_{x \in \mathcal{X}} F(x) \le
\inf_{x \in \mathcal{X}} F^{(H, [m])}(x)$. -/
theorem iInf_extFullObj_le_iInf_extSubObj_univ {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (H : Finset (Fin n)) :
    (⨅ x ∈ X, extFullObj f c x) ≤ ⨅ x ∈ X, extSubObj f c H Finset.univ x :=
  iInf₂_mono fun x _ ↦ extFullObj_le_extSubObj_univ f c H x

/-- **Lower-model inequality**: $F^{([n], S)}(x) \le F(x)$ for every $S \subseteq [m]$ and $x$. -/
theorem extSubObj_univ_le_extFullObj {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (S : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    extSubObj f c Finset.univ S x ≤ extFullObj f c x := by
  by_cases hx : x ∈ implicitDomain c Finset.univ
  · simp [extFullObj_def, hx, implicitDomain_antitone c (Finset.subset_univ S) hx]
  · simp [extFullObj_def, hx]

/-- Lower-model domain inclusion $\mathrm{dom}\,F \subseteq \mathrm{dom}\,F^{([n], S)}$. -/
theorem effDom_extFullObj_subset_effDom_extSubObj_univ {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Finset (Fin m)) :
    effDom (extFullObj f c) ⊆ effDom (extSubObj f c Finset.univ S) :=
  fun x hx ↦ (extSubObj_univ_le_extFullObj f c S x).trans_lt hx

/-- Exact agreement $F^{([n], S)}(x) = F(x)$ on $\mathcal{D}^{([m])}$. -/
theorem extSubObj_univ_eq_extFullObj_of_mem {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Finset (Fin m)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ implicitDomain c Finset.univ) :
    extSubObj f c Finset.univ S x = extFullObj f c x := by
  simp [extFullObj_def, hx, implicitDomain_antitone c (Finset.subset_univ S) hx]

/-- On $\mathrm{dom}\,F^{([n], S)} \setminus \mathcal{D}^{([m])}$, $F(x) = \infty$ whereas
$F^{([n], S)}(x) < \infty$. -/
theorem extFullObj_eq_top_and_extSubObj_lt_top_of_mem_diff {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Finset (Fin m)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ effDom (extSubObj f c Finset.univ S) \ implicitDomain c Finset.univ) :
    extFullObj f c x = ⊤ ∧ extSubObj f c Finset.univ S x < ⊤ :=
  ⟨extSubObj_of_notMem f c Finset.univ Finset.univ hx.2, hx.1⟩

/-- **Lower bound on optimal value**: $\inf_{x \in \mathcal{X}} F^{([n], S)}(x) \le
\inf_{x \in \mathcal{X}} F(x)$. -/
theorem iInf_extSubObj_univ_le_iInf_extFullObj {d n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → EReal) (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (S : Finset (Fin m)) :
    (⨅ x ∈ X, extSubObj f c Finset.univ S x) ≤ ⨅ x ∈ X, extFullObj f c x :=
  iInf₂_mono fun x _ ↦ extSubObj_univ_le_extFullObj f c S x

/-! ### 3. Minimum-Structured Optimization Problem (`MSProblem`) and Active Sets -/

/-- A minimum-structured (MS) optimization problem on $\mathbb{R}^d$ with base set
$\mathcal{X} \subseteq \mathbb{R}^d$, $n$ real-valued objective pieces $\{f^{(i)}\}_{i \in [n]}$,
and $m$ real-valued functional inequality constraints $\{c^{(j)}(x) \le 0\}_{j \in [m]}$. -/
@[ext]
structure MSProblem (d n m : ℕ) where
  /-- The base constraint set $\mathcal{X} \subseteq \mathbb{R}^d$. -/
  baseSet : Set (EuclideanSpace ℝ (Fin d))
  /-- The collection of $n$ objective pieces $f^{(i)} : \mathbb{R}^d \to \mathbb{R}$. -/
  piece : Fin n → EuclideanSpace ℝ (Fin d) → ℝ
  /-- The collection of $m$ functional constraints $c^{(j)} : \mathbb{R}^d \to \mathbb{R}$. -/
  constraint : Fin m → EuclideanSpace ℝ (Fin d) → ℝ

namespace MSProblem

variable {d n m : ℕ} (P : MSProblem d n m)

/-- Implicit domain $\mathcal{D}^{(S)}$ of `P` for $S \subseteq [m]$. -/
@[expose]
def domSet (S : Finset (Fin m)) : Set (EuclideanSpace ℝ (Fin d)) := implicitDomain P.constraint S

/-- Definitional unfolding of `MSProblem.domSet`. -/
theorem domSet_def (S : Finset (Fin m)) : P.domSet S = implicitDomain P.constraint S := by rfl

/-- Membership characterization for `MSProblem.domSet`. -/
@[simp, grind =]
theorem mem_domSet_iff {S : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.domSet S ↔ ∀ j ∈ S, P.constraint j x ≤ 0 := by rfl

/-- `P.domSet ∅ = Set.univ`. -/
@[simp]
theorem domSet_empty : P.domSet ∅ = Set.univ := implicitDomain_empty P.constraint

/-- Antitonicity of `P.domSet`. -/
theorem domSet_antitone : Antitone P.domSet := implicitDomain_antitone P.constraint

/-- `P.domSet` turns unions into intersections. -/
theorem domSet_union (S₁ S₂ : Finset (Fin m)) :
    P.domSet (S₁ ∪ S₂) = P.domSet S₁ ∩ P.domSet S₂ :=
  implicitDomain_union P.constraint S₁ S₂

/-- Full implicit constraint domain $\mathcal{D}^{([m])}$ of `P`. -/
@[expose]
def fullDom : Set (EuclideanSpace ℝ (Fin d)) := P.domSet Finset.univ

/-- Definitional unfolding of `MSProblem.fullDom`. -/
theorem fullDom_def : P.fullDom = P.domSet Finset.univ := by rfl

/-- Membership characterization for `MSProblem.fullDom`. -/
@[simp, grind =]
theorem mem_fullDom_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.fullDom ↔ ∀ j : Fin m, P.constraint j x ≤ 0 := by simp [fullDom]

/-- Inclusion `P.fullDom ⊆ P.domSet S` for every $S \subseteq [m]$. -/
theorem fullDom_subset_domSet (S : Finset (Fin m)) : P.fullDom ⊆ P.domSet S :=
  P.domSet_antitone (Finset.subset_univ S)

/-- Relaxed feasible set $\mathcal{X} \cap \mathcal{D}^{(S)}$ for constraint subset $S$. -/
@[expose]
def feasibleSet (S : Finset (Fin m)) : Set (EuclideanSpace ℝ (Fin d)) := P.baseSet ∩ P.domSet S

/-- Definitional unfolding of `MSProblem.feasibleSet`. -/
theorem feasibleSet_def (S : Finset (Fin m)) : P.feasibleSet S = P.baseSet ∩ P.domSet S := by rfl

/-- Membership characterization for `MSProblem.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {S : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.feasibleSet S ↔ x ∈ P.baseSet ∧ ∀ j ∈ S, P.constraint j x ≤ 0 := by simp [feasibleSet]

/-- `P.feasibleSet ∅ = P.baseSet`. -/
@[simp]
theorem feasibleSet_empty : P.feasibleSet ∅ = P.baseSet := by simp [feasibleSet]

/-- Antitonicity of `P.feasibleSet` in $S$. -/
theorem feasibleSet_antitone : Antitone P.feasibleSet :=
  fun _ _ hS _ hx ↦ ⟨hx.1, P.domSet_antitone hS hx.2⟩

/-- Full feasible set $\mathcal{X} \cap \mathcal{D}^{([m])}$ of `P`. -/
@[expose]
def fullFeasible : Set (EuclideanSpace ℝ (Fin d)) := P.feasibleSet Finset.univ

/-- Definitional unfolding of `MSProblem.fullFeasible`. -/
theorem fullFeasible_def : P.fullFeasible = P.feasibleSet Finset.univ := by rfl

/-- Membership characterization for `MSProblem.fullFeasible`. -/
@[simp, grind =]
theorem mem_fullFeasible_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.fullFeasible ↔ x ∈ P.baseSet ∧ ∀ j : Fin m, P.constraint j x ≤ 0 := by
  simp [fullFeasible]

/-- Inclusion `P.fullFeasible ⊆ P.feasibleSet S` for every $S \subseteq [m]$. -/
theorem fullFeasible_subset_feasibleSet (S : Finset (Fin m)) :
    P.fullFeasible ⊆ P.feasibleSet S :=
  P.feasibleSet_antitone (Finset.subset_univ S)

/-- Pointwise finite minimum $\min_{i \in [n]} f^{(i)}(x)$ of the real pieces when $n \ge 1$. -/
@[expose]
noncomputable def minPiece [NeZero n] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ P.piece i x)

/-- Definitional unfolding of `MSProblem.minPiece`. -/
theorem minPiece_def [NeZero n] (x : EuclideanSpace ℝ (Fin d)) :
    P.minPiece x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ P.piece i x) := by rfl

/-- `P.minPiece x ≤ P.piece i x` for every $i \in [n]$. -/
theorem minPiece_le_piece [NeZero n] (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    P.minPiece x ≤ P.piece i x :=
  Finset.inf'_le (fun j ↦ P.piece j x) (Finset.mem_univ i)

/-- Universal greatest-lower-bound property of `P.minPiece`. -/
@[simp]
theorem le_minPiece_iff [NeZero n] {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    c ≤ P.minPiece x ↔ ∀ i : Fin n, c ≤ P.piece i x := by simp [minPiece]

/-- Every point $x$ has at least one piece attaining `P.minPiece x`. -/
theorem exists_piece_eq_minPiece [NeZero n] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin n, P.piece i x = P.minPiece x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ P.piece j x)
  exact ⟨i, hi.symm⟩

private lemma coe_finset_inf'_ereal {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    ((s.inf' hs g : ℝ) : EReal) = ⨅ i ∈ s, (g i : EReal) := by
  refine le_antisymm (le_iInf₂ fun i hi ↦ EReal.coe_le_coe_iff.mpr (Finset.inf'_le g hi)) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs g
  exact heq ▸ iInf₂_le i₀ hi₀

/-- Extended-real subproblem objective $F^{(H, S)}$ associated with `P`. -/
noncomputable def subObj (H : Finset (Fin n)) (S : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin d) → EReal :=
  extSubObj (fun i x ↦ (P.piece i x : EReal)) P.constraint H S

/-- Definitional unfolding of `MSProblem.subObj`. -/
theorem subObj_def (H : Finset (Fin n)) (S : Finset (Fin m)) :
    P.subObj H S = extSubObj (fun i x ↦ (P.piece i x : EReal)) P.constraint H S := by rfl

/-- Outside `P.domSet S`, `P.subObj H S x = ⊤`. -/
@[simp]
theorem subObj_of_notMem_domSet (H : Finset (Fin n)) (S : Finset (Fin m))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ P.domSet S) :
    P.subObj H S x = ⊤ := extSubObj_of_notMem _ _ H S hx

/-- On `P.domSet S`, `P.subObj H S x` equals the finite real minimum over $H$ when $H.Nonempty$. -/
theorem subObj_of_mem_domSet {H : Finset (Fin n)} (hH : H.Nonempty) (S : Finset (Fin m))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.domSet S) :
    P.subObj H S x = ((H.inf' hH fun i ↦ P.piece i x : ℝ) : EReal) := by
  rw [subObj_def, extSubObj_of_mem _ _ H S hx, coe_finset_inf'_ereal]

/-- Singleton-piece specialization of `P.subObj` on `P.domSet S`. -/
@[simp]
theorem subObj_singleton_of_mem_domSet (i : Fin n) (S : Finset (Fin m))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.domSet S) :
    P.subObj {i} S x = (P.piece i x : EReal) := by
  rw [P.subObj_of_mem_domSet (Finset.singleton_nonempty i) S hx, Finset.inf'_singleton]

/-- Full extended-real objective $F := F^{([n], [m])}$ of `P`. -/
noncomputable def obj : EuclideanSpace ℝ (Fin d) → EReal := P.subObj Finset.univ Finset.univ

/-- Definitional unfolding of `MSProblem.obj`. -/
theorem obj_def : P.obj = P.subObj Finset.univ Finset.univ := by rfl

/-- On `P.fullDom` with $n \ge 1$, `P.obj x = (P.minPiece x : EReal)`. -/
@[simp]
theorem obj_of_mem_fullDom [NeZero n] {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.fullDom) :
    P.obj x = (P.minPiece x : EReal) :=
  P.subObj_of_mem_domSet Finset.univ_nonempty Finset.univ hx

/-- Outside `P.fullDom`, `P.obj x = ⊤`. -/
@[simp]
theorem obj_of_notMem_fullDom {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ P.fullDom) :
    P.obj x = ⊤ :=
  P.subObj_of_notMem_domSet Finset.univ Finset.univ hx

/-- When $n \ge 1$, the effective domain of `P.obj` is `P.fullDom`. -/
@[simp]
theorem effDom_obj [NeZero n] : effDom P.obj = P.fullDom :=
  effDom_extFullObj_of_forall_effDom_eq_univ fun _ ↦ by ext x; simp [effDom, EReal.coe_lt_top]

/-- Oracle subproblem optimal value $\nu(H, S) := \inf_{x \in \mathcal{X}} F^{(H, S)}(x)$. -/
@[expose]
noncomputable def oracleVal (H : Finset (Fin n)) (S : Finset (Fin m)) : EReal :=
  ⨅ x ∈ P.baseSet, P.subObj H S x

/-- Definitional unfolding of `MSProblem.oracleVal`. -/
theorem oracleVal_def (H : Finset (Fin n)) (S : Finset (Fin m)) :
    P.oracleVal H S = ⨅ x ∈ P.baseSet, P.subObj H S x := by rfl

/-- Individual piece optimal value $\nu^{(i)} := \nu(\{i\}, [m])$. -/
@[expose]
noncomputable def pieceVal (i : Fin n) : EReal := P.oracleVal {i} Finset.univ

/-- Definitional unfolding of `MSProblem.pieceVal`. -/
theorem pieceVal_def (i : Fin n) : P.pieceVal i = P.oracleVal {i} Finset.univ := by rfl

/-- Full optimal value $F^* := \nu([n], [m]) = \inf_{x \in \mathcal{X}} F(x)$ of `P`. -/
@[expose]
noncomputable def optVal : EReal := P.oracleVal Finset.univ Finset.univ

/-- Definitional unfolding of `MSProblem.optVal`. -/
theorem optVal_def : P.optVal = P.oracleVal Finset.univ Finset.univ := by rfl

/-- Upper-model optimal value $\hat{F}(H) := \inf_{x \in \mathcal{X}} F^{(H, [m])}(x)$. -/
@[expose]
noncomputable def upperBoundVal (H : Finset (Fin n)) : EReal := P.oracleVal H Finset.univ

/-- Definitional unfolding of `MSProblem.upperBoundVal`. -/
theorem upperBoundVal_def (H : Finset (Fin n)) :
    P.upperBoundVal H = P.oracleVal H Finset.univ := by rfl

/-- Lower-model optimal value $\check{F}(S) := \inf_{x \in \mathcal{X}} F^{([n], S)}(x)$. -/
@[expose]
noncomputable def lowerBoundVal (S : Finset (Fin m)) : EReal := P.oracleVal Finset.univ S

/-- Definitional unfolding of `MSProblem.lowerBoundVal`. -/
theorem lowerBoundVal_def (S : Finset (Fin m)) :
    P.lowerBoundVal S = P.oracleVal Finset.univ S := by rfl

/-- Reduction of $\nu(H, S)$ to singleton-piece calls: $\nu(H, S) = \inf_{i \in H} \nu(\{i\}, S)$.
-/
theorem oracleVal_eq_iInf_singleton (H : Finset (Fin n)) (S : Finset (Fin m)) :
    P.oracleVal H S = ⨅ i ∈ H, P.oracleVal {i} S :=
  iInf_extSubObj_eq_iInf_singleton _ _ P.baseSet H S

/-- Rewriting $\nu(H, S)$ as a constrained infimum over $\mathcal{X} \cap \mathcal{D}^{(S)}$. -/
theorem oracleVal_eq_iInf_feasibleSet {H : Finset (Fin n)} (hH : H.Nonempty)
    (S : Finset (Fin m)) :
    P.oracleVal H S =
      ⨅ x ∈ P.feasibleSet S, ((H.inf' hH fun i ↦ P.piece i x : ℝ) : EReal) := by
  rw [oracleVal_def]
  refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · rw [← P.subObj_of_mem_domSet hH S hx.2]; exact iInf₂_le x hx.1
  · by_cases hdom : x ∈ P.domSet S
    · rw [P.subObj_of_mem_domSet hH S hdom]; exact iInf₂_le x ⟨hx, hdom⟩
    · simp [hdom]

/-- Singleton-piece constrained infimum formula $\nu(\{i\}, S) =
\inf_{x \in \mathcal{X} \cap \mathcal{D}^{(S)}} f^{(i)}(x)$. -/
theorem oracleVal_singleton_eq_iInf_feasibleSet (i : Fin n) (S : Finset (Fin m)) :
    P.oracleVal {i} S = ⨅ x ∈ P.feasibleSet S, (P.piece i x : EReal) := by
  simpa using P.oracleVal_eq_iInf_feasibleSet (Finset.singleton_nonempty i) S

/-- Individual piece value formula $\nu^{(i)} = \inf_{x \in \mathcal{X} \cap \mathcal{D}^{([m])}}
f^{(i)}(x)$. -/
theorem pieceVal_eq_iInf_fullFeasible (i : Fin n) :
    P.pieceVal i = ⨅ x ∈ P.fullFeasible, (P.piece i x : EReal) :=
  P.oracleVal_singleton_eq_iInf_feasibleSet i Finset.univ

/-- **Baseline enumeration identity**: $F^* = \inf_{i \in [n]} \nu^{(i)}$. -/
theorem optVal_eq_iInf_pieceVal : P.optVal = ⨅ i : Fin n, P.pieceVal i := by
  simpa [optVal_def, pieceVal_def] using P.oracleVal_eq_iInf_singleton Finset.univ Finset.univ

/-- **Compact constrained formulation**: $F^* = \inf_{x \in \mathcal{X} \cap \mathcal{D}^{([m])}}
\min_{i \in [n]} f^{(i)}(x)$ when $n \ge 1$. -/
theorem optVal_eq_iInf_fullFeasible [NeZero n] :
    P.optVal = ⨅ x ∈ P.fullFeasible, (P.minPiece x : EReal) :=
  P.oracleVal_eq_iInf_feasibleSet Finset.univ_nonempty Finset.univ

/-- Upper-bound decomposition $\hat{F}(H) = \inf_{i \in H} \nu^{(i)}$. -/
theorem upperBoundVal_eq_iInf_pieceVal (H : Finset (Fin n)) :
    P.upperBoundVal H = ⨅ i ∈ H, P.pieceVal i :=
  P.oracleVal_eq_iInf_singleton H Finset.univ

/-- Upper-bound validity $F^* \le \hat{F}(H)$. -/
theorem optVal_le_upperBoundVal (H : Finset (Fin n)) : P.optVal ≤ P.upperBoundVal H :=
  iInf_extFullObj_le_iInf_extSubObj_univ _ _ P.baseSet H

/-- Lower-bound validity $\check{F}(S) \le F^*$. -/
theorem lowerBoundVal_le_optVal (S : Finset (Fin m)) : P.lowerBoundVal S ≤ P.optVal :=
  iInf_extSubObj_univ_le_iInf_extFullObj _ _ P.baseSet S

/-! ### 4. Active Sets and Local Nonexpansiveness -/

/-- The $\rho$-active set $\mathcal{A}_\rho(x) = \{i^* \in [n] \mid f^{(i^*)}(x) \le
\min_{i \in [n]} f^{(i)}(x) + \rho\}$. -/
noncomputable def activeSet [NeZero n] (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ P.piece i x ≤ P.minPiece x + ρ

/-- Exact active set $\mathcal{A}(x) := \mathcal{A}_0(x)$. -/
@[expose]
noncomputable def exactActiveSet [NeZero n] (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin n) :=
  P.activeSet 0 x

/-- Definitional unfolding of `MSProblem.exactActiveSet`. -/
theorem exactActiveSet_def [NeZero n] (x : EuclideanSpace ℝ (Fin d)) :
    P.exactActiveSet x = P.activeSet 0 x := by rfl

/-- Membership characterization for `MSProblem.activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff [NeZero n] {ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    i ∈ P.activeSet ρ x ↔ P.piece i x ≤ P.minPiece x + ρ := by classical simp [activeSet]

/-- Membership characterization for `MSProblem.exactActiveSet`. -/
@[simp, grind =]
theorem mem_exactActiveSet_iff [NeZero n] {x : EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    i ∈ P.exactActiveSet x ↔ P.piece i x = P.minPiece x := by
  rw [exactActiveSet_def, mem_activeSet_iff, add_zero]
  exact ⟨fun h ↦ le_antisymm h (P.minPiece_le_piece i x), fun h ↦ h.le⟩

/-- At every point $x$, $\mathcal{A}(x)$ is nonempty. -/
theorem exactActiveSet_nonempty [NeZero n] (x : EuclideanSpace ℝ (Fin d)) :
    (P.exactActiveSet x).Nonempty :=
  let ⟨i, hi⟩ := P.exists_piece_eq_minPiece x; ⟨i, P.mem_exactActiveSet_iff.mpr hi⟩

/-- Monotonicity of $\mathcal{A}_\rho(x)$ in $\rho$. -/
theorem activeSet_mono [NeZero n] {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (x : EuclideanSpace ℝ (Fin d)) :
    P.activeSet ρ₁ x ⊆ P.activeSet ρ₂ x := fun i hi ↦ by
  rw [mem_activeSet_iff] at hi ⊢; linarith

/-- For $\rho \ge 0$, $\mathcal{A}(x) \subseteq \mathcal{A}_\rho(x)$. -/
theorem exactActiveSet_subset_activeSet [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.exactActiveSet x ⊆ P.activeSet ρ x := P.activeSet_mono hρ x

/-- For $\rho \ge 0$, $\mathcal{A}_\rho(x)$ is nonempty. -/
theorem activeSet_nonempty [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin d)) :
    (P.activeSet ρ x).Nonempty :=
  (P.exactActiveSet_nonempty x).mono (P.exactActiveSet_subset_activeSet hρ x)

/-- Restricting the minimum to $\mathcal{A}_\rho(x)$ ($\rho \ge 0$) preserves `P.minPiece x`. -/
theorem minPiece_eq_inf'_activeSet [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.minPiece x = (P.activeSet ρ x).inf' (P.activeSet_nonempty hρ x) (fun i ↦ P.piece i x) := by
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ P.minPiece_le_piece i x) ?_
  obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty x
  exact (Finset.inf'_le (fun i ↦ P.piece i x)
    (P.exactActiveSet_subset_activeSet hρ x hi₀)).trans_eq (P.mem_exactActiveSet_iff.mp hi₀)

/-- If $\mathcal{A}(x) \cap H = \emptyset$ for $x \in \mathcal{X} \cap \mathcal{D}^{([m])}$, then
the upper model is untight at $x$: $F(x) < F^{(H, [m])}(x)$. -/
theorem obj_lt_subObj_univ_of_disjoint_exactActiveSet [NeZero n] {H : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.fullFeasible)
    (hdisj : Disjoint (P.exactActiveSet x) H) :
    P.obj x < P.subObj H Finset.univ x := by
  have hxDom : x ∈ implicitDomain P.constraint Finset.univ := hx.2
  rw [P.obj_of_mem_fullDom hx.2]
  rcases H.eq_empty_or_nonempty with rfl | hH
  · rw [P.subObj_def, extSubObj_of_mem _ _ ∅ Finset.univ hxDom]
    simp [EReal.coe_lt_top]
  · rw [P.subObj_of_mem_domSet hH Finset.univ hx.2, EReal.coe_lt_coe_iff]
    obtain ⟨i₀, hi₀H, heq⟩ := Finset.exists_mem_eq_inf' hH (fun i ↦ P.piece i x)
    rw [heq]
    have hnot : i₀ ∉ P.exactActiveSet x := Finset.disjoint_right.mp hdisj hi₀H
    exact lt_of_le_of_ne (P.minPiece_le_piece i₀ x) fun h ↦
      hnot (P.mem_exactActiveSet_iff.mpr h.symm)

private lemma continuousOn_finset_inf' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcont : ∀ i ∈ I, ContinuousOn (φ i) S) :
    ContinuousOn (fun x ↦ I.inf' hI fun i ↦ φ i x) S := by
  classical
  induction I using Finset.induction_on with
  | empty => exact absurd rfl hI.ne_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hcont a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a s).inf' (Finset.insert_nonempty a s) fun i ↦ φ i x) =
          fun x ↦ φ a x ⊓ s.inf' hs fun i ↦ φ i x := by
        ext x; exact Finset.inf'_insert hs (fun i ↦ φ i x)
      rw [hfn]
      exact (hcont a (Finset.mem_insert_self a s)).inf
        (ih hs fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))

/-- Continuity of `P.minPiece` on any set where every piece is continuous. -/
theorem continuousOn_minPiece [NeZero n] {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcont : ∀ i, ContinuousOn (P.piece i) S) :
    ContinuousOn P.minPiece S :=
  continuousOn_finset_inf' Finset.univ_nonempty fun i _ ↦ hcont i

/-- **Local nonexpansiveness of active sets**: if every piece is continuous on $\mathcal{X}$ and
$\hat{x} \in \mathcal{X}$, there exists $\alpha > 0$ such that for all
$x \in \mathcal{X} \cap \mathbb{B}_2(\hat{x}; \alpha)$ and all $\rho \ge 0$,
$\mathcal{A}(x) \subseteq \mathcal{A}_\rho(\hat{x})$. -/
theorem exists_ball_exactActiveSet_subset_activeSet [NeZero n]
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet)
    {xHat : EuclideanSpace ℝ (Fin d)} (hxHat : xHat ∈ P.baseSet) :
    ∃ α > 0, ∀ x ∈ P.baseSet ∩ Metric.closedBall xHat α, ∀ ρ ≥ 0,
      P.exactActiveSet x ⊆ P.activeSet ρ xHat := by
  classical
  let complSet : Finset (Fin n) := Finset.univ \ P.exactActiveSet xHat
  rcases complSet.eq_empty_or_nonempty with hcomp_empty | hcomp_ne
  · refine ⟨1, zero_lt_one, fun _ _ ρ hρ i _ ↦ P.exactActiveSet_subset_activeSet hρ xHat ?_⟩
    by_contra hni
    exact Finset.notMem_empty i (hcomp_empty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
  · have hgap : ∀ i ∈ complSet, ∃ r > 0, ∀ x ∈ P.baseSet ∩ Metric.ball xHat r,
        P.minPiece x < P.piece i x := fun i hi ↦ by
      have hlt : 0 < P.piece i xHat - P.minPiece xHat := sub_pos.mpr <|
        lt_of_le_of_ne (P.minPiece_le_piece i xHat) fun h ↦
          (Finset.mem_sdiff.mp hi).2 (P.mem_exactActiveSet_iff.mpr h.symm)
      have hdc : ContinuousWithinAt (fun x ↦ P.piece i x - P.minPiece x) P.baseSet xHat :=
        (hcont i xHat hxHat).sub (P.continuousOn_minPiece hcont xHat hxHat)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hdc (Ioi_mem_nhds hlt))
      exact ⟨r, hr, fun x ⟨hxB, hxr⟩ ↦ sub_pos.mp (hball ⟨hxr, hxB⟩)⟩
    choose r hr_pos hr_lt using fun p : complSet ↦ hgap p.1 p.2
    let p₀ : complSet := ⟨Classical.choose hcomp_ne, Classical.choose_spec hcomp_ne⟩
    let rMin : ℝ := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ r
    have hrMin_pos : 0 < rMin :=
      (Finset.lt_inf'_iff ⟨p₀, Finset.mem_univ p₀⟩).mpr fun p _ ↦ hr_pos p
    refine ⟨rMin / 2, half_pos hrMin_pos, fun x ⟨hxB, hxball⟩ ρ hρ i hi_act ↦ ?_⟩
    refine P.exactActiveSet_subset_activeSet hρ xHat (by_contra fun hni ↦ ?_)
    let p : complSet := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩⟩
    have hle_rp : rMin ≤ r p := Finset.inf'_le r (Finset.mem_univ p)
    have hxb : x ∈ Metric.ball xHat (r p) :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hxball)
        (lt_of_lt_of_le (half_lt_self hrMin_pos) hle_rp)
    exact (hr_lt p x ⟨hxB, hxb⟩).ne (P.mem_exactActiveSet_iff.mp hi_act).symm

/-! ### 5. Feasible Partition, Nonsmoothness, Clarke Subdifferential, and Nonconvexity -/

/-- Canonical active-piece region $\mathcal{R}^{(e)}$ assigning each $x \in \mathcal{X} \cap
\mathcal{D}^{([m])}$ to the smallest index in $\mathcal{A}(x)$. -/
def activeRegion [NeZero n] (e : Fin n) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ P.fullFeasible | (P.exactActiveSet x).min' (P.exactActiveSet_nonempty x) = e}

/-- Definitional unfolding of `MSProblem.activeRegion`. -/
theorem activeRegion_def [NeZero n] (e : Fin n) :
    P.activeRegion e =
      {x ∈ P.fullFeasible | (P.exactActiveSet x).min' (P.exactActiveSet_nonempty x) = e} := by rfl

/-- On `P.activeRegion e`, `P.minPiece x = P.piece e x`. -/
theorem minPiece_eq_piece_of_mem_activeRegion [NeZero n] {e : Fin n}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.activeRegion e) :
    P.minPiece x = P.piece e x :=
  (P.mem_exactActiveSet_iff.mp (hx.2 ▸ Finset.min'_mem _ (P.exactActiveSet_nonempty x))).symm

/-- **Feasible-set piece partition**: the regions `P.activeRegion e` ($e \in [n]$) are pairwise
disjoint, cover `P.fullFeasible`, and realize `P.minPiece` via `P.piece e` on each region. -/
theorem exists_partition_fullFeasible_minPiece_eq [NeZero n] :
    ∃ R : Fin n → Set (EuclideanSpace ℝ (Fin d)),
      (⋃ e : Fin n, R e) = P.fullFeasible ∧ Pairwise (Disjoint on R) ∧
        ∀ (e : Fin n), ∀ x ∈ R e, P.minPiece x = P.piece e x := by
  refine ⟨P.activeRegion, ?_, fun e₁ e₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    hne (hx₁.2.symm.trans hx₂.2), fun _ _ hx ↦ P.minPiece_eq_piece_of_mem_activeRegion hx⟩
  ext x; simp only [Set.mem_iUnion, activeRegion, Set.mem_sep_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

private lemma fderiv_piece_eq_fderiv_minPiece [NeZero n]
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin n} (hi : i ∈ P.exactActiveSet x)
    (hdiff_i : DifferentiableAt ℝ (P.piece i) x) (hdiff_min : DifferentiableAt ℝ P.minPiece x) :
    fderiv ℝ (P.piece i) x = fderiv ℝ P.minPiece x := by
  have hloc : _root_.IsLocalMin (P.piece i - P.minPiece) x :=
    Filter.Eventually.of_forall fun y ↦ by
      simp [Pi.sub_apply, P.mem_exactActiveSet_iff.mp hi, P.minPiece_le_piece i y]
  have h0 := hloc.fderiv_eq_zero
  rwa [fderiv_sub hdiff_i hdiff_min, sub_eq_zero] at h0

/-- If every piece is Fréchet differentiable at $x$ and two active pieces $i_1, i_2 \in
\mathcal{A}(x)$ have $\nabla f^{(i_1)}(x) \neq \nabla f^{(i_2)}(x)$, then $\min_{i \in [n]} f^{(i)}$
is not Fréchet differentiable at $x$. -/
theorem not_differentiableAt_minPiece_of_active_grad_ne [NeZero n]
    {x : EuclideanSpace ℝ (Fin d)} (hdiff : ∀ i, DifferentiableAt ℝ (P.piece i) x)
    {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ P.exactActiveSet x) (hi₂ : i₂ ∈ P.exactActiveSet x)
    (hgrad : gradient (P.piece i₁) x ≠ gradient (P.piece i₂) x) :
    ¬ DifferentiableAt ℝ P.minPiece x := fun hmin_diff ↦
  hgrad <| by simp [gradient, P.fderiv_piece_eq_fderiv_minPiece hi₁ (hdiff i₁) hmin_diff,
    P.fderiv_piece_eq_fderiv_minPiece hi₂ (hdiff i₂) hmin_diff]

/-- If $x \in \mathrm{int}(\mathcal{D}^{([m])})$ has active pieces with distinct gradients, no real
function agreeing with $F$ near $x$ is Fréchet differentiable at $x$. -/
theorem not_differentiableAt_of_eventuallyEq_obj_of_active_grad_ne [NeZero n]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior P.fullDom)
    (hdiff : ∀ i, DifferentiableAt ℝ (P.piece i) x)
    {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ P.exactActiveSet x) (hi₂ : i₂ ∈ P.exactActiveSet x)
    (hgrad : gradient (P.piece i₁) x ≠ gradient (P.piece i₂) x)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : (fun y ↦ (g y : EReal)) =ᶠ[𝓝 x] P.obj) :
    ¬ DifferentiableAt ℝ g x := fun hg_diff ↦ by
  have hloc : g =ᶠ[𝓝 x] P.minPiece := by
    filter_upwards [hg, mem_interior_iff_mem_nhds.mp hx] with y hy hydom
    exact EReal.coe_injective (hy.trans (P.obj_of_mem_fullDom hydom))
  exact P.not_differentiableAt_minPiece_of_active_grad_ne hdiff hi₁ hi₂ hgrad
    (hg_diff.congr_of_eventuallyEq hloc.symm)

private lemma isLocallyLipschitzAt_minPiece_of_contDiffAt [NeZero n]
    {x : EuclideanSpace ℝ (Fin d)} (hc1 : ∀ i, ContDiffAt ℝ 1 (P.piece i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt P.minPiece x := by
  have hlip_neg : ∀ i : Fin n,
      VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ -P.piece i y) x := fun i ↦ by
    obtain ⟨K, U, hU, hl⟩ := (hc1 i).hasStrictFDerivAt_fderiv one_ne_zero |>.exists_lipschitzOnWith
    exact (VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨U, hU, hl⟩).isLocallyLipschitzAt.neg
  have hsup := VariationalAnalysis.isLocallyLipschitzAt_sup' Finset.univ Finset.univ_nonempty
    (φ := fun i y ↦ -P.piece i y) (xBar := x) fun i _ ↦ hlip_neg i
  have heq : P.minPiece = -fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ -P.piece i y := by
    ext y
    simp only [Pi.neg_apply, minPiece]
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · rw [le_neg, Finset.sup'_le_iff]
      intro i _
      linarith [Finset.inf'_le (fun j ↦ P.piece j y) (Finset.mem_univ i)]
    · linarith [Finset.le_sup' (fun j ↦ -P.piece j y) (Finset.mem_univ i)]
  exact heq ▸ hsup.neg

private lemma eventually_differentiableAt_of_contDiffAt_one
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : ContDiffAt ℝ 1 φ x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
  (h.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero

private lemma tendsto_quad_perturbed_slope {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v u : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ φ x) :
    Tendsto (fun k : ℕ ↦
      (φ (x + ((k : ℝ) + 1)⁻¹ • v + (((k : ℝ) + 1)⁻¹) ^ 2 • u) - φ x) / ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 ⟪gradient φ x, v⟫_ℝ) := by
  let sk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hsk_pos : ∀ k, 0 < sk k := fun k ↦ by positivity
  have hsk_tend : Tendsto sk atTop (𝓝 0) := by
    simpa [sk, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let dy : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ sk k • v + (sk k) ^ 2 • u
  have hdy_tend : Tendsto (fun k ↦ x + dy k) atTop (𝓝 x) := by
    have h0 : Tendsto dy atTop (𝓝 0) := by
      simpa [dy] using (hsk_tend.smul_const v).add ((hsk_tend.pow 2).smul_const u)
    simpa using tendsto_const_nhds.add h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (‖v‖ + ‖u‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdy_tend.eventually (hd.hasFDerivAt.isLittleO.bound hδ))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsk_tend
    (min 1 (ε / (2 * (|⟪gradient φ x, u⟫_ℝ| + 1))))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hlit := hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hsk_lt := hN₂ k ((le_max_right N₁ N₂).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_pos (hsk_pos k)] at hsk_lt
  have hsk_le1 : sk k ≤ 1 := (hsk_lt.trans_le (min_le_left _ _)).le
  have hdy_norm : ‖dy k‖ ≤ sk k * (‖v‖ + ‖u‖ + 1) := by
    have h1 : ‖dy k‖ ≤ ‖sk k • v‖ + ‖(sk k) ^ 2 • u‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hsk_pos k).le,
      Real.norm_of_nonneg (sq_nonneg _)] at h1
    have hsq : (sk k) ^ 2 * ‖u‖ ≤ sk k * ‖u‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hsk_pos k).le hsk_le1) (norm_nonneg u)
    have hsk1 : 0 ≤ sk k := (hsk_pos k).le
    linarith
  have hfderiv_dy : fderiv ℝ φ x (dy k) =
      sk k * ⟪gradient φ x, v⟫_ℝ + (sk k) ^ 2 * ⟪gradient φ x, u⟫_ℝ := by
    simp [dy, map_add, map_smul, smul_eq_mul, inner_gradient_left]
  have hrem : |φ (x + dy k) - φ x - fderiv ℝ φ x (dy k)| ≤ δ * ‖dy k‖ := by
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hlit
  rw [Real.dist_eq]
  have hsplit : (φ (x + dy k) - φ x) / sk k - ⟪gradient φ x, v⟫_ℝ =
      (φ (x + dy k) - φ x - fderiv ℝ φ x (dy k)) / sk k + sk k * ⟪gradient φ x, u⟫_ℝ := by
    rw [hfderiv_dy]; field_simp [(hsk_pos k).ne']; ring
  have heq_arg : x + ((k : ℝ) + 1)⁻¹ • v + (((k : ℝ) + 1)⁻¹) ^ 2 • u = x + dy k := by
    simp [dy, sk, add_assoc]
  rw [heq_arg]
  change |(φ (x + dy k) - φ x) / sk k - ⟪gradient φ x, v⟫_ℝ| < ε
  rw [hsplit]
  have hb1 : |(φ (x + dy k) - φ x - fderiv ℝ φ x (dy k)) / sk k| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos (hsk_pos k), div_le_iff₀ (hsk_pos k)]
    calc |φ (x + dy k) - φ x - fderiv ℝ φ x (dy k)|
        ≤ δ * ‖dy k‖ := hrem
      _ ≤ δ * (sk k * (‖v‖ + ‖u‖ + 1)) := mul_le_mul_of_nonneg_left hdy_norm hδ.le
      _ = (ε / 2) * sk k := by dsimp [δ]; field_simp
  have hb2 : |sk k * ⟪gradient φ x, u⟫_ℝ| < ε / 2 := by
    rw [abs_mul, abs_of_pos (hsk_pos k)]
    calc sk k * |⟪gradient φ x, u⟫_ℝ|
        ≤ sk k * (|⟪gradient φ x, u⟫_ℝ| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (hsk_pos k).le
      _ < (ε / (2 * (|⟪gradient φ x, u⟫_ℝ| + 1))) * (|⟪gradient φ x, u⟫_ℝ| + 1) :=
          mul_lt_mul_of_pos_right (hsk_lt.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp
  linarith [abs_add_le ((φ (x + dy k) - φ x - fderiv ℝ φ x (dy k)) / sk k)
    (sk k * ⟪gradient φ x, u⟫_ℝ)]

/-- **Clarke subdifferential of a minimum of smooth pieces**: when every piece $f^{(i)}$ is $C^1$
at $x \in \mathbb{R}^d$,
$\partial_C \bigl(\min_{i \in [n]} f^{(i)}\bigr)(x) =
\mathrm{conv}\{\nabla f^{(i)}(x) \mid i \in \mathcal{A}(x)\}$. -/
theorem clarkeGradSubdiff_minPiece_eq_convexHull [NeZero n]
    {x : EuclideanSpace ℝ (Fin d)} (hc1 : ∀ i, ContDiffAt ℝ 1 (P.piece i) x) :
    VariationalAnalysis.clarkeGradSubdiff P.minPiece x =
      convexHull ℝ ((fun i ↦ gradient (P.piece i) x) '' (P.exactActiveSet x : Set (Fin n))) := by
  classical
  set A := P.exactActiveSet x
  set G : Set (EuclideanSpace ℝ (Fin d)) := (fun i ↦ gradient (P.piece i) x) '' (A : Set (Fin n))
  have hmin_lip := P.isLocallyLipschitzAt_minPiece_of_contDiffAt hc1
  have hev_diff : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, DifferentiableAt ℝ (P.piece i) y :=
    Filter.eventually_all.mpr fun i ↦ eventually_differentiableAt_of_contDiffAt_one (hc1 i)
  have hev_act : ∀ᶠ y in 𝓝 x, P.exactActiveSet y ⊆ A := by
    obtain ⟨U, hU_mem, hU_open, hxU⟩ := mem_nhds_iff.mp hev_diff
    have hmin_cont : ContinuousAt P.minPiece x :=
      (P.continuousOn_minPiece fun i y hy ↦
        (hU_mem hy i).continuousAt.continuousWithinAt).continuousAt (hU_open.mem_nhds hxU)
    have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, i ∉ A → P.minPiece y < P.piece i y :=
      Filter.eventually_all.mpr fun i ↦ by
        by_cases hi : i ∈ A
        · exact Filter.Eventually.of_forall fun _ hni ↦ absurd hi hni
        · have hlt : P.minPiece x < P.piece i x := lt_of_le_of_ne (P.minPiece_le_piece i x)
            fun h ↦ hi (P.mem_exactActiveSet_iff.mpr h.symm)
          exact ((hmin_cont.tendsto.sub (hc1 i).continuousAt.tendsto).eventually
            (Iio_mem_nhds (sub_neg.mpr hlt))).mono fun y hy _ ↦ sub_neg.mp hy
    exact hall.mono fun y hy i hi ↦ by_contra fun hni ↦
      (hy i hni).ne' (P.mem_exactActiveSet_iff.mp hi)
  refine Subset.antisymm ?_ ?_
  · rw [clarkeGradSubdiff_eq_convexHull_bouligandGradSet hmin_lip]
    refine convexHull_min ?_ (convex_convexHull ℝ G)
    rintro g ⟨xk, hxk, hmin_diff, hgrad_lim⟩
    have hG_closed : IsClosed G := (A.finite_toSet.image _).isClosed
    refine subset_convexHull ℝ G (hG_closed.closure_eq ▸ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    have hgrad_cont : ∀ i : Fin n, ContinuousAt (gradient (P.piece i)) x := fun i ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.continuousAt.comp
        ((hc1 i).continuousAt_fderiv one_ne_zero)
    have h3 : ∀ᶠ k in atTop, ∀ i : Fin n,
        dist (gradient (P.piece i) (xk k)) (gradient (P.piece i) x) < ε / 2 :=
      Filter.eventually_all.mpr fun i ↦ ((hgrad_cont i).tendsto.comp hxk).eventually
        (Metric.ball_mem_nhds (gradient (P.piece i) x) (half_pos hε))
    have h4 : ∀ᶠ k in atTop, dist g (gradient P.minPiece (xk k)) < ε / 2 :=
      ((tendsto_iff_dist_tendsto_zero.mp hgrad_lim).eventually
        (Iio_mem_nhds (half_pos hε))).mono fun k hk ↦ by rwa [dist_comm]
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
      ((hxk.eventually hev_act).and ((hxk.eventually hev_diff).and (h3.and h4))).exists
    obtain ⟨i, hi_xk⟩ := P.exactActiveSet_nonempty (xk k)
    have hgrad_eq : gradient (P.piece i) (xk k) = gradient P.minPiece (xk k) := by
      simp [gradient, P.fderiv_piece_eq_fderiv_minPiece hi_xk (hk2 i) (hmin_diff k)]
    refine ⟨gradient (P.piece i) x, ⟨i, hk1 hi_xk, rfl⟩, ?_⟩
    calc dist g (gradient (P.piece i) x)
        ≤ dist g (gradient P.minPiece (xk k)) +
            dist (gradient P.minPiece (xk k)) (gradient (P.piece i) x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hk4 (hgrad_eq ▸ hk3 i)
      _ = ε := add_halves ε
  · set C := VariationalAnalysis.clarkeGradSubdiff P.minPiece x
    refine convexHull_min ?_ (VariationalAnalysis.convex_clarkeGradSubdiff P.minPiece x)
    intro g₀ hg₀G
    by_contra hg₀C
    obtain ⟨Λ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point
      (VariationalAnalysis.convex_clarkeGradSubdiff P.minPiece x)
      (VariationalAnalysis.isClosed_clarkeGradSubdiff P.minPiece x) hg₀C
    let Φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    let v₁ : EuclideanSpace ℝ (Fin d) := -Φ.symm Λ
    have hv₁_inner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, v₁⟫_ℝ = -Λ z := fun z ↦ by
      rw [inner_neg_right, real_inner_comm]
      exact neg_inj.mpr (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d)) (y := Λ) (x := z))
    let GF : Finset (EuclideanSpace ℝ (Fin d)) := A.image (fun i ↦ gradient (P.piece i) x)
    have hg₀GF : g₀ ∈ GF := Finset.mem_coe.mp ((Finset.coe_image : (GF : Set _) = G).symm ▸ hg₀G)
    let m₁ : ℝ := GF.inf' ⟨g₀, hg₀GF⟩ (fun g ↦ ⟪g, v₁⟫_ℝ)
    let G₁ : Finset (EuclideanSpace ℝ (Fin d)) := GF.filter (fun g ↦ ⟪g, v₁⟫_ℝ = m₁)
    have hG₁_ne : G₁.Nonempty :=
      let ⟨g₁, hg₁, heq⟩ := GF.exists_mem_eq_inf' ⟨g₀, hg₀GF⟩ (fun g ↦ ⟪g, v₁⟫_ℝ)
      ⟨g₁, Finset.mem_filter.mpr ⟨hg₁, heq.symm⟩⟩
    obtain ⟨gStar, hgStar_G₁, hgStar_max⟩ := G₁.exists_mem_eq_sup' hG₁_ne (fun g ↦ ‖g‖ ^ 2)
    have hgStar_GF : gStar ∈ GF := (Finset.mem_filter.mp hgStar_G₁).1
    have hgStar_m₁ : ⟪gStar, v₁⟫_ℝ = m₁ := (Finset.mem_filter.mp hgStar_G₁).2
    have hgStar_notC : gStar ∉ C := fun hc ↦ by
      have h1 : m₁ ≤ ⟪g₀, v₁⟫_ℝ := GF.inf'_le (fun g ↦ ⟪g, v₁⟫_ℝ) hg₀GF
      linarith [hlt gStar hc, hv₁_inner gStar, hv₁_inner g₀]
    let GF₂ : Finset (EuclideanSpace ℝ (Fin d)) := GF.filter (fun g ↦ g ∉ G₁)
    have hpos_GF₂ : ∀ g ∈ GF₂, 0 < ⟪g, v₁⟫_ℝ - m₁ := fun g hg ↦ by
      have hgGF := (Finset.mem_filter.mp hg).1
      have hne : ⟪g, v₁⟫_ℝ ≠ m₁ := fun heq ↦
        (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mpr ⟨hgGF, heq⟩)
      exact sub_pos.mpr (lt_of_le_of_ne (GF.inf'_le (fun z ↦ ⟪z, v₁⟫_ℝ) hgGF) hne.symm)
    let M : ℝ := if h₂ : GF₂.Nonempty then
      max 1 (GF₂.sup' h₂ fun g ↦ (|⟪g - gStar, gStar⟫_ℝ| + 1) / (⟪g, v₁⟫_ℝ - m₁)) else 1
    let v : EuclideanSpace ℝ (Fin d) := M • v₁ - gStar
    have hv_sep : ∀ g ∈ GF, g ≠ gStar → ⟪gStar, v⟫_ℝ < ⟪g, v⟫_ℝ := fun g hgGF hne ↦ by
      suffices hpos : 0 < ⟪g - gStar, v⟫_ℝ by rwa [inner_sub_left, sub_pos] at hpos
      have hexp : ⟪g - gStar, v⟫_ℝ = M * (⟪g, v₁⟫_ℝ - m₁) - ⟪g - gStar, gStar⟫_ℝ := by
        rw [show v = M • v₁ - gStar from rfl, inner_sub_right, inner_smul_right, inner_sub_left,
          hgStar_m₁]
      rw [hexp]
      by_cases hg₁ : g ∈ G₁
      · rw [(Finset.mem_filter.mp hg₁).2, sub_self, mul_zero, zero_sub, inner_sub_left]
        have hnorm_le : ‖g‖ ^ 2 ≤ ‖gStar‖ ^ 2 :=
          hgStar_max ▸ G₁.le_sup' (fun z ↦ ‖z‖ ^ 2) hg₁
        have hdist_pos : 0 < ‖g - gStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
        rw [norm_sub_sq_real] at hdist_pos
        rw [real_inner_self_eq_norm_sq gStar]
        linarith
      · have hg₂ : g ∈ GF₂ := Finset.mem_filter.mpr ⟨hgGF, hg₁⟩
        have h₂ : GF₂.Nonempty := ⟨g, hg₂⟩
        have hδ := hpos_GF₂ g hg₂
        have hM_ge : (|⟪g - gStar, gStar⟫_ℝ| + 1) / (⟪g, v₁⟫_ℝ - m₁) ≤ M := by
          dsimp [M]; split_ifs
          exact (GF₂.le_sup' (fun z ↦ (|⟪z - gStar, gStar⟫_ℝ| + 1) / (⟪z, v₁⟫_ℝ - m₁)) hg₂).trans
            (le_max_right 1 _)
        linarith [(div_le_iff₀ hδ).mp hM_ge, le_abs_self ⟪g - gStar, gStar⟫_ℝ]
    obtain ⟨i₀, hi₀A, hi₀_grad⟩ := Finset.mem_image.mp hgStar_GF
    refine hgStar_notC (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mpr
      fun u ↦ ?_)
    obtain ⟨LipK, hLipK⟩ := hmin_lip
    have hd_coe := hLipK.coe_toReal_clarkeDirDeriv u
    rw [← hd_coe, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let sk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let tk : ℕ → ℝ := fun k ↦ (sk k) ^ 2
    let wk : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ x + sk k • v
    let zk : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ wk k + tk k • u
    have hsk_pos : ∀ k, 0 < sk k := fun k ↦ by positivity
    have htk_pos : ∀ k, 0 < tk k := fun k ↦ sq_pos_of_pos (hsk_pos k)
    have hsk_tend : Tendsto sk atTop (𝓝 0) := by
      simpa [sk, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hwk_tend : Tendsto wk atTop (𝓝 x) := by
      simpa [wk] using tendsto_const_nhds.add (hsk_tend.smul_const v)
    have hzk_tend : Tendsto zk atTop (𝓝 x) := by
      simpa [zk] using hwk_tend.add ((hsk_tend.pow 2).smul_const u)
    let AStar : Finset (Fin n) := A.filter (fun i ↦ gradient (P.piece i) x = gStar)
    have hev_AStar : ∀ᶠ k in atTop, P.exactActiveSet (zk k) ⊆ AStar := by
      have hbad : ∀ᶠ k in atTop, ∀ j : Fin n, j ∈ A → gradient (P.piece j) x ≠ gStar →
          P.piece i₀ (zk k) < P.piece j (zk k) :=
        Filter.eventually_all.mpr fun j ↦ by
          by_cases hj : j ∈ A ∧ gradient (P.piece j) x ≠ gStar
          · have hsep_j := hv_sep (gradient (P.piece j) x) (Finset.mem_image_of_mem _ hj.1) hj.2
            have hsl_j := tendsto_quad_perturbed_slope (u := u) (v := v)
              ((hc1 j).differentiableAt one_ne_zero)
            have hsl_i₀ := tendsto_quad_perturbed_slope (u := u) (v := v)
              ((hc1 i₀).differentiableAt one_ne_zero)
            have hval_eq : P.piece j x = P.piece i₀ x :=
              (P.mem_exactActiveSet_iff.mp hj.1).trans (P.mem_exactActiveSet_iff.mp hi₀A).symm
            have hdiff_lim := hsl_j.sub hsl_i₀
            rw [hi₀_grad] at hdiff_lim
            exact (hdiff_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hsep_j))).mono fun k hk _ _ ↦ by
              have hzk_eq : zk k = x + ((k : ℝ) + 1)⁻¹ • v + (((k : ℝ) + 1)⁻¹) ^ 2 • u := by
                simp [zk, wk, tk, sk, add_assoc]
              have hq : 0 < (P.piece j (zk k) - P.piece i₀ (zk k)) / sk k := by
                have hid : (P.piece j (zk k) - P.piece j x) / ((k : ℝ) + 1)⁻¹ -
                    (P.piece i₀ (zk k) - P.piece i₀ x) / ((k : ℝ) + 1)⁻¹ =
                    (P.piece j (zk k) - P.piece i₀ (zk k)) / sk k := by
                  rw [hval_eq]; dsimp [sk]; ring
                exact hid ▸ (hzk_eq.symm ▸ hk)
              exact sub_pos.mp ((div_pos_iff_of_pos_right (hsk_pos k)).mp hq)
          · exact Filter.Eventually.of_forall fun _ hjA hne ↦ absurd ⟨hjA, hne⟩ hj
      exact ((hzk_tend.eventually hev_act).and hbad).mono fun k ⟨hkA, hkbad⟩ j hj_act ↦
        Finset.mem_filter.mpr ⟨hkA hj_act, by_contra fun hne ↦
          (hkbad j (hkA hj_act) hne).not_ge
            ((P.mem_exactActiveSet_iff.mp hj_act).trans_le (P.minPiece_le_piece i₀ (zk k)))⟩
    let δ : ℝ := ε / (‖u‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hev_strict : ∀ᶠ k in atTop, ∀ i ∈ AStar,
        |P.piece i (zk k) - P.piece i (wk k) - ⟪gStar, tk k • u⟫_ℝ| ≤ δ * ‖tk k • u‖ :=
      Filter.eventually_all.mpr fun i ↦ by
        by_cases hi : i ∈ AStar
        · have hstrict_i : HasStrictFDerivAt (P.piece i) (innerSL ℝ gStar) x := by
            have hs := (hc1 i).hasStrictFDerivAt_fderiv one_ne_zero
            have heq : fderiv ℝ (P.piece i) x = innerSL ℝ gStar := by
              ext y; rw [innerSL_apply_apply, ← (Finset.mem_filter.mp hi).2, inner_gradient_left]
            rwa [heq] at hs
          exact ((hzk_tend.prodMk_nhds hwk_tend).eventually (hstrict_i.isLittleO.bound hδ)).mono
            fun k hk _ ↦ by
              have hlin : (innerSL ℝ gStar) (zk k - wk k) = ⟪gStar, tk k • u⟫_ℝ := by
                simp [zk, inner_smul_right]
              simpa [Real.norm_eq_abs, hlin, inner_smul_right,
                show zk k - wk k = tk k • u by simp [zk]] using hk
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hi
    have hev_lb : ∀ᶠ k in atTop,
        (((⟪gStar, u⟫_ℝ - ε : ℝ) : EReal)) ≤
          (((P.minPiece (wk k + tk k • u) - P.minPiece (wk k)) / tk k : ℝ) : EReal) := by
      refine (hev_AStar.and hev_strict).mono fun k ⟨hkA, hkS⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
      obtain ⟨jk, hjk⟩ := P.exactActiveSet_nonempty (zk k)
      have hmin_ge : (P.piece jk (zk k) - P.piece jk (wk k)) / tk k ≤
          (P.minPiece (zk k) - P.minPiece (wk k)) / tk k :=
        div_le_div_of_nonneg_right
          (by linarith [P.mem_exactActiveSet_iff.mp hjk, P.minPiece_le_piece jk (wk k)])
          (htk_pos k).le
      have hb := hkS jk (hkA hjk)
      rw [inner_smul_right, norm_smul, Real.norm_of_nonneg (htk_pos k).le] at hb
      have hdiv : ⟪gStar, u⟫_ℝ - δ * ‖u‖ ≤ (P.piece jk (zk k) - P.piece jk (wk k)) / tk k := by
        rw [le_div_iff₀ (htk_pos k)]; linarith [(abs_le.mp hb).1]
      have hδu : δ * ‖u‖ ≤ ε :=
        calc δ * ‖u‖ ≤ δ * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
          _ = ε := div_mul_cancel₀ ε (by positivity)
      linarith
    have hprod_tend : Tendsto (fun k ↦ (wk k, tk k)) atTop (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
      hwk_tend.prodMk (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [tk] using hsk_tend.pow 2, Filter.Eventually.of_forall htk_pos⟩)
    have hle_limsup : (((⟪gStar, u⟫_ℝ - ε : ℝ) : EReal)) ≤
        VariationalAnalysis.clarkeDirDeriv P.minPiece x u := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      let gSlope : EuclideanSpace ℝ (Fin d) × ℝ → EReal := fun p ↦
        (((P.minPiece (p.1 + p.2 • u) - P.minPiece p.1) / p.2 : ℝ) : EReal)
      have h1 : (((⟪gStar, u⟫_ℝ - ε : ℝ) : EReal)) ≤
          Filter.limsup (fun k ↦ gSlope (wk k, tk k)) atTop := by
        rw [← Filter.limsup_const (f := (atTop : Filter ℕ)) (((⟪gStar, u⟫_ℝ - ε : ℝ) : EReal)),
          Filter.limsup_eq, Filter.limsup_eq]
        exact sInf_le_sInf fun _ hb ↦ (hev_lb.and hb).mono fun _ ⟨ha, hb'⟩ ↦ ha.trans hb'
      have h2 : Filter.limsup (fun k ↦ gSlope (wk k, tk k)) atTop ≤
          Filter.limsup gSlope (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
        rw [Filter.limsup_eq, Filter.limsup_eq]
        exact sInf_le_sInf fun _ ha ↦ hprod_tend.eventually ha
      exact h1.trans h2
    rw [← hd_coe, EReal.coe_le_coe_iff] at hle_limsup
    linarith

/-- Union of $\nu$-sublevel sets $\mathcal{S}_{I, \nu} = \bigcup_{i \in I}
\{x \in \mathbb{R}^d \mid f^{(i)}(x) \le \nu\}$. -/
def pieceSublevel (I : Finset (Fin n)) (ν : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i ∈ I, {x | P.piece i x ≤ ν}

/-- Definitional unfolding of `MSProblem.pieceSublevel`. -/
theorem pieceSublevel_def (I : Finset (Fin n)) (ν : ℝ) :
    P.pieceSublevel I ν = ⋃ i ∈ I, {x | P.piece i x ≤ ν} := by rfl

/-- Membership characterization for `MSProblem.pieceSublevel`. -/
@[simp, grind =]
theorem mem_pieceSublevel_iff {I : Finset (Fin n)} {ν : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.pieceSublevel I ν ↔ ∃ i ∈ I, P.piece i x ≤ ν := by simp [pieceSublevel]

/-- When $I$ is nonempty, $\mathcal{S}_{I, \nu}$ is the $\nu$-sublevel set of
$\min_{i \in I} f^{(i)}$. -/
theorem mem_pieceSublevel_iff_inf'_le {I : Finset (Fin n)} (hI : I.Nonempty) {ν : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.pieceSublevel I ν ↔ (I.inf' hI fun i ↦ P.piece i x) ≤ ν := by
  rw [mem_pieceSublevel_iff]
  refine ⟨fun ⟨i, hi, hle⟩ ↦ (Finset.inf'_le (fun j ↦ P.piece j x) hi).trans hle, fun hle ↦ ?_⟩
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hI (fun j ↦ P.piece j x)
  exact ⟨i, hi, heq ▸ hle⟩

/-- Full-index specialization: $x \in \mathcal{S}_{[n], \nu} \iff \min_{i \in [n]} f^{(i)}(x) \le
\nu$. -/
theorem mem_pieceSublevel_univ_iff [NeZero n] {ν : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.pieceSublevel Finset.univ ν ↔ P.minPiece x ≤ ν :=
  P.mem_pieceSublevel_iff_inf'_le Finset.univ_nonempty

/-- If $\mathcal{S}_{[n], \nu}$ is not convex for some $\nu \in \mathbb{R}$, then
$\min_{i \in [n]} f^{(i)}$ is not convex on $\mathbb{R}^d$. -/
theorem not_convexOn_minPiece_of_not_convex_pieceSublevel [NeZero n] {ν : ℝ}
    (hnc : ¬ Convex ℝ (P.pieceSublevel Finset.univ ν)) :
    ¬ ConvexOn ℝ Set.univ P.minPiece := fun hcvx ↦ hnc <| by
  have heq : P.pieceSublevel Finset.univ ν = {x ∈ Set.univ | P.minPiece x ≤ ν} := by
    ext x; simp [P.mem_pieceSublevel_univ_iff]
  exact heq ▸ hcvx.convex_le ν

/-- Geometric segment certificate of nonconvexity: if $x_\star \in \mathcal{S}_{\{\tilde{i}\}, \nu}$
and $x_\times \in \mathcal{S}_{[n] \setminus \{\tilde{i}\}, \nu}$ satisfy
$[x_\star, x_\times] \not\subseteq \mathcal{S}_{[n], \nu}$, then $\mathcal{S}_{[n], \nu}$ and
$\min_{i \in [n]} f^{(i)}$ are nonconvex. -/
theorem not_convex_pieceSublevel_of_not_segment_subset [NeZero n] {ν : ℝ} {iTilde : Fin n}
    {xStar xTimes : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ P.pieceSublevel {iTilde} ν)
    (hxTimes : xTimes ∈ P.pieceSublevel (Finset.univ.erase iTilde) ν)
    (hseg : ¬ segment ℝ xStar xTimes ⊆ P.pieceSublevel Finset.univ ν) :
    ¬ Convex ℝ (P.pieceSublevel Finset.univ ν) ∧ ¬ ConvexOn ℝ Set.univ P.minPiece := by
  have hnc : ¬ Convex ℝ (P.pieceSublevel Finset.univ ν) := fun hcvx ↦ hseg <|
    hcvx.segment_subset
      (by obtain ⟨i, _, hi⟩ := P.mem_pieceSublevel_iff.mp hxStar
          exact P.mem_pieceSublevel_iff.mpr ⟨i, Finset.mem_univ i, hi⟩)
      (by obtain ⟨i, _, hi⟩ := P.mem_pieceSublevel_iff.mp hxTimes
          exact P.mem_pieceSublevel_iff.mpr ⟨i, Finset.mem_univ i, hi⟩)
  exact ⟨hnc, P.not_convexOn_minPiece_of_not_convex_pieceSublevel hnc⟩

end MSProblem

end Papers.arxiv_2412_04625
