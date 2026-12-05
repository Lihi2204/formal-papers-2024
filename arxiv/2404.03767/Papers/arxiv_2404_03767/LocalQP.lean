module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.FourierMotzkin
public import Papers.arxiv_2404_03767.Formulation

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local QP Validation, Local QP Solution Graphs, and Local QPN Node Construction

Formalizes Section 5.1 (`comp.tex:21-151`) of Forrest Laine, *Mathematical Program Networks*
(`arXiv:2404.03767v2`), under standard Lean axioms:

- **Algorithm 1**: active constraints, KKT certificates, squared dual
  stationarity residual, and exact subvector optimality equivalence.
- **Algorithm 2**: strongly/weakly active partitions, primal-dual
  polyhedra and Fourier–Motzkin primal projections, local polyhedral unions, unconditional
  `𝒫(I_p)` local completeness, LICQ local completeness, and planar non-LICQ counterexamples.
- **Algorithm 3**: local piece intersections, local soundness and
  completeness, closure-based piece filtering, and a 2-node QPN bare-intersection counterexample.

## Main declarations

- `Papers.arxiv_2404_03767.QuadraticProgram.activeConstraints`,
  `Papers.arxiv_2404_03767.QuadraticProgram.IsKKTMultiplier`,
  `Papers.arxiv_2404_03767.QuadraticProgram.dualResidualSq`,
  `Papers.arxiv_2404_03767.QuadraticProgram.mem_subvectorSolGraph_iff_exists_isKKTMultiplier`.
- `Papers.arxiv_2404_03767.QuadraticProgram.stronglyActiveConstraints`,
  `Papers.arxiv_2404_03767.QuadraticProgram.weaklyActiveConstraints`,
  `Papers.arxiv_2404_03767.QuadraticProgram.primalDualPiece`,
  `Papers.arxiv_2404_03767.QuadraticProgram.primalPiece`,
  `Papers.arxiv_2404_03767.QuadraticProgram.localQPSolGraph`,
  `Papers.arxiv_2404_03767.QuadraticProgram.activeSubsetsQPSolGraph`,
  `Papers.arxiv_2404_03767.QuadraticProgram.HasDecisionLICQ`,
  `Papers.arxiv_2404_03767.QuadraticProgram.exists_ball_inter_activeSubsetsQPSolGraph_eq`,
  `Papers.arxiv_2404_03767.nonLICQCounterexampleQP`,
  `Papers.arxiv_2404_03767.omittedLinearCostQP`.
- `Papers.arxiv_2404_03767.qpnBarePieceInter`, `Papers.arxiv_2404_03767.qpnFeasiblePieceInter`,
  `Papers.arxiv_2404_03767.MPN.exists_ball_inter_qpnFeasiblePieceInter_eq_of_closure`,
  `Papers.arxiv_2404_03767.MPN.exists_ball_inter_qpnFeasiblePieceInter_eq_of_isClosed`,
  `Papers.arxiv_2404_03767.localClosurePieceIndices`,
  `Papers.arxiv_2404_03767.exists_ball_inter_iUnion_eq_biUnion_mem_closure`,
  `Papers.arxiv_2404_03767.bareInterCounterexampleMPN`.

## Source correspondence

- `comp.tex:21-49, 89`: `QuadraticProgram.activeConstraints`,
  `QuadraticProgram.IsKKTMultiplier`, `QuadraticProgram.dualResidualSq`,
  `QuadraticProgram.mem_subvectorSolGraph_iff_exists_isKKTMultiplier`.
- `comp.tex:51-87, 91-93`: `QuadraticProgram.stronglyActiveConstraints`,
  `QuadraticProgram.weaklyActiveConstraints`, `QuadraticProgram.primalDualPiece`,
  `QuadraticProgram.primalPiece`, `QuadraticProgram.localQPSolGraph`,
  `QuadraticProgram.activeSubsetsQPSolGraph`, `QuadraticProgram.HasDecisionLICQ`,
  `QuadraticProgram.exists_ball_inter_localQPSolGraph_eq_of_hasDecisionLICQ`.
- `comp.tex:121-151`: `qpnBarePieceInter`, `qpnFeasiblePieceInter`,
  `MPN.exists_ball_inter_qpnFeasiblePieceInter_eq_of_closure`,
  `MPN.exists_ball_inter_qpnFeasiblePieceInter_eq_of_isClosed`, `localClosurePieceIndices`,
  `exists_ball_inter_iUnion_eq_biUnion_mem_closure`.

## Formalization Notes

- Algorithm 2 (`comp.tex:70, 74`): line 70 prints
  $I_a = I_{\mathrm{strong}} \cap \hat{I}$ instead of $I_{\mathrm{strong}} \cup \hat{I}$
  (`zero_notMem_biUnion_inter_nonLICQCounterexampleQP`), line 74 omits $+\mathbf{q}_J$
  (`sol_notMem_omittedLinearCostPiece`), and single-certificate local completeness requires
  `HasDecisionLICQ` (`ball_inter_localQPSolGraph_ne_nonLICQCounterexampleQP`), whereas
  `activeSubsetsQPSolGraph` is unconditionally locally complete.
- Algorithm 3 (`comp.tex:146`): forming $\bigcap_l Z^{i,l}$ without
  intersecting with $U = C^i \cap \bigcap_{(i,j)\in E} S^j$ as in Corollary 4.6 admits
  infeasible points outside $\bigcup_l C^l$
  (`ball_inter_qpnBarePieceInter_ne_nodeSolGraphStep`).
-/

public section

namespace Papers.arxiv_2404_03767

open Set
open scoped RealInnerProductSpace

namespace QuadraticProgram

section CheckQP

variable {n m : ℕ}

/-- Active inequality constraint index set `I_p(x) := {i ∈ [m] | (A x + b)_i = 0}`. -/
noncomputable def activeConstraints (P : QuadraticProgram n m)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ P.A.mulVec x.ofLp i + P.b i = 0

@[simp, grind =] theorem mem_activeConstraints_iff {P : QuadraticProgram n m}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ P.activeConstraints x ↔ P.A.mulVec x.ofLp i + P.b i = 0 := by
  classical simp [activeConstraints]

/-- Every feasible point strictly satisfies all inactive affine inequality constraints. -/
theorem constraint_pos_of_notMem_activeConstraints {P : QuadraticProgram n m}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.feasibleSet) {i : Fin m}
    (hi : i ∉ P.activeConstraints x) : 0 < P.A.mulVec x.ofLp i + P.b i :=
  lt_of_le_of_ne (P.mem_feasibleSet_iff.mp hx i) (Ne.symm (by simpa using hi))

private lemma continuous_constraint (P : QuadraticProgram n m) (i : Fin m) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ P.A.mulVec x.ofLp i + P.b i :=
  (((EuclideanSpace.proj i).comp (Matrix.toEuclideanLin P.A).toContinuousLinearMap).continuous).add
    continuous_const

/-- Active constraints are upper-semicontinuous around any reference vector `xStar`. -/
theorem exists_ball_activeConstraints_subset (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ ε > 0, ∀ x ∈ Metric.ball xStar ε, P.activeConstraints x ⊆ P.activeConstraints xStar := by
  classical
  have hall : ∀ᶠ x in nhds xStar, ∀ i : Fin m,
      i ∉ P.activeConstraints xStar → P.A.mulVec x.ofLp i + P.b i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ by
      by_cases hi : i ∉ P.activeConstraints xStar
      · exact Filter.eventually_of_mem
          ((isOpen_ne.preimage (P.continuous_constraint i)).mem_nhds (by simpa using hi))
          fun _ h _ ↦ h
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hi
  exact Metric.eventually_nhds_iff_ball.mp (hall.mono fun x hx i hi_x ↦ by
    by_contra hi_s; exact hx i hi_s (P.mem_activeConstraints_iff.mp hi_x))

/-- Dual KKT optimality certificate `λ ∈ ℝ^m` for `x` with respect to `P.decisionIndices`. -/
def IsKKTMultiplier (P : QuadraticProgram n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : Prop :=
  x ∈ P.feasibleSet ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
    (∀ i : Fin m, i ∉ P.activeConstraints x → lam i = 0) ∧
    ∀ j ∈ P.decisionIndices, P.Q.mulVec x.ofLp j + P.q j = (P.A.transpose.mulVec lam) j

theorem isKKTMultiplier_def (P : QuadraticProgram n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : P.IsKKTMultiplier x lam = (x ∈ P.feasibleSet ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, i ∉ P.activeConstraints x → lam i = 0) ∧ ∀ j ∈ P.decisionIndices,
        P.Q.mulVec x.ofLp j + P.q j = (P.A.transpose.mulVec lam) j) := by rfl

@[simp, grind =] theorem isKKTMultiplier_iff {P : QuadraticProgram n m}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} :
    P.IsKKTMultiplier x lam ↔ x ∈ P.feasibleSet ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, i ∉ P.activeConstraints x → lam i = 0) ∧ ∀ j ∈ P.decisionIndices,
        P.Q.mulVec x.ofLp j + P.q j = (P.A.transpose.mulVec lam) j := by rfl

/-- Squared Euclidean stationarity residual `‖(Aᵀ λ)_J - (Q x + q)_J‖²`. -/
def dualResidualSq (P : QuadraticProgram n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : ℝ :=
  ∑ j ∈ P.decisionIndices, ((P.A.transpose.mulVec lam) j - (P.Q.mulVec x.ofLp j + P.q j)) ^ 2

theorem dualResidualSq_def (P : QuadraticProgram n m) : P.dualResidualSq = fun x lam ↦
    ∑ j ∈ P.decisionIndices,
      ((P.A.transpose.mulVec lam) j - (P.Q.mulVec x.ofLp j + P.q j)) ^ 2 := by rfl

@[simp, grind =] theorem dualResidualSq_apply (P : QuadraticProgram n m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) : P.dualResidualSq x lam =
    ∑ j ∈ P.decisionIndices,
      ((P.A.transpose.mulVec lam) j - (P.Q.mulVec x.ofLp j + P.q j)) ^ 2 := by rfl

theorem dualResidualSq_nonneg (P : QuadraticProgram n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : 0 ≤ P.dualResidualSq x lam := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem dualResidualSq_eq_zero_iff {P : QuadraticProgram n m} {x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} : P.dualResidualSq x lam = 0 ↔
      ∀ j ∈ P.decisionIndices, P.Q.mulVec x.ofLp j + P.q j = (P.A.transpose.mulVec lam) j := by
  rw [dualResidualSq_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero, eq_comm]

theorem isMinOn_dualResidualSq_of_eq_zero {P : QuadraticProgram n m}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} (hzero : P.dualResidualSq x lam = 0)
    (S : Set (Fin m → ℝ)) : IsMinOn (P.dualResidualSq x) S lam :=
  isMinOn_iff.mpr fun μ _ ↦ hzero ▸ P.dualResidualSq_nonneg x μ

/-- A nonnegative active-supported minimizer `lamStar` of `P.dualResidualSq x` certifies existence
of a KKT multiplier iff `x ∈ P.feasibleSet` and `P.dualResidualSq x lamStar = 0`. -/
theorem exists_isKKTMultiplier_iff_of_isMinOn_dualResidualSq {P : QuadraticProgram n m}
    {x : EuclideanSpace ℝ (Fin n)} {lamStar : Fin m → ℝ}
    (hsupp : (∀ i, 0 ≤ lamStar i) ∧ ∀ i, i ∉ P.activeConstraints x → lamStar i = 0)
    (hmin : IsMinOn (P.dualResidualSq x)
      {μ : Fin m → ℝ | (∀ i, 0 ≤ μ i) ∧ ∀ i, i ∉ P.activeConstraints x → μ i = 0} lamStar) :
    (∃ lam : Fin m → ℝ, P.IsKKTMultiplier x lam) ↔
      x ∈ P.feasibleSet ∧ P.dualResidualSq x lamStar = 0 := by
  refine ⟨fun ⟨lam, hx, hnonneg, hcompl, hstat⟩ ↦ ⟨hx, le_antisymm ?_
    (P.dualResidualSq_nonneg x lamStar)⟩, fun ⟨hx, hzero⟩ ↦
      ⟨lamStar, hx, hsupp.1, hsupp.2, P.dualResidualSq_eq_zero_iff.mp hzero⟩⟩
  have hle := isMinOn_iff.mp hmin lam ⟨hnonneg, hcompl⟩
  rwa [P.dualResidualSq_eq_zero_iff.mpr hstat] at hle

private lemma inner_toEuclideanLin_symm {P : QuadraticProgram n m} (hQ : P.Q.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanLin P.Q y⟫ = ⟪y, Matrix.toEuclideanLin P.Q x⟫ := by
  change ⟪x, WithLp.toLp 2 (P.Q.mulVec y.ofLp)⟫ = ⟪y, WithLp.toLp 2 (P.Q.mulVec x.ofLp)⟫
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hQ.apply i j]; ring

private lemma cost_add_sub_cost {P : QuadraticProgram n m} (hQ : P.Q.IsSymm)
    (x d : EuclideanSpace ℝ (Fin n)) : P.cost (x + d) - P.cost x =
      (∑ j : Fin n, (P.Q.mulVec x.ofLp j + P.q j) * d j) +
        (1 / 2 : ℝ) * ⟪d, Matrix.toEuclideanLin P.Q d⟫ := by
  simp only [cost_apply, map_add, inner_add_left, inner_add_right]
  have hsymm := inner_toEuclideanLin_symm hQ x d
  have hlin : ⟪d, Matrix.toEuclideanLin P.Q x⟫ + ⟪P.q, d⟫ =
      ∑ j : Fin n, (P.Q.mulVec x.ofLp j + P.q j) * d j := by
    change ⟪d, WithLp.toLp 2 (P.Q.mulVec x.ofLp)⟫ + ⟪P.q, d⟫ = _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma quadForm_nonneg_of_convexOn {P : QuadraticProgram n m}
    (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    {d : EuclideanSpace ℝ (Fin n)} (hd : ∀ j ∉ P.decisionIndices, d j = 0) :
    0 ≤ (1 / 2 : ℝ) * ⟪d, Matrix.toEuclideanLin P.Q d⟫ := by
  have hrec : ∀ v : EuclideanSpace ℝ (Fin n), (∀ j ∉ P.decisionIndices, v j = 0) →
      recombineByIndices P.decisionIndices v 0 = v := fun v hv ↦ by
    ext j; by_cases hj : j ∈ P.decisionIndices <;> simp [hj, hv]
  have hmid := (hconv 0).2 (mem_univ d) (mem_univ (-d))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  dsimp only at hmid
  have hzero : (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • (-d) = 0 := by simp [smul_neg]
  rw [hzero, recombineByIndices_self, hrec d hd, hrec (-d) fun j hj ↦ by simp [hd j hj]] at hmid
  simp only [cost_apply, map_zero, inner_zero_right, mul_zero, add_zero, map_neg,
    inner_neg_left, inner_neg_right, neg_neg, smul_eq_mul] at hmid
  linarith

/-- Necessary and sufficient KKT characterization of the QP subvector solution graph. -/
theorem mem_subvectorSolGraph_iff_exists_isKKTMultiplier {P : QuadraticProgram n m}
    (hQ : P.Q.IsSymm) (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ subvectorSolGraph P.cost P.feasibleSet P.decisionIndices ↔
      ∃ lam : Fin m → ℝ, P.IsKKTMultiplier x lam := by
  classical
  rw [mem_subvectorSolGraph_iff]; constructor
  · rintro ⟨hx, ε, hε, hmin⟩
    let embed : (P.decisionIndices → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦
      WithLp.toLp 2 fun j ↦ if hj : j ∈ P.decisionIndices then u ⟨j, hj⟩ else 0
    let f : P.activeConstraints x → StrongDual ℝ (P.decisionIndices → ℝ) := fun i ↦
      ∑ j : P.decisionIndices, P.A i.1 j.1 • ContinuousLinearMap.proj j
    let g : StrongDual ℝ (P.decisionIndices → ℝ) :=
      ∑ j : P.decisionIndices, (P.Q.mulVec x.ofLp j.1 + P.q j.1) • ContinuousLinearMap.proj j
    have hsum_J : ∀ (w : Fin n → ℝ) (u : P.decisionIndices → ℝ),
        (∑ j : P.decisionIndices, w j.1 * u j) = ∑ j : Fin n, w j * (embed u) j := fun w u ↦ by
      change _ = ∑ j : Fin n, w j * (if hj : j ∈ P.decisionIndices then u ⟨j, hj⟩ else 0)
      rw [← Finset.sum_subset (Finset.subset_univ P.decisionIndices) (fun j _ hj ↦ by simp [hj]),
        ← P.decisionIndices.sum_coe_sort]
      exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
    have hf_apply : ∀ (i : P.activeConstraints x) (u), f i u = P.A.mulVec (embed u).ofLp i.1 :=
      fun i u ↦ by
        simp only [f, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct]; exact hsum_J (P.A i.1) u
    have hg_apply : ∀ u, g u = ∑ j : Fin n, (P.Q.mulVec x.ofLp j + P.q j) * (embed u) j :=
      fun u ↦ by
        simp only [g, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact hsum_J (fun j ↦ P.Q.mulVec x.ofLp j + P.q j) u
    have hfarkas : ∀ u : P.decisionIndices → ℝ, (∀ i, 0 ≤ f i u) → 0 ≤ g u := by
      intro u hu; by_contra hgu_neg; push Not at hgu_neg
      let d := embed u
      have hrec : ∀ t : ℝ, recombineByIndices P.decisionIndices (x + t • d) x = x + t • d := by
        intro t; ext j; by_cases hj : j ∈ P.decisionIndices
        · simp [hj, d, embed]
        · have hdj : d j = 0 := by simp [d, embed, hj]
          simp [recombineByIndices_apply, hj, hdj]
      have hnorm_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ‖t • d‖ < ε :=
        nhdsWithin_le_nhds ((isOpen_lt (continuous_id.smul continuous_const).norm
          continuous_const).mem_nhds (by simpa using hε))
      have hfeas_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), x + t • d ∈ P.feasibleSet := by
        simp only [mem_feasibleSet_iff]; refine Filter.eventually_all.mpr fun i ↦ ?_
        by_cases hi : i ∈ P.activeConstraints x
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
          have hmul : P.A.mulVec (x + t • d).ofLp i + P.b i =
              (P.A.mulVec x.ofLp i + P.b i) + t * P.A.mulVec d.ofLp i := by
            simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hmul, P.mem_activeConstraints_iff.mp hi, zero_add, ← hf_apply ⟨i, hi⟩ u]
          exact mul_nonneg ht.le (hu ⟨i, hi⟩)
        · have hcont : Continuous fun t : ℝ ↦ P.A.mulVec (x + t • d).ofLp i + P.b i :=
            (P.continuous_constraint i).comp
              (continuous_const.add (continuous_id.smul continuous_const))
          exact Filter.eventually_of_mem (nhdsWithin_le_nhds ((isOpen_lt continuous_const
            hcont).mem_nhds (by simpa using P.constraint_pos_of_notMem_activeConstraints hx hi)))
            fun _ ht ↦ ht.le
      have hcost_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), P.cost (x + t • d) < P.cost x := by
        let qd : ℝ := (1 / 2 : ℝ) * ⟪d, Matrix.toEuclideanLin P.Q d⟫
        have hev0 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), g u + t * qd < 0 :=
          nhdsWithin_le_nhds ((isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
            continuous_const).mem_nhds (by simpa using hgu_neg))
        refine (hev0.and self_mem_nhdsWithin).mono fun t ⟨ht_neg, ht_pos⟩ ↦ ?_
        have hexp := cost_add_sub_cost hQ x (t • d)
        have hlin_t : (∑ j : Fin n, (P.Q.mulVec x.ofLp j + P.q j) * (t • d) j) = t * g u := by
          rw [hg_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]; ring
        have hquad_t : (1 / 2 : ℝ) * ⟪t • d, Matrix.toEuclideanLin P.Q (t • d)⟫ = t * (t * qd) := by
          simp only [qd, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hlin_t, hquad_t] at hexp; linarith [mul_neg_of_pos_of_neg ht_pos ht_neg]
      obtain ⟨t, ht_norm, ht_feas, ht_lt⟩ := (hnorm_ev.and (hfeas_ev.and hcost_ev)).exists
      have hle := hmin (x + t • d) (by simpa [hrec t] using ht_norm)
        (by simpa [hrec t] using ht_feas)
      rw [hrec t] at hle; linarith
    obtain ⟨c, hc_nonneg, hc_eq⟩ :=
      Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hfarkas
    let lam : Fin m → ℝ := fun i ↦ if hi : i ∈ P.activeConstraints x then c ⟨i, hi⟩ else 0
    refine ⟨lam, P.isKKTMultiplier_iff.mpr ⟨hx, fun i ↦ ?_,
      fun i hi ↦ by simp only [lam, hi, ↓reduceDIte], fun j hj ↦ ?_⟩⟩
    · dsimp only [lam]; split_ifs with hi
      · exact hc_nonneg _
      · exact le_rfl
    · have heval := ContinuousLinearMap.ext_iff.mp hc_eq
        (Pi.single (M := fun _ : P.decisionIndices ↦ ℝ) ⟨j, hj⟩ 1)
      have hrhs : g (Pi.single ⟨j, hj⟩ 1) = P.Q.mulVec x.ofLp j + P.q j := by
        simp [g, Pi.single_apply]
      have hlhs : (∑ k : P.activeConstraints x, c k • f k) (Pi.single ⟨j, hj⟩ 1) =
          (P.A.transpose.mulVec lam) j := by
        simp only [sum_apply, smul_apply, smul_eq_mul, f, ContinuousLinearMap.proj_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ (P.activeConstraints x))
          (fun i _ hi ↦ by simp only [lam, hi, ↓reduceDIte, mul_zero]),
          ← (P.activeConstraints x).sum_coe_sort]
        exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp only [lam, hi, ↓reduceDIte, mul_comm]
      linarith
  · rintro ⟨lam, hkkt⟩
    rcases P.isKKTMultiplier_iff.mp hkkt with ⟨hx, hnonneg, hcompl, hstat⟩
    refine ⟨hx, 1, zero_lt_one, fun y _ hy_feas ↦ ?_⟩
    let y' := recombineByIndices P.decisionIndices y x
    let d := y' - x
    have hy' : y' = x + d := by simp [d]
    have hd_out : ∀ j ∉ P.decisionIndices, d j = 0 := fun j hj ↦ by simp [d, y', hj]
    have hexp := cost_add_sub_cost hQ x d; rw [← hy'] at hexp
    have hquad := quadForm_nonneg_of_convexOn hconv hd_out
    have hlin : ∑ j : Fin n, (P.Q.mulVec x.ofLp j + P.q j) * d j =
        ∑ i : Fin m, lam i * (P.A.mulVec d.ofLp i) := by
      rw [← Finset.sum_subset (Finset.subset_univ P.decisionIndices)
        (fun j _ hj ↦ by simp [hd_out j hj]),
        Finset.sum_congr rfl (fun j hj ↦ by rw [hstat j hj]),
        Finset.sum_subset (Finset.subset_univ P.decisionIndices)
          (fun j _ hj ↦ by simp [hd_out j hj])]
      trans ∑ j : Fin n, ∑ i : Fin m, lam i * (P.A i j * d j)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hlin_nonneg : 0 ≤ ∑ i : Fin m, lam i * (P.A.mulVec d.ofLp i) :=
      Finset.sum_nonneg fun i _ ↦ by
        by_cases hi : i ∈ P.activeConstraints x
        · have hact := P.mem_activeConstraints_iff.mp hi
          have hfeas_i := P.mem_feasibleSet_iff.mp hy_feas i
          have hadd : P.A.mulVec y'.ofLp i + P.b i =
              (P.A.mulVec x.ofLp i + P.b i) + P.A.mulVec d.ofLp i := by
            rw [hy']; simp only [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]; ring
          exact mul_nonneg (hnonneg i) (by linarith)
        · simp [hcompl i hi]
    linarith

end CheckQP

/-! ### Local polyhedral solution graph of a subvector QP -/

section LocalQPSolGraph

variable {n m : ℕ}

/-- Strongly active inequality constraints `I_strong := {i ∈ I_p(x*) | λ*_i ≠ 0}`. -/
noncomputable def stronglyActiveConstraints (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) : Finset (Fin m) := by
  classical exact (P.activeConstraints xStar).filter fun i ↦ lamStar i ≠ 0

@[simp, grind =] theorem mem_stronglyActiveConstraints_iff {P : QuadraticProgram n m}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : Fin m → ℝ} {i : Fin m} :
    i ∈ P.stronglyActiveConstraints xStar lamStar ↔
      i ∈ P.activeConstraints xStar ∧ lamStar i ≠ 0 := by
  classical simp [stronglyActiveConstraints]

/-- Weakly active inequality constraints `I_weak := {i ∈ I_p(x*) | λ*_i = 0}`. -/
noncomputable def weaklyActiveConstraints (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) : Finset (Fin m) := by
  classical exact (P.activeConstraints xStar).filter fun i ↦ lamStar i = 0

@[simp, grind =] theorem mem_weaklyActiveConstraints_iff {P : QuadraticProgram n m}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : Fin m → ℝ} {i : Fin m} :
    i ∈ P.weaklyActiveConstraints xStar lamStar ↔
      i ∈ P.activeConstraints xStar ∧ lamStar i = 0 := by
  classical simp [weaklyActiveConstraints]

theorem stronglyActiveConstraints_union_weaklyActiveConstraints (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) :
    P.stronglyActiveConstraints xStar lamStar ∪ P.weaklyActiveConstraints xStar lamStar =
      P.activeConstraints xStar := by
  ext i; simp only [Finset.mem_union, mem_stronglyActiveConstraints_iff,
    mem_weaklyActiveConstraints_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
    if h0 : lamStar i = 0 then Or.inr ⟨hi, h0⟩ else Or.inl ⟨hi, h0⟩⟩

/-- Joint primal-dual KKT polyhedron `H(I_a) ⊆ ℝ^n × ℝ^m` for active-set assignment `Ia ⊆ [m]`. -/
def primalDualPiece (P : QuadraticProgram n m) (Ia : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)) :=
  {p | (∀ j ∈ P.decisionIndices, P.Q.mulVec p.1.ofLp j + P.q j = (P.A.transpose.mulVec p.2) j) ∧
    (∀ i ∈ Ia, P.A.mulVec p.1.ofLp i + P.b i = 0) ∧
    (∀ i : Fin m, i ∉ Ia → 0 ≤ P.A.mulVec p.1.ofLp i + P.b i) ∧
    (∀ i ∈ Ia, 0 ≤ p.2 i) ∧ (∀ i : Fin m, i ∉ Ia → p.2 i = 0)}

theorem primalDualPiece_def (P : QuadraticProgram n m) (Ia : Finset (Fin m)) :
    P.primalDualPiece Ia = {p | (∀ j ∈ P.decisionIndices,
      P.Q.mulVec p.1.ofLp j + P.q j = (P.A.transpose.mulVec p.2) j) ∧
      (∀ i ∈ Ia, P.A.mulVec p.1.ofLp i + P.b i = 0) ∧
      (∀ i : Fin m, i ∉ Ia → 0 ≤ P.A.mulVec p.1.ofLp i + P.b i) ∧
      (∀ i ∈ Ia, 0 ≤ p.2 i) ∧ (∀ i : Fin m, i ∉ Ia → p.2 i = 0)} := by rfl

@[simp, grind =] theorem mem_primalDualPiece_iff {P : QuadraticProgram n m} {Ia : Finset (Fin m)}
    {p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)} : p ∈ P.primalDualPiece Ia ↔
      (∀ j ∈ P.decisionIndices, P.Q.mulVec p.1.ofLp j + P.q j = (P.A.transpose.mulVec p.2) j) ∧
        (∀ i ∈ Ia, P.A.mulVec p.1.ofLp i + P.b i = 0) ∧
        (∀ i : Fin m, i ∉ Ia → 0 ≤ P.A.mulVec p.1.ofLp i + P.b i) ∧
        (∀ i ∈ Ia, 0 ≤ p.2 i) ∧ (∀ i : Fin m, i ∉ Ia → p.2 i = 0) := by rfl

/-- Primal KKT polyhedron `H_x(I_a) := π_1(H(I_a)) ⊆ ℝ^n` obtained by projecting out `λ`. -/
def primalPiece (P : QuadraticProgram n m) (Ia : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) := Prod.fst '' P.primalDualPiece Ia

theorem primalPiece_def (P : QuadraticProgram n m) (Ia : Finset (Fin m)) :
    P.primalPiece Ia = Prod.fst '' P.primalDualPiece Ia := by rfl

@[simp, grind =] theorem mem_primalPiece_iff {P : QuadraticProgram n m} {Ia : Finset (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalPiece Ia ↔ ∃ lam : Fin m → ℝ, (x, lam) ∈ P.primalDualPiece Ia := by
  simp [primalPiece]

theorem isKKTMultiplier_of_mem_primalDualPiece {P : QuadraticProgram n m} {Ia : Finset (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} (hp : (x, lam) ∈ P.primalDualPiece Ia) :
    P.IsKKTMultiplier x lam := by
  rcases hp with ⟨hstat, heq, hineq, hlam_pos, hlam_zero⟩
  refine P.isKKTMultiplier_iff.mpr ⟨P.mem_feasibleSet_iff.mpr fun i ↦ ?_, fun i ↦ ?_,
    fun i hi ↦ hlam_zero i fun hi_Ia ↦ hi (P.mem_activeConstraints_iff.mpr (heq i hi_Ia)), hstat⟩
  · by_cases hi : i ∈ Ia
    · linarith [heq i hi]
    · exact hineq i hi
  · by_cases hi : i ∈ Ia
    · exact hlam_pos i hi
    · linarith [hlam_zero i hi]

theorem mem_primalDualPiece_activeConstraints_iff {P : QuadraticProgram n m}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} :
    (x, lam) ∈ P.primalDualPiece (P.activeConstraints x) ↔ P.IsKKTMultiplier x lam :=
  ⟨isKKTMultiplier_of_mem_primalDualPiece, fun hkkt ↦
    let ⟨hx, hnonneg, hcompl, hstat⟩ := P.isKKTMultiplier_iff.mp hkkt
    ⟨hstat, fun _ hi ↦ P.mem_activeConstraints_iff.mp hi,
      fun i _ ↦ P.mem_feasibleSet_iff.mp hx i, fun i _ ↦ hnonneg i, hcompl⟩⟩

private lemma isConvexPolyhedron_setOf_linear_le {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] (L : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {p : E | ∀ i, L i p + c i ≤ 0} :=
  TauCeti.isConvexPolyhedron_setOf_forall fun i ↦
    (L i).toContinuousAffineMap + ContinuousAffineMap.const ℝ E (c i)

private lemma isConvexPolyhedron_setOf_linear_eq {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] (L : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {p : E | ∀ i, L i p + c i = 0} := by
  convert (isConvexPolyhedron_setOf_linear_le L c).inter
    (isConvexPolyhedron_setOf_linear_le (fun i ↦ -L i) (fun i ↦ -c i)) using 1
  ext p; simp only [Set.mem_ofPred_eq, mem_inter_iff, neg_apply, ← forall_and]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- Joint primal-dual KKT region `P.primalDualPiece Ia` is a closed convex polyhedron. -/
theorem isConvexPolyhedron_primalDualPiece (P : QuadraticProgram n m) (Ia : Finset (Fin m)) :
    TauCeti.IsConvexPolyhedron (P.primalDualPiece Ia) := by
  let E := EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)
  let xCoord : Fin n → E →L[ℝ] ℝ := fun j ↦
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (Fin m → ℝ))
  let lCoord : Fin m → E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (Fin m → ℝ))
  let statL : Fin n → E →L[ℝ] ℝ := fun j ↦
    ∑ k : Fin n, P.Q j k • xCoord k - ∑ i : Fin m, P.A i j • lCoord i
  let conL : Fin m → E →L[ℝ] ℝ := fun i ↦ ∑ k : Fin n, P.A i k • xCoord k
  have hstat : ∀ (j : Fin n) (p : E),
      statL j p = P.Q.mulVec p.1.ofLp j - (P.A.transpose.mulVec p.2) j :=
    fun _ _ ↦ by simp [statL, xCoord, lCoord, Matrix.mulVec, dotProduct]; rfl
  have hcon : ∀ (i : Fin m) (p : E), conL i p = P.A.mulVec p.1.ofLp i :=
    fun _ _ ↦ by simp [conL, xCoord, Matrix.mulVec, dotProduct]; rfl
  have hl : ∀ (i : Fin m) (p : E), lCoord i p = p.2 i := fun _ _ ↦ rfl
  convert (isConvexPolyhedron_setOf_linear_eq (fun j : P.decisionIndices ↦ statL j.1)
    (fun j ↦ P.q j.1)).inter ((isConvexPolyhedron_setOf_linear_eq (fun i : Ia ↦ conL i.1)
    (fun i ↦ P.b i.1)).inter ((isConvexPolyhedron_setOf_linear_le
    (fun i : {i : Fin m // i ∉ Ia} ↦ -conL i.1) (fun i ↦ -P.b i.1)).inter
    ((isConvexPolyhedron_setOf_linear_le (fun i : Ia ↦ -lCoord i.1) (fun _ ↦ 0)).inter
    (isConvexPolyhedron_setOf_linear_eq (fun i : {i : Fin m // i ∉ Ia} ↦ lCoord i.1)
      (fun _ ↦ 0))))) using 1
  ext p; simp only [mem_primalDualPiece_iff, mem_inter_iff, Subtype.forall, neg_apply, hstat,
    hcon, hl, add_zero, neg_nonpos]
  exact and_congr (forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (and_congr_right fun _ ↦ and_congr (forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩) Iff.rfl)

/-- Projected primal KKT region `P.primalPiece Ia` is a closed convex polyhedron. -/
theorem isConvexPolyhedron_primalPiece (P : QuadraticProgram n m) (Ia : Finset (Fin m)) :
    TauCeti.IsConvexPolyhedron (P.primalPiece Ia) :=
  Convex.isConvexPolyhedron_fst_image_pi (P.isConvexPolyhedron_primalDualPiece Ia)

/-- Local QP solution graph union `⋃_{Î ⊆ I_weak(x*, λ*)} H_x(I_strong(x*, λ*) ∪ Î)`. -/
noncomputable def localQPSolGraph (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Ihat ∈ (P.weaklyActiveConstraints xStar lamStar).powerset,
    P.primalPiece (P.stronglyActiveConstraints xStar lamStar ∪ Ihat)

theorem localQPSolGraph_def (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) : P.localQPSolGraph xStar lamStar =
      ⋃ Ihat ∈ (P.weaklyActiveConstraints xStar lamStar).powerset,
        P.primalPiece (P.stronglyActiveConstraints xStar lamStar ∪ Ihat) := by rfl

@[simp, grind =] theorem mem_localQPSolGraph_iff {P : QuadraticProgram n m}
    {xStar x : EuclideanSpace ℝ (Fin n)} {lamStar : Fin m → ℝ} :
    x ∈ P.localQPSolGraph xStar lamStar ↔ ∃ Ihat ⊆ P.weaklyActiveConstraints xStar lamStar,
      x ∈ P.primalPiece (P.stronglyActiveConstraints xStar lamStar ∪ Ihat) := by
  simp [localQPSolGraph]

/-- Full active-subset local QP solution graph `⋃_{I_a ⊆ I_p(x*)} H_x(I_a)`. -/
noncomputable def activeSubsetsQPSolGraph (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Ia ∈ (P.activeConstraints xStar).powerset, P.primalPiece Ia

theorem activeSubsetsQPSolGraph_def (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) : P.activeSubsetsQPSolGraph xStar =
      ⋃ Ia ∈ (P.activeConstraints xStar).powerset, P.primalPiece Ia := by rfl

@[simp, grind =] theorem mem_activeSubsetsQPSolGraph_iff {P : QuadraticProgram n m}
    {xStar x : EuclideanSpace ℝ (Fin n)} : x ∈ P.activeSubsetsQPSolGraph xStar ↔
      ∃ Ia ⊆ P.activeConstraints xStar, x ∈ P.primalPiece Ia := by simp [activeSubsetsQPSolGraph]

/-- Decision-subvector LICQ at `xStar`: active rows of `A` restricted to columns in
`P.decisionIndices` are linearly independent over `ℝ`. -/
def HasDecisionLICQ (P : QuadraticProgram n m) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (fun (i : P.activeConstraints xStar) (j : P.decisionIndices) ↦ P.A i.1 j.1)

theorem hasDecisionLICQ_def (P : QuadraticProgram n m) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasDecisionLICQ xStar = LinearIndependent ℝ
      (fun (i : P.activeConstraints xStar) (j : P.decisionIndices) ↦ P.A i.1 j.1) := by rfl

@[simp, grind =] theorem hasDecisionLICQ_iff {P : QuadraticProgram n m}
    {xStar : EuclideanSpace ℝ (Fin n)} : P.HasDecisionLICQ xStar ↔ LinearIndependent ℝ
      (fun (i : P.activeConstraints xStar) (j : P.decisionIndices) ↦ P.A i.1 j.1) := by rfl

theorem isPolyhedralUnion_localQPSolGraph (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) :
    Convex.IsPolyhedralUnion (P.localQPSolGraph xStar lamStar) := by
  convert Convex.isPolyhedralUnion_iUnion _ (fun Ihat :
      (P.weaklyActiveConstraints xStar lamStar).powerset ↦
    Convex.IsMixedPolyhedron.of_isConvexPolyhedron
      (P.isConvexPolyhedron_primalPiece (P.stronglyActiveConstraints xStar lamStar ∪ Ihat.1)))
    using 1
  ext x; simp [localQPSolGraph]

theorem isPolyhedralUnion_activeSubsetsQPSolGraph (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    Convex.IsPolyhedralUnion (P.activeSubsetsQPSolGraph xStar) := by
  convert Convex.isPolyhedralUnion_iUnion _ (fun Ia : (P.activeConstraints xStar).powerset ↦
    Convex.IsMixedPolyhedron.of_isConvexPolyhedron (P.isConvexPolyhedron_primalPiece Ia.1)) using 1
  ext x; simp [activeSubsetsQPSolGraph]

theorem localQPSolGraph_subset_activeSubsetsQPSolGraph (P : QuadraticProgram n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) :
    P.localQPSolGraph xStar lamStar ⊆ P.activeSubsetsQPSolGraph xStar := fun _ hx ↦
  let ⟨_, hIhat, hxP⟩ := P.mem_localQPSolGraph_iff.mp hx
  P.mem_activeSubsetsQPSolGraph_iff.mpr ⟨_, Finset.union_subset
    (fun _ hi ↦ (P.mem_stronglyActiveConstraints_iff.mp hi).1)
    (fun _ hi ↦ (P.mem_weaklyActiveConstraints_iff.mp (hIhat hi)).1), hxP⟩

theorem activeSubsetsQPSolGraph_subset_subvectorSolGraph {P : QuadraticProgram n m}
    (hQ : P.Q.IsSymm) (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.activeSubsetsQPSolGraph xStar ⊆
      subvectorSolGraph P.cost P.feasibleSet P.decisionIndices := fun _ hx ↦
  let ⟨_, _, hxP⟩ := P.mem_activeSubsetsQPSolGraph_iff.mp hx
  let ⟨lam, hmem⟩ := P.mem_primalPiece_iff.mp hxP
  (P.mem_subvectorSolGraph_iff_exists_isKKTMultiplier hQ hconv).mpr
    ⟨lam, isKKTMultiplier_of_mem_primalDualPiece hmem⟩

theorem localQPSolGraph_subset_subvectorSolGraph {P : QuadraticProgram n m}
    (hQ : P.Q.IsSymm) (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) :
    P.localQPSolGraph xStar lamStar ⊆ subvectorSolGraph P.cost P.feasibleSet P.decisionIndices :=
  (P.localQPSolGraph_subset_activeSubsetsQPSolGraph xStar lamStar).trans
    (P.activeSubsetsQPSolGraph_subset_subvectorSolGraph hQ hconv xStar)

theorem mem_localQPSolGraph_self {P : QuadraticProgram n m}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : Fin m → ℝ}
    (hkkt : P.IsKKTMultiplier xStar lamStar) : xStar ∈ P.localQPSolGraph xStar lamStar := by
  refine P.mem_localQPSolGraph_iff.mpr ⟨P.weaklyActiveConstraints xStar lamStar, Subset.rfl, ?_⟩
  rw [P.stronglyActiveConstraints_union_weaklyActiveConstraints]
  exact P.mem_primalPiece_iff.mpr ⟨lamStar, P.mem_primalDualPiece_activeConstraints_iff.mpr hkkt⟩

/-- Unconditional local completeness of `P.activeSubsetsQPSolGraph xStar`. -/
theorem exists_ball_inter_activeSubsetsQPSolGraph_eq {P : QuadraticProgram n m}
    (hQ : P.Q.IsSymm) (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ ε > 0, Metric.ball xStar ε ∩ P.activeSubsetsQPSolGraph xStar =
      Metric.ball xStar ε ∩ subvectorSolGraph P.cost P.feasibleSet P.decisionIndices := by
  obtain ⟨ε, hε, hsub⟩ := P.exists_ball_activeConstraints_subset xStar
  refine ⟨ε, hε, Subset.antisymm
    (inter_subset_inter_right _ (P.activeSubsetsQPSolGraph_subset_subvectorSolGraph hQ hconv _))
    fun x ⟨hx_ball, hx_sol⟩ ↦ ?_⟩
  obtain ⟨lam, hkkt⟩ := (P.mem_subvectorSolGraph_iff_exists_isKKTMultiplier hQ hconv).mp hx_sol
  exact ⟨hx_ball, P.mem_activeSubsetsQPSolGraph_iff.mpr ⟨P.activeConstraints x, hsub x hx_ball,
    P.mem_primalPiece_iff.mpr ⟨lam, P.mem_primalDualPiece_activeConstraints_iff.mpr hkkt⟩⟩⟩

/-- Local completeness of `P.localQPSolGraph xStar lamStar` under `P.HasDecisionLICQ xStar`. -/
theorem exists_ball_inter_localQPSolGraph_eq_of_hasDecisionLICQ {P : QuadraticProgram n m}
    (hQ : P.Q.IsSymm) (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : Fin m → ℝ}
    (hkkt : P.IsKKTMultiplier xStar lamStar) (hlicq : P.HasDecisionLICQ xStar) :
    ∃ ε > 0, Metric.ball xStar ε ∩ P.localQPSolGraph xStar lamStar =
      Metric.ball xStar ε ∩ subvectorSolGraph P.cost P.feasibleSet P.decisionIndices := by
  classical
  let Ip := P.activeConstraints xStar
  let J := P.decisionIndices
  let T : (Ip → ℝ) →ₗ[ℝ] (J → ℝ) := Fintype.linearCombination ℝ fun (i : Ip) (j : J) ↦ P.A i.1 j.1
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun c hc ↦ funext fun i ↦ Fintype.linearIndependent_iff.mp hlicq c
      (by simpa [T, Fintype.linearCombination_apply] using hc) i)
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT_inj)
  let rhs : EuclideanSpace ℝ (Fin n) → (J → ℝ) := fun x j ↦ P.Q.mulVec x.ofLp j.1 + P.q j.1
  have hL_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ L (rhs x) :=
    L.continuous_of_finiteDimensional.comp (continuous_pi fun j ↦
      (((EuclideanSpace.proj j.1).comp
        (Matrix.toEuclideanLin P.Q).toContinuousLinearMap).continuous).add continuous_const)
  have hcoord : ∀ {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}, P.activeConstraints x ⊆ Ip →
      P.IsKKTMultiplier x lam → (fun i : Ip ↦ lam i.1) = L (rhs x) := fun {x lam} hsub_x hkkt_x ↦ by
    rcases P.isKKTMultiplier_iff.mp hkkt_x with ⟨_, _, hcompl_x, hstat_x⟩
    have hTc : T (fun i : Ip ↦ lam i.1) = rhs x := by
      ext j; simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, rhs]
      rw [hstat_x j.1 j.2, Ip.sum_coe_sort (fun i ↦ lam i * P.A i j.1)]
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ Ip) (fun i _ hi_not_Ip ↦ by
        simp [hcompl_x i fun hi_act ↦ hi_not_Ip (hsub_x hi_act)])]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    calc (fun i : Ip ↦ lam i.1) = (L.comp T) (fun i : Ip ↦ lam i.1) := by rw [hL]; rfl
      _ = L (rhs x) := by simp [hTc]
  have hstar_coord := hcoord Subset.rfl hkkt
  obtain ⟨ε₁, hε₁, hsub₁⟩ := P.exists_ball_activeConstraints_subset xStar
  have hev_pos : ∀ᶠ x in nhds xStar,
      ∀ i : Ip, i.1 ∈ P.stronglyActiveConstraints xStar lamStar → 0 < L (rhs x) i :=
    Filter.eventually_all.mpr fun i ↦ by
      by_cases hstr : i.1 ∈ P.stronglyActiveConstraints xStar lamStar
      · have hpos_star : 0 < L (rhs xStar) i := by
          rw [← congr_fun hstar_coord i]
          exact lt_of_le_of_ne ((P.isKKTMultiplier_iff.mp hkkt).2.1 i.1)
            (Ne.symm (P.mem_stronglyActiveConstraints_iff.mp hstr).2)
        exact Filter.eventually_of_mem
          ((isOpen_lt continuous_const ((continuous_apply i).comp hL_cont)).mem_nhds hpos_star)
          fun _ hx _ ↦ hx
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hstr
  obtain ⟨ε₂, hε₂, hpos₂⟩ := Metric.eventually_nhds_iff_ball.mp hev_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, Subset.antisymm
    (inter_subset_inter_right _ (P.localQPSolGraph_subset_subvectorSolGraph hQ hconv _ _))
    fun x ⟨hx_ball, hx_sol⟩ ↦ ?_⟩
  obtain ⟨lam, hkkt_x⟩ := (P.mem_subvectorSolGraph_iff_exists_isKKTMultiplier hQ hconv).mp hx_sol
  have hsub_x := hsub₁ x (Metric.ball_subset_ball (min_le_left _ _) hx_ball)
  have hlam_eq := hcoord hsub_x hkkt_x
  have hstrong_sub : P.stronglyActiveConstraints xStar lamStar ⊆ P.activeConstraints x := by
    intro i hi_str
    have hi_Ip : i ∈ Ip := (P.mem_stronglyActiveConstraints_iff.mp hi_str).1
    have hpos_i : 0 < lam i := by
      have h := hpos₂ x (Metric.ball_subset_ball (min_le_right _ _) hx_ball) ⟨i, hi_Ip⟩ hi_str
      rwa [← congr_fun hlam_eq ⟨i, hi_Ip⟩] at h
    by_contra hi_not; linarith [(P.isKKTMultiplier_iff.mp hkkt_x).2.2.1 i hi_not]
  let Ihat := P.activeConstraints x ∩ P.weaklyActiveConstraints xStar lamStar
  have hunion : P.stronglyActiveConstraints xStar lamStar ∪ Ihat = P.activeConstraints x := by
    refine Finset.Subset.antisymm
      (Finset.union_subset hstrong_sub Finset.inter_subset_left) fun k hk ↦ ?_
    have hk_Ip : k ∈ P.stronglyActiveConstraints xStar lamStar ∪
        P.weaklyActiveConstraints xStar lamStar := by
      rw [P.stronglyActiveConstraints_union_weaklyActiveConstraints]; exact hsub_x hk
    exact (Finset.mem_union.mp hk_Ip).elim (Finset.mem_union_left _) fun hk_w ↦
      Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hk, hk_w⟩)
  refine ⟨hx_ball, P.mem_localQPSolGraph_iff.mpr ⟨Ihat, Finset.inter_subset_right, ?_⟩⟩
  rw [hunion]
  exact P.mem_primalPiece_iff.mpr ⟨lam, P.mem_primalDualPiece_activeConstraints_iff.mpr hkkt_x⟩

end LocalQPSolGraph

end QuadraticProgram

/-! ### Counterexamples for non-LICQ and Degenerate Active-Set Pieces -/

section QPAlgorithmCounterexamples

/-- Planar subvector QP witnessing local incompleteness of `QuadraticProgram.localQPSolGraph` when
`HasDecisionLICQ` fails: `J = {0}`, cost `(1 / 2) * (x 0)^2 + x 0`, constraints `x 0 ≥ 0` and
`x 0 - x 1 ≥ 0`. -/
def nonLICQCounterexampleQP : QuadraticProgram 2 2 where
  Q := Matrix.of ![![1, 0], ![0, 0]]
  q := WithLp.toLp 2 ![1, 0]
  A := Matrix.of ![![1, 0], ![1, -1]]
  b := ![0, 0]
  decisionIndices := {0}

/-- Symmetric dual certificate `λ* = (1 / 2, 1 / 2)` for `nonLICQCounterexampleQP` at `x* = 0`. -/
noncomputable def nonLICQCounterexampleMultiplier : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]

theorem isSymm_nonLICQCounterexampleQP : nonLICQCounterexampleQP.Q.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma cost_nonLICQCounterexampleQP (x : EuclideanSpace ℝ (Fin 2)) :
    nonLICQCounterexampleQP.cost x = (1 / 2 : ℝ) * (x 0) ^ 2 + x 0 := by
  simp only [QuadraticProgram.cost_apply, nonLICQCounterexampleQP]
  change (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).mulVec x.ofLp)⟫ +
    ⟪WithLp.toLp 2 ![(1 : ℝ), 0], x⟫ = _
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

theorem convexOn_nonLICQCounterexampleQP (xStar : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      nonLICQCounterexampleQP.cost
        (recombineByIndices nonLICQCounterexampleQP.decisionIndices x xStar)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change nonLICQCounterexampleQP.cost (recombineByIndices {0} (a • x + b • y) xStar) ≤
    a • nonLICQCounterexampleQP.cost (recombineByIndices {0} x xStar) +
      b • nonLICQCounterexampleQP.cost (recombineByIndices {0} y xStar)
  simp only [cost_nonLICQCounterexampleQP, recombineByIndices_apply, Finset.mem_singleton,
    ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 0 - y.ofLp 0))]

theorem isKKTMultiplier_zero_nonLICQCounterexampleQP :
    nonLICQCounterexampleQP.IsKKTMultiplier 0 nonLICQCounterexampleMultiplier := by
  rw [QuadraticProgram.isKKTMultiplier_iff, QuadraticProgram.mem_feasibleSet_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp [nonLICQCounterexampleQP, Matrix.mulVec, dotProduct],
    fun i ↦ by fin_cases i <;> norm_num [nonLICQCounterexampleMultiplier],
    fun i hi ↦ False.elim (hi (by fin_cases i <;>
      simp [nonLICQCounterexampleQP, Matrix.mulVec, dotProduct])), fun j hj ↦ ?_⟩
  rw [Finset.mem_singleton.mp hj]
  simp [nonLICQCounterexampleQP, nonLICQCounterexampleMultiplier, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]; norm_num

theorem not_hasDecisionLICQ_zero_nonLICQCounterexampleQP :
    ¬ nonLICQCounterexampleQP.HasDecisionLICQ 0 := by
  rw [QuadraticProgram.hasDecisionLICQ_iff]; intro hlicq
  have h0 : (0 : Fin 2) ∈ nonLICQCounterexampleQP.activeConstraints 0 := by
    simp [nonLICQCounterexampleQP, Matrix.mulVec, dotProduct]
  have h1 : (1 : Fin 2) ∈ nonLICQCounterexampleQP.activeConstraints 0 := by
    simp [nonLICQCounterexampleQP, Matrix.mulVec, dotProduct]
  let f := fun (i : nonLICQCounterexampleQP.activeConstraints 0)
    (j : nonLICQCounterexampleQP.decisionIndices) ↦ nonLICQCounterexampleQP.A i.1 j.1
  have heq : f ⟨0, h0⟩ = f ⟨1, h1⟩ := by
    ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
  have hidx := congr_arg Subtype.val (hlicq.injective heq); norm_num at hidx

theorem localQPSolGraph_zero_nonLICQCounterexampleQP :
    nonLICQCounterexampleQP.localQPSolGraph 0 nonLICQCounterexampleMultiplier = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    (nonLICQCounterexampleQP.mem_localQPSolGraph_self
      isKKTMultiplier_zero_nonLICQCounterexampleQP))
  intro x hx
  obtain ⟨_, _, hxP⟩ := nonLICQCounterexampleQP.mem_localQPSolGraph_iff.mp hx
  obtain ⟨_, hp⟩ := nonLICQCounterexampleQP.mem_primalPiece_iff.mp hxP
  have heq := (nonLICQCounterexampleQP.mem_primalDualPiece_iff.mp hp).2.1
  have hx0 := heq 0 (Finset.mem_union_left _ (by
    simp [nonLICQCounterexampleQP, nonLICQCounterexampleMultiplier, Matrix.mulVec, dotProduct]))
  have hx1 := heq 1 (Finset.mem_union_left _ (by
    simp [nonLICQCounterexampleQP, nonLICQCounterexampleMultiplier, Matrix.mulVec, dotProduct]))
  simp [nonLICQCounterexampleQP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx0 hx1
  ext j; fin_cases j
  · change x.ofLp 0 = 0; linarith
  · change x.ofLp 1 = 0; linarith

theorem ball_inter_localQPSolGraph_ne_nonLICQCounterexampleQP :
    ∀ ε > 0, Metric.ball 0 ε ∩
        nonLICQCounterexampleQP.localQPSolGraph 0 nonLICQCounterexampleMultiplier ≠
      Metric.ball 0 ε ∩ subvectorSolGraph nonLICQCounterexampleQP.cost
        nonLICQCounterexampleQP.feasibleSet nonLICQCounterexampleQP.decisionIndices := by
  intro ε hε heq
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (-(ε / 2))
  have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hε)]; linarith
  have hy_sol : y ∈ subvectorSolGraph nonLICQCounterexampleQP.cost
      nonLICQCounterexampleQP.feasibleSet nonLICQCounterexampleQP.decisionIndices := by
    rw [nonLICQCounterexampleQP.mem_subvectorSolGraph_iff_exists_isKKTMultiplier
      isSymm_nonLICQCounterexampleQP convexOn_nonLICQCounterexampleQP]
    refine ⟨![1, 0], nonLICQCounterexampleQP.isKKTMultiplier_iff.mpr
      ⟨nonLICQCounterexampleQP.mem_feasibleSet_iff.mpr fun i ↦ ?_,
        fun i ↦ by fin_cases i <;> norm_num, fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
    · fin_cases i
      · simp [y, nonLICQCounterexampleQP, Matrix.mulVec, dotProduct]
      · simp [y, nonLICQCounterexampleQP, Matrix.mulVec, dotProduct]; linarith
    · fin_cases i
      · exact False.elim (hi (by simp [y, nonLICQCounterexampleQP, Matrix.mulVec, dotProduct]))
      · rfl
    · rw [Finset.mem_singleton.mp hj]
      simp [y, nonLICQCounterexampleQP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hy_lhs : y ∈ Metric.ball 0 ε ∩
      nonLICQCounterexampleQP.localQPSolGraph 0 nonLICQCounterexampleMultiplier :=
    heq ▸ ⟨hy_ball, hy_sol⟩
  rw [localQPSolGraph_zero_nonLICQCounterexampleQP, mem_inter_iff, mem_singleton_iff] at hy_lhs
  have hy1 : y 1 = 0 := by rw [hy_lhs.2]; rfl
  simp [y] at hy1; linarith

/-- Intersecting rather than uniting `stronglyActiveConstraints` with `Ihat` excludes `x* = 0`. -/
theorem zero_notMem_biUnion_inter_nonLICQCounterexampleQP :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      ⋃ Ihat ∈ (nonLICQCounterexampleQP.weaklyActiveConstraints
          0 nonLICQCounterexampleMultiplier).powerset,
        nonLICQCounterexampleQP.primalPiece
          (nonLICQCounterexampleQP.stronglyActiveConstraints 0 nonLICQCounterexampleMultiplier ∩
            Ihat) := by
  classical
  simp only [mem_iUnion, Finset.mem_powerset, QuadraticProgram.mem_primalPiece_iff,
    QuadraticProgram.mem_primalDualPiece_iff]
  rintro ⟨Ihat, hIhat, lam, hstat, _, _, _, hlam_zero⟩
  have hweak : nonLICQCounterexampleQP.weaklyActiveConstraints
      0 nonLICQCounterexampleMultiplier = ∅ := by
    ext i; fin_cases i <;> simp [nonLICQCounterexampleMultiplier]
  rw [hweak, Finset.subset_empty] at hIhat; subst hIhat
  simp only [Finset.inter_empty, Finset.notMem_empty, not_false_eq_true, forall_const] at hlam_zero
  have h0 := hstat 0 (by simp [nonLICQCounterexampleQP])
  simp [nonLICQCounterexampleQP, Matrix.mulVec, dotProduct, hlam_zero] at h0

/-- 1D convex QP `min_{x_0 ≥ 0} (1 / 2) * x_0^2 - x_0` with unique optimum `x* = (1)` witnessing
that omitting the linear cost term `+ q_J` from stationarity excludes the true optimum. -/
def omittedLinearCostQP : QuadraticProgram 1 1 where
  Q := Matrix.of ![![1]]
  q := WithLp.toLp 2 ![-1]
  A := Matrix.of ![![1]]
  b := ![0]
  decisionIndices := {0}

theorem sol_notMem_omittedLinearCostPiece :
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    xStar ∈ subvectorSolGraph omittedLinearCostQP.cost
        omittedLinearCostQP.feasibleSet omittedLinearCostQP.decisionIndices ∧
      ∀ Ia : Finset (Fin 1), ∀ lam : Fin 1 → ℝ,
        ¬ ((∀ j ∈ omittedLinearCostQP.decisionIndices, omittedLinearCostQP.Q.mulVec xStar.ofLp j =
              (omittedLinearCostQP.A.transpose.mulVec lam) j) ∧
            (∀ i ∈ Ia, omittedLinearCostQP.A.mulVec xStar.ofLp i + omittedLinearCostQP.b i = 0) ∧
            (∀ i : Fin 1, i ∉ Ia →
              0 ≤ omittedLinearCostQP.A.mulVec xStar.ofLp i + omittedLinearCostQP.b i) ∧
            (∀ i ∈ Ia, 0 ≤ lam i) ∧ (∀ i : Fin 1, i ∉ Ia → lam i = 0)) := by
  intro xStar; refine ⟨?_, fun Ia lam ⟨hstat, heq, _, _, hlam_zero⟩ ↦ ?_⟩
  · rw [mem_subvectorSolGraph_iff, omittedLinearCostQP.mem_feasibleSet_iff]
    refine ⟨fun i ↦ by fin_cases i; simp [xStar, omittedLinearCostQP, Matrix.mulVec, dotProduct],
      1, zero_lt_one, fun x _ _ ↦ ?_⟩
    simp only [QuadraticProgram.cost_apply, omittedLinearCostQP, xStar]
    change (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ![(1 : ℝ)],
        WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ)]]).mulVec (WithLp.toLp 2 ![(1 : ℝ)]).ofLp)⟫ +
      ⟪WithLp.toLp 2 ![(-1 : ℝ)], WithLp.toLp 2 ![(1 : ℝ)]⟫ ≤
      (1 / 2 : ℝ) * ⟪recombineByIndices {0} x (WithLp.toLp 2 ![(1 : ℝ)]), WithLp.toLp 2
        ((Matrix.of ![![(1 : ℝ)]]).mulVec
          (recombineByIndices {0} x (WithLp.toLp 2 ![(1 : ℝ)])).ofLp)⟫ +
      ⟪WithLp.toLp 2 ![(-1 : ℝ)], recombineByIndices {0} x (WithLp.toLp 2 ![(1 : ℝ)])⟫
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    nlinarith [sq_nonneg (x.ofLp 0 - 1)]
  · by_cases h0 : (0 : Fin 1) ∈ Ia
    · have ha := heq 0 h0; simp [xStar, omittedLinearCostQP, Matrix.mulVec, dotProduct] at ha
    · have hs := hstat 0 (by simp [omittedLinearCostQP])
      simp [xStar, omittedLinearCostQP, Matrix.mulVec, dotProduct, hlam_zero 0 h0] at hs

end QPAlgorithmCounterexamples

/-! ### Local Polyhedral Solution Graph of a QPN Node -/

section LocalQPNSolGraph

/-- Bare piece intersection `⋂_{l} (S^{i,l} ∪ (C^l)ᶜ)`. -/
def qpnBarePieceInter {n L : ℕ} (CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋂ l : Fin L, (SPiece l ∪ (CPiece l)ᶜ)

theorem qpnBarePieceInter_def {n L : ℕ} (CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))) :
    qpnBarePieceInter CPiece SPiece = ⋂ l : Fin L, (SPiece l ∪ (CPiece l)ᶜ) := by rfl

@[simp, grind =] theorem mem_qpnBarePieceInter_iff {n L : ℕ}
    {CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ qpnBarePieceInter CPiece SPiece ↔ ∀ l : Fin L, x ∈ SPiece l ∪ (CPiece l)ᶜ := mem_iInter

/-- Feasible-restricted local piece intersection `U ∩ ⋂_{l} (S^{i,l} ∪ (C^l)ᶜ)`. -/
def qpnFeasiblePieceInter {n L : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  U ∩ qpnBarePieceInter CPiece SPiece

theorem qpnFeasiblePieceInter_def {n L : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))) :
    qpnFeasiblePieceInter U CPiece SPiece = U ∩ qpnBarePieceInter CPiece SPiece := by rfl

@[simp, grind =] theorem mem_qpnFeasiblePieceInter_iff {n L : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ qpnFeasiblePieceInter U CPiece SPiece ↔
      x ∈ U ∧ ∀ l : Fin L, x ∈ SPiece l ∪ (CPiece l)ᶜ := by simp [qpnFeasiblePieceInter]

namespace MPN

/-- Local soundness and completeness of `qpnFeasiblePieceInter` for piece closures
`C^l = closure U^l` under slice-closure compatibility and continuity of `(M.nodes i).cost`. -/
theorem exists_ball_inter_qpnFeasiblePieceInter_eq_of_closure {N n L : ℕ}
    (M : MPN N n) (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (xStar : EuclideanSpace ℝ (Fin n)) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (UPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n))) (hcont : Continuous (M.nodes i).cost)
    (hU : Metric.ball xStar ε₀ ∩ (⋃ l : Fin L, UPiece l) =
      Metric.ball xStar ε₀ ∩ M.nodeFeasibleSet S i)
    (hslice : ∀ (l : Fin L), ∀ x ∈ Metric.ball xStar ε₀ ∩ M.nodeFeasibleSet S i,
      ∀ y : EuclideanSpace ℝ (Fin n),
        recombineByIndices (M.descendantDecisionIndices i) y x ∈ closure (UPiece l) →
        recombineByIndices (M.descendantDecisionIndices i) y x ∈
          closure {z ∈ UPiece l | ∀ j ∉ M.descendantDecisionIndices i, z j = x j})
    (hS : ∀ l : Fin L, Metric.ball xStar ε₀ ∩ SPiece l = Metric.ball xStar ε₀ ∩
        subvectorSolGraph (M.nodes i).cost (closure (UPiece l)) (M.descendantDecisionIndices i)) :
    ∃ ε > 0, Metric.ball xStar ε ∩
        qpnFeasiblePieceInter (M.nodeFeasibleSet S i) (fun l ↦ closure (UPiece l)) SPiece =
      Metric.ball xStar ε ∩ M.nodeSolGraphStep S i := by
  refine ⟨ε₀, hε₀, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx_ball, hx_feas⟩
    rcases mem_qpnFeasiblePieceInter_iff.mp hx_feas with ⟨hxU, hx_pieces⟩
    refine ⟨hx_ball, ?_⟩
    rw [nodeSolGraphStep_def, mem_subvectorSolGraph_iff]
    refine ⟨hxU, ?_⟩
    have hrad : ∀ l : Fin L, ∃ δ > 0,
        (x ∈ closure (UPiece l) → ∀ y : EuclideanSpace ℝ (Fin n),
          ‖recombineByIndices (M.descendantDecisionIndices i) y x - x‖ < δ →
          recombineByIndices (M.descendantDecisionIndices i) y x ∈ closure (UPiece l) →
          (M.nodes i).cost x ≤
            (M.nodes i).cost (recombineByIndices (M.descendantDecisionIndices i) y x)) ∧
        (x ∉ closure (UPiece l) → Metric.ball x δ ⊆ (closure (UPiece l))ᶜ) := fun l ↦ by
      by_cases hxl : x ∈ closure (UPiece l)
      · have hmem : x ∈ Metric.ball xStar ε₀ ∩ SPiece l :=
          ⟨hx_ball, (hx_pieces l).resolve_right (not_not.mpr hxl)⟩
        rw [hS l, mem_inter_iff, mem_subvectorSolGraph_iff] at hmem
        obtain ⟨δ, hδ, hopt⟩ := hmem.2.2
        exact ⟨δ, hδ, fun _ ↦ hopt, fun hnot ↦ absurd hxl hnot⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxl
        exact ⟨δ, hδ, fun hmem ↦ absurd hmem hxl, fun _ ↦ hball⟩
    choose δf hδ_pos hδ_opt hδ_disj using hrad
    have hev_δ : ∀ᶠ z in nhds x, dist z x < ε₀ - dist x xStar ∧ ∀ l : Fin L, dist z x < δf l :=
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (sub_pos.mpr (Metric.mem_ball.mp hx_ball)))) fun _ hz ↦ hz).and
      (Filter.eventually_all.mpr fun l ↦ Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos l))) fun _ hz ↦ hz)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_δ
    refine ⟨δ, hδ, fun y hy_norm hy_feas ↦ ?_⟩
    let y' := recombineByIndices (M.descendantDecisionIndices i) y x
    obtain ⟨_, hy'_all⟩ := hδ_prop y' (by rwa [Metric.mem_ball, dist_eq_norm])
    have hy'_mem : y' ∈ Metric.ball xStar ε₀ ∩ M.nodeFeasibleSet S i :=
      ⟨Metric.mem_ball.mpr (by linarith [dist_triangle y' x xStar]), hy_feas⟩
    rw [← hU] at hy'_mem
    obtain ⟨l, hy'_Ul⟩ := mem_iUnion.mp hy'_mem.2
    have hy'_cl := subset_closure hy'_Ul
    have hxl : x ∈ closure (UPiece l) := by
      by_contra hnot; exact hδ_disj l hnot (Metric.mem_ball.mpr (hy'_all l)) hy'_cl
    exact hδ_opt l hxl y (by simpa [dist_eq_norm] using hy'_all l) hy'_cl
  · rintro x ⟨hx_ball, hx_step⟩
    rw [nodeSolGraphStep_def, mem_subvectorSolGraph_iff] at hx_step
    rcases hx_step with ⟨hxU, δ₁, hδ₁, hopt⟩
    refine ⟨hx_ball, mem_qpnFeasiblePieceInter_iff.mpr ⟨hxU, fun l ↦ ?_⟩⟩
    by_cases hxl : x ∈ closure (UPiece l)
    · refine Or.inl ?_
      have hgoal : x ∈ Metric.ball xStar ε₀ ∩ SPiece l ↔ _ :=
        Iff.of_eq (congr_arg (x ∈ ·) (hS l))
      let δ := min δ₁ (ε₀ - dist x xStar)
      refine (hgoal.mpr ⟨hx_ball, mem_subvectorSolGraph_iff.mpr
        ⟨hxl, δ, lt_min hδ₁ (sub_pos.mpr (Metric.mem_ball.mp hx_ball)),
          fun y hy_norm hy_cl ↦ ?_⟩⟩).2
      by_contra hlt; push Not at hlt
      obtain ⟨z, ⟨hz_ball, hz_lt⟩, hz_Ul, hz_out⟩ := mem_closure_iff.mp
        (hslice l x ⟨hx_ball, hxU⟩ y hy_cl)
        (Metric.ball x δ ∩ {z | (M.nodes i).cost z < (M.nodes i).cost x})
        (Metric.isOpen_ball.inter (isOpen_lt hcont continuous_const))
        ⟨by rwa [Metric.mem_ball, dist_eq_norm], hlt⟩
      change (M.nodes i).cost z < (M.nodes i).cost x at hz_lt
      have hz_rec : recombineByIndices (M.descendantDecisionIndices i) z x = z := by
        ext j; by_cases hj : j ∈ M.descendantDecisionIndices i <;> simp [hj, hz_out]
      have hz_ball_star : z ∈ Metric.ball xStar ε₀ := Metric.mem_ball.mpr (by
        have := lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_right _ _)
        linarith [dist_triangle z x xStar])
      have hz_mem : z ∈ Metric.ball xStar ε₀ ∩ ⋃ l', UPiece l' :=
        ⟨hz_ball_star, mem_iUnion.mpr ⟨l, hz_Ul⟩⟩
      rw [hU] at hz_mem
      have hz_norm : ‖recombineByIndices (M.descendantDecisionIndices i) z x - x‖ < δ₁ := by
        rw [hz_rec, ← dist_eq_norm]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_left _ _)
      have hle := hopt z hz_norm (by rw [hz_rec]; exact hz_mem.2)
      rw [hz_rec] at hle; linarith
    · exact Or.inr hxl

/-- Local soundness and completeness of `qpnFeasiblePieceInter` when each local piece `CPiece l`
is closed and `⋃ l, CPiece l` agrees with `M.nodeFeasibleSet S i` on `Metric.ball xStar ε₀`. -/
theorem exists_ball_inter_qpnFeasiblePieceInter_eq_of_isClosed {N n L : ℕ}
    (M : MPN N n) (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (xStar : EuclideanSpace ℝ (Fin n)) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (CPiece SPiece : Fin L → Set (EuclideanSpace ℝ (Fin n)))
    (hcont : Continuous (M.nodes i).cost) (hclosed : ∀ l : Fin L, IsClosed (CPiece l))
    (hU : Metric.ball xStar ε₀ ∩ (⋃ l : Fin L, CPiece l) =
      Metric.ball xStar ε₀ ∩ M.nodeFeasibleSet S i)
    (hS : ∀ l : Fin L, Metric.ball xStar ε₀ ∩ SPiece l = Metric.ball xStar ε₀ ∩
        subvectorSolGraph (M.nodes i).cost (CPiece l) (M.descendantDecisionIndices i)) :
    ∃ ε > 0, Metric.ball xStar ε ∩ qpnFeasiblePieceInter (M.nodeFeasibleSet S i) CPiece SPiece =
      Metric.ball xStar ε ∩ M.nodeSolGraphStep S i := by
  have hcl : (fun l ↦ closure (CPiece l)) = CPiece := funext fun l ↦ (hclosed l).closure_eq
  rw [← hcl]
  exact M.exists_ball_inter_qpnFeasiblePieceInter_eq_of_closure S i xStar hε₀ CPiece SPiece hcont
    hU (fun l _ _ _ hy ↦ subset_closure ⟨(hclosed l).closure_eq ▸ hy, fun _ hj ↦ by simp [hj]⟩)
    fun l ↦ by simpa [(hclosed l).closure_eq] using hS l

end MPN

/-- Closure-local piece indices `{k ∈ [K] | x* ∈ closure (P k)}`. -/
noncomputable def localClosurePieceIndices {n K : ℕ}
    (xStar : EuclideanSpace ℝ (Fin n)) (P : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    Finset (Fin K) := by classical exact Finset.univ.filter fun k : Fin K ↦ xStar ∈ closure (P k)

@[simp, grind =] theorem mem_localClosurePieceIndices_iff {n K : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {P : Fin K → Set (EuclideanSpace ℝ (Fin n))} {k : Fin K} :
    k ∈ localClosurePieceIndices xStar P ↔ xStar ∈ closure (P k) := by
  classical simp [localClosurePieceIndices]

/-- Discarding pieces whose closure misses `xStar` preserves the union on a ball around `xStar`. -/
theorem exists_ball_inter_iUnion_eq_biUnion_mem_closure {n K : ℕ}
    (xStar : EuclideanSpace ℝ (Fin n)) (P : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    ∃ ε > 0, Metric.ball xStar ε ∩ (⋃ k : Fin K, P k) =
      Metric.ball xStar ε ∩ (⋃ k ∈ localClosurePieceIndices xStar P, P k) := by
  have hev : ∀ᶠ x in nhds xStar, ∀ k : Fin K, xStar ∉ closure (P k) → x ∉ P k :=
    Filter.eventually_all.mpr fun k ↦ by
      by_cases hk : xStar ∉ closure (P k)
      · exact Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hk)
          fun _ hx _ hxP ↦ hx (subset_closure hxP)
      · exact Filter.Eventually.of_forall fun _ hnot ↦ absurd hnot hk
  obtain ⟨ε, hε, hdisj⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨ε, hε, Subset.antisymm (fun x ⟨hx_ball, hx_union⟩ ↦ ?_) fun x ⟨hx_ball, hx_bi⟩ ↦
    let ⟨k, _, hxPk⟩ := mem_iUnion₂.mp hx_bi; ⟨hx_ball, mem_iUnion.mpr ⟨k, hxPk⟩⟩⟩
  obtain ⟨k, hxPk⟩ := mem_iUnion.mp hx_union
  exact ⟨hx_ball, mem_iUnion₂.mpr ⟨k, mem_localClosurePieceIndices_iff.mpr
    (by by_contra hnot; exact hdisj x hx_ball k hnot hxPk), hxPk⟩⟩

/-! ### Counterexample for Bare Piece Intersection on a QPN -/

/-- Two-node acyclic QPN on `ℝ^2` with directed edge `0 → 1`: node `k` minimizes `(1 / 2) * x_k^2`
over `x_k ≥ 0` with decision index `{k}`. -/
noncomputable def bareInterCounterexampleMPN : MPN 2 2 where
  nodes i := if i = 0 then
    { cost := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
      feasibleSet := halfspaceGe (EuclideanSpace.single 0 1) 0, decisionIndices := {0} }
    else
    { cost := fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2
      feasibleSet := halfspaceGe (EuclideanSpace.single 1 1) 0, decisionIndices := {1} }
  graph := { Adj := fun i j ↦ i = 0 ∧ j = 1 }

theorem isAcyclic_bareInterCounterexampleMPN : bareInterCounterexampleMPN.IsAcyclic := by
  rw [MPN.isAcyclic_iff]; rintro i hreach
  obtain ⟨b, ⟨rfl, hb1⟩, hwalk⟩ := Relation.TransGen.head'_iff.mp (MPN.reachable_iff.mp hreach)
  cases hwalk with
  | refl => exact absurd hb1 (by decide)
  | tail _ hstep => exact absurd hstep.2 (by decide)

theorem isQPN_bareInterCounterexampleMPN : bareInterCounterexampleMPN.IsQPN := by
  rw [MPN.isQPN_iff]
  have hquad : ∀ k : Fin 2,
      IsQuadraticFunc (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x k) ^ 2) := fun k ↦ by
    convert (isQuadraticFunc_norm_sq_comp
      (EuclideanSpace.proj k).toContinuousAffineMap).smul (1 / 2 : ℝ) using 1
    ext x; simp [Real.norm_eq_abs, sq_abs]
  have hconv : ∀ (k : Fin 2) (I : Finset (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (recombineByIndices I x xStar k) ^ 2) := fun k I xStar ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change (1 / 2 : ℝ) * (recombineByIndices I (a • x + b • y) xStar k) ^ 2 ≤
      a • ((1 / 2 : ℝ) * (recombineByIndices I x xStar k) ^ 2) +
        b • ((1 / 2 : ℝ) * (recombineByIndices I y xStar k) ^ 2)
    simp only [recombineByIndices_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ I <;> simp only [hk, ↓reduceIte] <;>
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp k - y.ofLp k))]
  intro i; fin_cases i <;>
    exact ⟨by simpa [bareInterCounterexampleMPN] using hquad _,
      fun xStar ↦ by simp only [bareInterCounterexampleMPN, MPN.recombine_def]; exact hconv _ _ _,
      by simpa [bareInterCounterexampleMPN] using isMixedPolyhedron_halfspaceGe _ _⟩

private lemma mem_coordSqSolGraph_iff {F : Set (EuclideanSpace ℝ (Fin 2))}
    {I : Finset (Fin 2)} {k : Fin 2} (hk : k ∈ I) {x : EuclideanSpace ℝ (Fin 2)}
    (hupd : ∀ t : ℝ, 0 ≤ t → x ∈ F → x + EuclideanSpace.single k (t - x k) ∈ F)
    (hnonneg : ∀ z ∈ F, 0 ≤ z k) :
    x ∈ subvectorSolGraph (fun z ↦ (1 / 2 : ℝ) * (z k) ^ 2) F I ↔ x ∈ F ∧ x k = 0 := by
  rw [mem_subvectorSolGraph_iff]
  refine ⟨fun ⟨hxF, ε, hε, hmin⟩ ↦ ⟨hxF, ?_⟩,
    fun ⟨hxF, hxk⟩ ↦ ⟨hxF, 1, zero_lt_one, fun y _ _ ↦ ?_⟩⟩
  · by_contra hne
    have hpos : 0 < x k := lt_of_le_of_ne (hnonneg x hxF) (Ne.symm hne)
    let t : ℝ := max 0 (x k - ε / 2)
    let y : EuclideanSpace ℝ (Fin 2) := x + EuclideanSpace.single k (t - x k)
    have hy_rec : recombineByIndices I y x = y := by
      ext j; by_cases hj : j = k
      · subst hj; simp [y, hk]
      · by_cases hjI : j ∈ I <;> simp [y, hj, hjI]
    have hy_norm : ‖recombineByIndices I y x - x‖ < ε := by
      rw [hy_rec, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (x k - ε / 2)],
        by linarith [max_le hpos.le (by linarith : x k - ε / 2 ≤ x k)]⟩
    have hle := hmin y hy_norm (by rw [hy_rec]; exact hupd t (le_max_left _ _) hxF)
    have hyk : y k = t := by simp [y]
    rw [hy_rec, hyk] at hle
    have hlt_sq : t ^ 2 < (x k) ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_nonneg (le_max_left _ _), abs_of_pos hpos]; exact max_lt hpos (by linarith))
    linarith
  · dsimp only; rw [hxk]; linarith [sq_nonneg (recombineByIndices I y x k)]

/-- On `bareInterCounterexampleMPN`, forming `qpnBarePieceInter` without intersecting with
`M.nodeFeasibleSet S 0` admits infeasible points in `(C^l)ᶜ` on every open ball around `0`. -/
theorem ball_inter_qpnBarePieceInter_ne_nodeSolGraphStep :
    let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
      if i = 0 then {0} else {x | x 1 = 0}
    let CPiece : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦
      bareInterCounterexampleMPN.nodeFeasibleSet S 0
    let SPiece : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
    bareInterCounterexampleMPN.IsSolutionGraphFamily S ∧
      (∀ l : Fin 1, IsClosed (CPiece l)) ∧
      (⋃ l : Fin 1, CPiece l) = bareInterCounterexampleMPN.nodeFeasibleSet S 0 ∧
      (∀ l : Fin 1, SPiece l = subvectorSolGraph (bareInterCounterexampleMPN.nodes 0).cost
        (CPiece l) (bareInterCounterexampleMPN.descendantDecisionIndices 0)) ∧
      ∀ ε > 0, Metric.ball 0 ε ∩ qpnBarePieceInter CPiece SPiece ≠
        Metric.ball 0 ε ∩ bareInterCounterexampleMPN.nodeSolGraphStep S 0 := by
  intro S CPiece SPiece
  have hmem : ∀ k : Fin 2, k ∈ bareInterCounterexampleMPN.descendantDecisionIndices k := fun k ↦
    MPN.mem_descendantDecisionIndices_iff.mpr
      ⟨k, bareInterCounterexampleMPN.self_mem_descendants k, by
        fin_cases k <;> simp [bareInterCounterexampleMPN]⟩
  have hfeas0 : bareInterCounterexampleMPN.nodeFeasibleSet S 0 = {x | 0 ≤ x 0 ∧ x 1 = 0} := by
    ext x; rw [MPN.mem_nodeFeasibleSet_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx0, hch⟩ ↦ ⟨by simpa [bareInterCounterexampleMPN,
      EuclideanSpace.inner_single_left] using hx0, by simpa [S] using hch 1 ⟨rfl, rfl⟩⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨by simpa [bareInterCounterexampleMPN, EuclideanSpace.inner_single_left]
        using hx0, fun j ⟨_, hj1⟩ ↦ by subst hj1; simp [S, hx1]⟩⟩
  have hfeas1 : bareInterCounterexampleMPN.nodeFeasibleSet S 1 = {x | 0 ≤ x 1} := by
    ext x; rw [MPN.mem_nodeFeasibleSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx1, _⟩ ↦ by simpa [bareInterCounterexampleMPN, EuclideanSpace.inner_single_left]
      using hx1, fun hx1 ↦ ⟨by simpa [bareInterCounterexampleMPN, EuclideanSpace.inner_single_left]
        using hx1, fun _ ⟨h10, _⟩ ↦ by norm_num at h10⟩⟩
  have hstep0 : bareInterCounterexampleMPN.nodeSolGraphStep S 0 = {0} := by
    rw [MPN.nodeSolGraphStep_def, hfeas0]; ext x; rw [mem_singleton_iff]
    change x ∈ subvectorSolGraph (fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2) {z | 0 ≤ z 0 ∧ z 1 = 0} _ ↔ _
    rw [mem_coordSqSolGraph_iff (F := {z | 0 ≤ z 0 ∧ z 1 = 0}) (hmem 0)
      (fun t ht hx ↦ ⟨by simpa using ht, by simpa using hx.2⟩) (fun _ hz ↦ hz.1)]
    exact ⟨fun ⟨⟨_, hx1⟩, hx0⟩ ↦ by ext j; fin_cases j <;> simp [hx0, hx1],
      fun hx ↦ by subst hx; simp⟩
  have hstep1 : bareInterCounterexampleMPN.nodeSolGraphStep S 1 = {x | x 1 = 0} := by
    rw [MPN.nodeSolGraphStep_def, hfeas1]; ext x; rw [Set.mem_ofPred_eq]
    change x ∈ subvectorSolGraph (fun z ↦ (1 / 2 : ℝ) * (z 1) ^ 2) {z | 0 ≤ z 1} _ ↔ x 1 = 0
    rw [mem_coordSqSolGraph_iff (F := {z | 0 ≤ z 1}) (hmem 1)
      (fun t ht _ ↦ by simpa using ht) (fun _ hz ↦ hz)]
    exact ⟨fun h ↦ h.2, fun hx1 ↦ ⟨by simp [hx1], hx1⟩⟩
  refine ⟨MPN.isSolutionGraphFamily_iff.mpr fun i ↦ ?_, fun _ ↦ ?_, by ext x; simp [CPiece],
    fun _ ↦ by rw [← MPN.nodeSolGraphStep_def]; exact hstep0.symm, fun ε hε heq ↦ ?_⟩
  · fin_cases i
    · simpa [S] using hstep0.symm
    · simpa [S] using hstep1.symm
  · change IsClosed (bareInterCounterexampleMPN.nodeFeasibleSet S 0); rw [hfeas0]
    exact (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const)
  · let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (ε / 2)
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]; linarith
    have hy_bare : y ∈ qpnBarePieceInter CPiece SPiece :=
      mem_qpnBarePieceInter_iff.mpr fun _ ↦ Or.inr fun hyC ↦ by
        have hy1 : y 1 = 0 := ((hfeas0 ▸ hyC : y ∈ {x | 0 ≤ x 0 ∧ x 1 = 0})).2
        simp [y] at hy1; linarith
    have hy_rhs : y ∈ Metric.ball 0 ε ∩ bareInterCounterexampleMPN.nodeSolGraphStep S 0 :=
      heq ▸ ⟨hy_ball, hy_bare⟩
    rw [hstep0, mem_inter_iff, mem_singleton_iff] at hy_rhs
    have hy1 : y 1 = 0 := by rw [hy_rhs.2]; rfl
    simp [y] at hy1; linarith

end LocalQPNSolGraph

end Papers.arxiv_2404_03767
