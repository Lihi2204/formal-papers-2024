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

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2412_04625.LocalOptimality

/-!
# Active Constraints, Passive-Constraint Neutrality, and `ULO` Primitives

This module formalizes active-constraint sets $\mathcal{C}(i)$ and their union $\bar{\mathcal{C}}$,
passive-constraint neutrality under quasiconvex/convex constraints together with a genuine-carrier
counterexample under nonconvex constraints, the upper-model decrease certificate, uniform finite
probability mass functions, and the stopping tolerance and loop test of `ULO` from Sections 3.1–3.2
of Guillaume Van Dessel and François Glineur, *"Global minimization of a minimum of a finite
collection of functions"* (`arXiv:2412.04625v1`), proved under standard Lean axioms.

## Main declarations

- **Active constraints & neutrality**: `SubproblemOracle.activeConstraints`,
  `SubproblemOracle.activeConstraintUnion`,
  `SubproblemOracle.isMinOn_pieceMin_feasibleSet_of_quasiconvex`,
  `SubproblemOracle.isMinOn_pieceMin_feasibleSet_of_convex`,
  `SubproblemOracle.isMinOn_pieceMin_activeConstraintUnion_of_convex`,
  `oracleVal_singleton_eq_pieceVal_of_quasiconvex`, `oracleVal_singleton_eq_pieceVal_of_convex`,
  `oracleVal_singleton_activeConstraints_eq_pieceVal_of_convex`,
  `oracleVal_singleton_activeConstraintUnion_eq_pieceVal_of_convex`,
  `SubproblemOracle.singleSubOpt_eq_pieceOpt_of_convex`, `vec1`,
  `passiveConstraintCounterexample`, `passiveConstraintCounterexampleFullOracle`,
  `exists_assumption1_passive_constraint_strict_lt`.
- **Upper-model certificate, uniform `PMF`, and stopping tolerance**:
  `SubproblemOracle.optReal_le_pieceOpt`, `SubproblemOracle.le_optReal_iff`,
  `SubproblemOracle.optReal_le_minPiece`, `SubproblemOracle.exists_pieceOpt_eq_optReal`,
  `SubproblemOracle.minPiece_pieceMin_le_add_of_mem_activeSet`, `uniformFinsetPMF`,
  `mem_support_uniformFinsetPMF`, `uloTol`, `uloTol_nonneg`, `uloContinue`,
  `alg1_swapped_init_not_continue`, `exists_canonicalWitness_swapped_init_suboptimal`.

## Source correspondence

- Section 3.1: `SubproblemOracle.activeConstraints`,
  `SubproblemOracle.activeConstraintUnion`, `oracleVal_singleton_eq_pieceVal_of_convex`,
  `SubproblemOracle.singleSubOpt_eq_pieceOpt_of_convex`,
  `exists_assumption1_passive_constraint_strict_lt`.
- Section 3.2:
  `SubproblemOracle.minPiece_pieceMin_le_add_of_mem_activeSet`, `uniformFinsetPMF`, `uloTol`,
  `uloContinue`, `alg1_swapped_init_not_continue`,
  `exists_canonicalWitness_swapped_init_suboptimal`.

## Formalization Notes

- **Passive-constraint neutrality (Eq. (39), Section 3.1, `interacttfssample.tex:510–519`)**:
  Assumption 1 assumes convex continuous pieces without assuming convex/quasiconvex
  constraints; under Assumption 1 alone, removing passive constraints can strictly lower
  $\nu^{(i)}$ (`exists_assumption1_passive_constraint_strict_lt`), whereas neutrality holds under
  continuous quasiconvex/convex constraints (`oracleVal_singleton_eq_pieceVal_of_convex`).
- **Algorithm 1 initialization slip (`interacttfssample.tex:530`)**: line 530 writes
  $(\hat{F}_0, \check{F}_0) = (-\infty, \infty)$, under which the outer loop test fails immediately
  at $k = 0$ (`alg1_swapped_init_not_continue`,
  `exists_canonicalWitness_swapped_init_suboptimal`), whereas $(\hat{F}_0, \check{F}_0) =
  (\infty, -\infty)$ enters the loop unconditionally (`uloContinue_top_bot`).
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_04625

/-! ### 1. Active Constraints and Passive-Constraint Neutrality -/

namespace SubproblemOracle

variable {d n m : ℕ} {P : MSProblem d n m} (O : SubproblemOracle P)

/-- Active functional constraints $\mathcal{C}(i) = \{j \in [m] \mid c^{(j)}(x^*(i)) = 0\}$ at
$x^*(i)$. -/
@[expose]
noncomputable def activeConstraints (i : Fin n) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ P.constraint j (O.pieceMin i) = 0)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `SubproblemOracle.activeConstraints`. -/
theorem activeConstraints_def (i : Fin n) :
    O.activeConstraints i =
      @Finset.filter (Fin m) (fun j ↦ P.constraint j (O.pieceMin i) = 0)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `SubproblemOracle.activeConstraints`. -/
@[simp, grind =]
theorem mem_activeConstraints_iff {i : Fin n} {j : Fin m} :
    j ∈ O.activeConstraints i ↔ P.constraint j (O.pieceMin i) = 0 := by simp [activeConstraints]

/-- Every passive constraint $j \notin \mathcal{C}(i)$ is strictly negative at $x^*(i)$. -/
theorem constraint_pieceMin_lt_zero_of_notMem_activeConstraints {i : Fin n} {j : Fin m}
    (hj : j ∉ O.activeConstraints i) : P.constraint j (O.pieceMin i) < 0 :=
  lt_of_le_of_ne ((P.mem_fullFeasible_iff.mp (O.pieceMin_mem i)).2 j)
    (by simpa [mem_activeConstraints_iff] using hj)

/-- Union $\bar{\mathcal{C}} = \bigcup_{i \in [n]} \mathcal{C}(i)$ of active constraints across all
pieces. -/
@[expose]
noncomputable def activeConstraintUnion : Finset (Fin m) :=
  Finset.univ.biUnion O.activeConstraints

/-- Definitional unfolding of `SubproblemOracle.activeConstraintUnion`. -/
theorem activeConstraintUnion_def :
    O.activeConstraintUnion = Finset.univ.biUnion O.activeConstraints := by rfl

/-- Membership characterization for `SubproblemOracle.activeConstraintUnion`. -/
@[simp, grind =]
theorem mem_activeConstraintUnion_iff {j : Fin m} :
    j ∈ O.activeConstraintUnion ↔ ∃ i : Fin n, j ∈ O.activeConstraints i := by
  simp [activeConstraintUnion]

/-- Inclusion $\mathcal{C}(i) \subseteq \bar{\mathcal{C}}$ for every piece $i \in [n]$. -/
theorem activeConstraints_subset_activeConstraintUnion (i : Fin n) :
    O.activeConstraints i ⊆ O.activeConstraintUnion :=
  Finset.subset_biUnion_of_mem O.activeConstraints (Finset.mem_univ i)

/-- **Passive-constraint neutrality (minimizer form under quasiconvex constraints)**: if
$\mathcal{X}$ is convex, $f^{(i)}$ is convex on $\mathcal{X}$, and every constraint $c^{(j)}$ is
continuous and quasiconvex on $\mathcal{X}$, then for any $S \supseteq \mathcal{C}(i)$, $x^*(i)$
globally minimizes $f^{(i)}$ over $\mathcal{X} \cap \mathcal{D}^{(S)}$. -/
theorem isMinOn_pieceMin_feasibleSet_of_quasiconvex
    (hX : Convex ℝ P.baseSet) {i : Fin n} (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_qcvx : ∀ j, QuasiconvexOn ℝ P.baseSet (P.constraint j))
    {S : Finset (Fin m)} (hS : O.activeConstraints i ⊆ S) :
    IsMinOn (P.piece i) (P.feasibleSet S) (O.pieceMin i) := by
  classical
  intro x hx; change P.piece i (O.pieceMin i) ≤ P.piece i x; by_contra! hlt
  have hxStarB : O.pieceMin i ∈ P.baseSet := (P.mem_fullFeasible_iff.mp (O.pieceMin_mem i)).1
  have hx' := hx; rw [P.mem_feasibleSet_iff] at hx'; rcases hx' with ⟨hxB, hxS⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • O.pieceMin i + t • x
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_zero : γ 0 = O.pieceMin i := by simp [γ]
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ P.baseSet := fun t ht ↦
    hX hxStarB hxB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let passive : Finset (Fin m) := Finset.univ \ O.activeConstraints i
  have hpass_nhds : ∀ j ∈ passive,
      {t : ℝ | P.constraint j (γ t) < 0} ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) := fun j hj ↦ by
    have hneg : P.constraint j (γ 0) < 0 := hγ_zero ▸
      O.constraint_pieceMin_lt_zero_of_notMem_activeConstraints (Finset.mem_sdiff.mp hj).2
    exact (ContinuousWithinAt.comp (hc_cont j (γ 0) (hγ_zero ▸ hxStarB))
      hγ_cont.continuousWithinAt hγ_mem) (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((Filter.biInter_finset_mem passive).mpr hpass_nhds)
  let t₀ : ℝ := min (δ / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) zero_lt_one
  have ht₀_le : t₀ ≤ 1 := min_le_right _ _
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, ht₀_le⟩
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hγ_feas : γ t₀ ∈ P.fullFeasible := by
    refine P.mem_fullFeasible_iff.mpr ⟨hγ_mem t₀ ht₀_Icc, fun j ↦ ?_⟩
    by_cases hj : j ∈ O.activeConstraints i
    · exact ((hc_qcvx j 0) ⟨hxStarB, (O.mem_activeConstraints_iff.mp hj).le⟩
        ⟨hxB, hxS j (hS hj)⟩ (sub_nonneg.mpr ht₀_le) ht₀_pos.le (sub_add_cancel 1 t₀)).2
    · have hall := hball ⟨ht₀_ball, ht₀_Icc⟩; rw [Set.mem_iInter₂] at hall
      exact (hall j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)).le
  have hcvx_ineq : P.piece i (γ t₀) ≤
      (1 - t₀) * P.piece i (O.pieceMin i) + t₀ * P.piece i x := by
    simpa [γ, smul_eq_mul] using hf.2 hxStarB hxB
      (sub_nonneg.mpr ht₀_le) ht₀_pos.le (sub_add_cancel 1 t₀)
  have hmul := mul_lt_mul_of_pos_left hlt ht₀_pos
  have hge := O.pieceOpt_def i ▸ O.pieceOpt_le i hγ_feas
  linarith

/-- Convex-constraint specialization of `isMinOn_pieceMin_feasibleSet_of_quasiconvex`. -/
theorem isMinOn_pieceMin_feasibleSet_of_convex
    (hX : Convex ℝ P.baseSet) {i : Fin n} (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_cvx : ∀ j, ConvexOn ℝ P.baseSet (P.constraint j))
    {S : Finset (Fin m)} (hS : O.activeConstraints i ⊆ S) :
    IsMinOn (P.piece i) (P.feasibleSet S) (O.pieceMin i) :=
  O.isMinOn_pieceMin_feasibleSet_of_quasiconvex hX hf hc_cont (fun j ↦ (hc_cvx j).quasiconvexOn) hS

/-- Under convex $\mathcal{X}$, convex $f^{(i)}$, and continuous convex constraints, $x^*(i)$
globally minimizes $f^{(i)}$ over $\mathcal{X} \cap \mathcal{D}^{(\bar{\mathcal{C}})}$. -/
theorem isMinOn_pieceMin_activeConstraintUnion_of_convex
    (hX : Convex ℝ P.baseSet) {i : Fin n} (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_cvx : ∀ j, ConvexOn ℝ P.baseSet (P.constraint j)) :
    IsMinOn (P.piece i) (P.feasibleSet O.activeConstraintUnion) (O.pieceMin i) :=
  O.isMinOn_pieceMin_feasibleSet_of_convex hX hf hc_cont hc_cvx
    (O.activeConstraints_subset_activeConstraintUnion i)

end SubproblemOracle

section PassiveNeutrality

variable {d n m : ℕ} {P : MSProblem d n m} (O : SubproblemOracle P)

/-- **Passive-constraint neutrality (`EReal` form under quasiconvex constraints)**: if
$\mathcal{X}$ is convex, $f^{(i)}$ is convex on $\mathcal{X}$, and every constraint $c^{(j)}$ is
continuous and quasiconvex on $\mathcal{X}$, then $\nu(\{i\}, S) = \nu^{(i)}$ for every
$S \supseteq \mathcal{C}(i)$. -/
theorem oracleVal_singleton_eq_pieceVal_of_quasiconvex (hX : Convex ℝ P.baseSet) {i : Fin n}
    (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_qcvx : ∀ j, QuasiconvexOn ℝ P.baseSet (P.constraint j))
    {S : Finset (Fin m)} (hS : O.activeConstraints i ⊆ S) :
    P.oracleVal {i} S = P.pieceVal i := by
  have hmin := O.isMinOn_pieceMin_feasibleSet_of_quasiconvex hX hf hc_cont hc_qcvx hS
  rw [P.oracleVal_singleton_eq_iInf_feasibleSet, ← O.coe_pieceOpt i, O.pieceOpt_def]
  exact le_antisymm
    (iInf₂_le (O.pieceMin i) (P.fullFeasible_subset_feasibleSet S (O.pieceMin_mem i)))
    (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hmin hx))

/-- **Passive-constraint neutrality (`EReal` form under convex constraints)**. -/
theorem oracleVal_singleton_eq_pieceVal_of_convex (hX : Convex ℝ P.baseSet) {i : Fin n}
    (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_cvx : ∀ j, ConvexOn ℝ P.baseSet (P.constraint j))
    {S : Finset (Fin m)} (hS : O.activeConstraints i ⊆ S) : P.oracleVal {i} S = P.pieceVal i :=
  oracleVal_singleton_eq_pieceVal_of_quasiconvex O hX hf hc_cont
    (fun j ↦ (hc_cvx j).quasiconvexOn) hS

/-- Exact active-constraint specialization $\nu(\{i\}, \mathcal{C}(i)) = \nu^{(i)}$. -/
theorem oracleVal_singleton_activeConstraints_eq_pieceVal_of_convex (hX : Convex ℝ P.baseSet)
    {i : Fin n} (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_cvx : ∀ j, ConvexOn ℝ P.baseSet (P.constraint j)) :
    P.oracleVal {i} (O.activeConstraints i) = P.pieceVal i :=
  oracleVal_singleton_eq_pieceVal_of_convex O hX hf hc_cont hc_cvx Finset.Subset.rfl

/-- Union-surrogate specialization $\nu(\{i\}, \bar{\mathcal{C}}) = \nu^{(i)}$. -/
theorem oracleVal_singleton_activeConstraintUnion_eq_pieceVal_of_convex (hX : Convex ℝ P.baseSet)
    {i : Fin n} (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_cvx : ∀ j, ConvexOn ℝ P.baseSet (P.constraint j)) :
    P.oracleVal {i} O.activeConstraintUnion = P.pieceVal i :=
  oracleVal_singleton_eq_pieceVal_of_convex O hX hf hc_cont hc_cvx
    (O.activeConstraints_subset_activeConstraintUnion i)

/-- Real-valued passive-constraint neutrality `O.singleSubOpt i S = O.pieceOpt i` for
`S ⊇ O.activeConstraints i` with `m = 0 ∨ S.Nonempty` under convex constraints. -/
theorem SubproblemOracle.singleSubOpt_eq_pieceOpt_of_convex (hX : Convex ℝ P.baseSet) {i : Fin n}
    (hf : ConvexOn ℝ P.baseSet (P.piece i))
    (hc_cont : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    (hc_cvx : ∀ j, ConvexOn ℝ P.baseSet (P.constraint j))
    {S : Finset (Fin m)} (hS_act : O.activeConstraints i ⊆ S) (hS_ne : m = 0 ∨ S.Nonempty) :
    O.singleSubOpt i S = O.pieceOpt i :=
  EReal.coe_injective (by
    rw [O.coe_singleSubOpt i hS_ne, O.coe_pieceOpt i]
    exact oracleVal_singleton_eq_pieceVal_of_convex O hX hf hc_cont hc_cvx hS_act)

end PassiveNeutrality

/-- One-dimensional Euclidean vector with coordinate `c`. -/
@[expose]
def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ c

/-- Coordinate evaluation of `vec1`. -/
@[simp, grind =]
theorem vec1_apply (c : ℝ) (k : Fin 1) : vec1 c k = c := by rfl

private lemma mem_closedBall_zero_fin_one_iff {x : EuclideanSpace ℝ (Fin 1)} {R : ℝ} :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R ↔ -R ≤ x 0 ∧ x 0 ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  rw [hnorm, abs_le]

private lemma vec1_mem_closedBall (c R : ℝ) (hc : -R ≤ c ∧ c ≤ R) :
    vec1 c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R :=
  mem_closedBall_zero_fin_one_iff.mpr hc

private lemma convexOn_univ_proj_zero :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.convexOn convex_univ

/-- Explicit `MSProblem 1 1 2` counterexample on $\mathcal{X} = [-3, 3]$ with linear piece
$f^{(0)}(x) = x_0$, active quadratic constraint $c^{(0)}(x) = 1 - x_0^2$, and passive linear
constraint $c^{(1)}(x) = -x_0$. -/
@[expose]
noncomputable def passiveConstraintCounterexample : MSProblem 1 1 2 where
  baseSet := Metric.closedBall 0 3
  piece _ x := x 0
  constraint j x := if j = 0 then 1 - (x 0) ^ 2 else -(x 0)

/-- Base set of `passiveConstraintCounterexample`. -/
theorem passiveConstraintCounterexample_baseSet :
    passiveConstraintCounterexample.baseSet = Metric.closedBall 0 3 := by rfl

/-- Piece evaluation of `passiveConstraintCounterexample`. -/
theorem passiveConstraintCounterexample_piece (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    passiveConstraintCounterexample.piece i x = x 0 := by rfl

/-- Constraint evaluation of `passiveConstraintCounterexample`. -/
theorem passiveConstraintCounterexample_constraint (j : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    passiveConstraintCounterexample.constraint j x =
      if j = 0 then 1 - (x 0) ^ 2 else -(x 0) := by rfl

/-- Explicit deterministic `FullSubproblemOracle` for `passiveConstraintCounterexample`. -/
noncomputable def passiveConstraintCounterexampleFullOracle :
    FullSubproblemOracle passiveConstraintCounterexample where
  minimizer _ S :=
    if (1 : Fin 2) ∈ S then (if (0 : Fin 2) ∈ S then vec1 1 else vec1 0) else vec1 (-3)
  minimizer_mem := by
    intro _ _ S; by_cases h1 : (1 : Fin 2) ∈ S
    · by_cases h0 : (0 : Fin 2) ∈ S
      · simp only [h1, h0, ↓reduceIte, MSProblem.mem_feasibleSet_iff]
        refine ⟨vec1_mem_closedBall 1 3 (by norm_num), fun j _ ↦ ?_⟩
        fin_cases j <;> norm_num [passiveConstraintCounterexample]
      · simp only [h1, h0, ↓reduceIte, MSProblem.mem_feasibleSet_iff]
        refine ⟨vec1_mem_closedBall 0 3 (by norm_num), fun j hj ↦ ?_⟩
        fin_cases j
        · exact absurd hj h0
        · norm_num [passiveConstraintCounterexample]
    · simp only [h1, ↓reduceIte, MSProblem.mem_feasibleSet_iff]
      refine ⟨vec1_mem_closedBall (-3) 3 (by norm_num), fun j hj ↦ ?_⟩
      fin_cases j
      · norm_num [passiveConstraintCounterexample]
      · exact absurd hj h1
  minimizer_le := by
    intro H hH S x hx
    rw [MSProblem.mem_feasibleSet_iff] at hx; rcases hx with ⟨hxB, hxS⟩
    have hxb := mem_closedBall_zero_fin_one_iff.mp hxB
    by_cases h1 : (1 : Fin 2) ∈ S
    · have hc1 : -(x 0) ≤ 0 := by simpa [passiveConstraintCounterexample] using hxS 1 h1
      by_cases h0 : (0 : Fin 2) ∈ S
      · have hc0 : 1 - (x 0) ^ 2 ≤ 0 := by simpa [passiveConstraintCounterexample] using hxS 0 h0
        simp only [h1, h0, ↓reduceIte, passiveConstraintCounterexample, Finset.inf'_const hH,
          vec1_apply]
        nlinarith
      · simp only [h1, h0, ↓reduceIte, passiveConstraintCounterexample, Finset.inf'_const hH,
          vec1_apply]
        linarith
    · simp only [h1, ↓reduceIte, passiveConstraintCounterexample, Finset.inf'_const hH, vec1_apply]
      exact hxb.1

/-- Concrete witness showing that under convex continuous pieces, compact convex $\mathcal{X}$,
continuous constraints, a deterministic global `FullSubproblemOracle`, and finite $F^*$, removing
the passive constraint strictly decreases the optimal piece value ($-3 < 1$). -/
theorem exists_assumption1_passive_constraint_strict_lt :
    ∃ (P : MSProblem 1 1 2) (O : FullSubproblemOracle P),
      IsCompact P.baseSet ∧ Convex ℝ P.baseSet ∧ HasConvexContinuousPieces P ∧
      (∀ j, ContinuousOn (P.constraint j) P.baseSet) ∧ (⊥ < P.optVal ∧ P.optVal < ⊤) ∧
      O.toSubproblemOracle.activeConstraints 0 = {0} ∧
      P.oracleVal {0} (O.toSubproblemOracle.activeConstraints 0) = ((-3 : ℝ) : EReal) ∧
      P.pieceVal 0 = ((1 : ℝ) : EReal) ∧
      P.oracleVal {0} (O.toSubproblemOracle.activeConstraints 0) < P.pieceVal 0 := by
  let P := passiveConstraintCounterexample
  let O := passiveConstraintCounterexampleFullOracle
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hP_pieces : HasConvexContinuousPieces P := hasConvexContinuousPieces_iff.mpr fun _ ↦
    ⟨Set.univ, Set.subset_univ _, convex_univ, proj0.continuous.continuousOn,
      convexOn_univ_proj_zero⟩
  have hP_ccont : ∀ j, ContinuousOn (P.constraint j) P.baseSet := fun j ↦ by
    fin_cases j
    · exact (continuous_const.sub (proj0.continuous.pow 2)).continuousOn
    · exact proj0.continuous.neg.continuousOn
  have hxStar : O.toSubproblemOracle.pieceMin 0 = vec1 1 := by
    rw [SubproblemOracle.pieceMin_def]; change O.minimizer {0} Finset.univ = vec1 1
    simp [O, passiveConstraintCounterexampleFullOracle]
  have hact : O.toSubproblemOracle.activeConstraints 0 = {0} := by
    ext j; rw [SubproblemOracle.mem_activeConstraints_iff, hxStar]
    fin_cases j <;> simp [passiveConstraintCounterexample]
  have hval_act :
      P.oracleVal {0} (O.toSubproblemOracle.activeConstraints 0) = ((-3 : ℝ) : EReal) := by
    rw [hact, ← O.coe_singleSubOpt 0 {0}, EReal.coe_eq_coe_iff]
    change P.piece 0 (O.minimizer {0} {0}) = -3
    norm_num [P, O, passiveConstraintCounterexample, passiveConstraintCounterexampleFullOracle]
  have hval_piece : P.pieceVal 0 = ((1 : ℝ) : EReal) := by
    rw [← O.toSubproblemOracle.coe_pieceOpt 0, EReal.coe_eq_coe_iff,
      SubproblemOracle.pieceOpt_def, hxStar]
    simp [passiveConstraintCounterexample]
  refine ⟨P, O, isCompact_closedBall 0 3, convex_closedBall 0 3, hP_pieces, hP_ccont,
    O.toSubproblemOracle.optVal_ne_bot_and_lt_top, hact, hval_act, hval_piece, ?_⟩
  rw [hval_act, hval_piece]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### 2. Upper-Model Certificate, Uniform Finite `PMF`, and Stopping Tolerance -/

namespace SubproblemOracle

variable {d n m : ℕ} [NeZero n] {P : MSProblem d n m} (O : SubproblemOracle P)

/-- Global optimal value `O.optReal` is bounded above by every piece optimum `O.pieceOpt i`. -/
theorem optReal_le_pieceOpt (i : Fin n) : O.optReal ≤ O.pieceOpt i := by
  rw [← EReal.coe_le_coe_iff, O.coe_optReal, O.coe_pieceOpt, P.optVal_eq_iInf_pieceVal]
  exact iInf_le _ i

/-- Greatest-lower-bound characterization of `O.optReal` across pieces $i \in [n]$. -/
theorem le_optReal_iff {c : ℝ} : c ≤ O.optReal ↔ ∀ i : Fin n, c ≤ O.pieceOpt i := by
  rw [← EReal.coe_le_coe_iff, O.coe_optReal, P.optVal_eq_iInf_pieceVal, le_iInf_iff]
  exact forall_congr' fun i ↦ by rw [← O.coe_pieceOpt, EReal.coe_le_coe_iff]

/-- At every full-feasible point $x \in \mathcal{X} \cap \mathcal{D}^{([m])}$, `O.optReal ≤
P.minPiece x`. -/
theorem optReal_le_minPiece {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.fullFeasible) :
    O.optReal ≤ P.minPiece x := by
  rw [← EReal.coe_le_coe_iff, O.coe_optReal, P.optVal_eq_iInf_fullFeasible]; exact iInf₂_le x hx

/-- Existence of at least one piece $i \in [n]$ attaining `O.pieceOpt i = O.optReal`. -/
theorem exists_pieceOpt_eq_optReal : ∃ i : Fin n, O.pieceOpt i = O.optReal := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty O.pieceOpt
  exact ⟨i, hi.symm.trans (le_antisymm
    ((O.le_optReal_iff).mpr fun j ↦ Finset.inf'_le O.pieceOpt (Finset.mem_univ j))
    (hi ▸ O.optReal_le_pieceOpt i))⟩

/-- **Upper-model decrease certificate**: for any feasible $\bar{x} \in \mathcal{X} \cap
\mathcal{D}^{([m])}$ and any $\rho$-active piece $\bar{i} \in \mathcal{A}_\rho(\bar{x})$,
$F(x^*(\bar{i})) \le \nu^{(\bar{i})} = f^{(\bar{i})}(x^*(\bar{i})) \le f^{(\bar{i})}(\bar{x}) \le
F(\bar{x}) + \rho$. -/
theorem minPiece_pieceMin_le_add_of_mem_activeSet
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ P.fullFeasible)
    {ρ : ℝ} {iBar : Fin n} (hiBar : iBar ∈ P.activeSet ρ xBar) :
    P.minPiece (O.pieceMin iBar) ≤ O.pieceOpt iBar ∧
      O.pieceOpt iBar = P.piece iBar (O.pieceMin iBar) ∧
      P.piece iBar (O.pieceMin iBar) ≤ P.piece iBar xBar ∧
      P.piece iBar xBar ≤ P.minPiece xBar + ρ :=
  ⟨(O.pieceOpt_def iBar).symm ▸ P.minPiece_le_piece iBar (O.pieceMin iBar), O.pieceOpt_def iBar,
    O.pieceOpt_def iBar ▸ O.pieceOpt_le iBar hxBar, P.mem_activeSet_iff.mp hiBar⟩

end SubproblemOracle

/-- Uniform probability mass function on a nonempty finite set `s`. -/
noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  let dec : DecidablePred (· ∈ s) := Classical.decPred _
  PMF.ofFinset (fun a ↦ @ite _ (a ∈ s) (dec a) ((s.card : ℝ≥0∞))⁻¹ 0) s
    (by
      have hsum : (∑ a ∈ s, @ite _ (a ∈ s) (dec a) ((s.card : ℝ≥0∞))⁻¹ 0) =
          ∑ _a ∈ s, ((s.card : ℝ≥0∞))⁻¹ := Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero)
        (ENNReal.natCast_ne_top s.card))
    (fun a ha ↦ by simp [ha])

/-- Membership in the support of `uniformFinsetPMF s hs` is equivalent to membership in `s`. -/
theorem mem_support_uniformFinsetPMF {α : Type*} {s : Finset α} (hs : s.Nonempty) {a : α} :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [uniformFinsetPMF, PMF.mem_support_ofFinset_iff]
  exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, by simp [ha, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]⟩⟩

/-- Combined absolute and relative optimality tolerance
$\max\{\epsilon, \max\{1, |v|\} \cdot \tilde{\epsilon}\}$ used in `ULO`. -/
@[expose]
def uloTol (ε εTilde v : ℝ) : ℝ := max ε (max 1 |v| * εTilde)

/-- Definitional unfolding of `uloTol`. -/
theorem uloTol_def (ε εTilde v : ℝ) : uloTol ε εTilde v = max ε (max 1 |v| * εTilde) := by rfl

/-- Nonnegativity of `uloTol ε εTilde v` whenever `0 ≤ ε`. -/
theorem uloTol_nonneg {ε : ℝ} (εTilde : ℝ) (hε : 0 ≤ ε) (v : ℝ) : 0 ≤ uloTol ε εTilde v :=
  hε.trans (le_max_left _ _)

/-- Extended-real outer-loop continuation test of `ULO`. -/
@[expose]
def uloContinue (ε εTilde : ℝ) (fHat fCheck : EReal) : Prop :=
  (uloTol ε εTilde fHat.toReal : EReal) < fHat - fCheck

/-- Definitional unfolding of `uloContinue`. -/
theorem uloContinue_def (ε εTilde : ℝ) (fHat fCheck : EReal) :
    uloContinue ε εTilde fHat fCheck ↔
      (uloTol ε εTilde fHat.toReal : EReal) < fHat - fCheck := by rfl

/-- Real-coercion characterization of `uloContinue`. -/
@[simp, grind =]
theorem uloContinue_coe_iff (ε εTilde a b : ℝ) :
    uloContinue ε εTilde (a : EReal) (b : EReal) ↔ uloTol ε εTilde a < a - b := by
  rw [uloContinue_def, ← EReal.coe_sub, EReal.toReal_coe, EReal.coe_lt_coe_iff]

/-- With $(\hat{F}_0, \check{F}_0) = (\infty, -\infty)$, `uloContinue` holds unconditionally. -/
@[simp]
theorem uloContinue_top_bot (ε εTilde : ℝ) : uloContinue ε εTilde ⊤ ⊥ := by
  rw [uloContinue_def, EReal.top_sub_bot]; exact EReal.coe_lt_top _

/-- Extended-real witness for the swapped initialization $(\hat{F}_0, \check{F}_0) =
(-\infty, \infty)$: the outer-loop test `uloContinue ε εTilde ⊥ ⊤` is false for every
$(\epsilon, \tilde{\epsilon})$. -/
theorem alg1_swapped_init_not_continue (ε εTilde : ℝ) :
    (⊥ : EReal) - ⊤ = ⊥ ∧ ¬ uloContinue ε εTilde ⊥ ⊤ ∧ uloContinue ε εTilde ⊤ ⊥ :=
  ⟨EReal.bot_sub ⊤, by rw [uloContinue_def, EReal.bot_sub]; exact not_lt_of_ge bot_le,
    uloContinue_top_bot ε εTilde⟩

/-- Genuine-carrier witness on `canonicalWitnessProblem`: under swapped initialization
$(\hat{F}_0, \check{F}_0) = (-\infty, \infty)$ at initial point $x_0 = 0 \in \mathcal{X} \cap
\mathcal{D}^{([m])}$ with $\epsilon = \tilde{\epsilon} = 0$, the outer `while` condition is
immediately false at $k = 0$ even though $x_0 = 0$ is neither a local minimum nor globally optimal
($F(0) = 1 > 0 \ge F^*$). -/
theorem exists_canonicalWitness_swapped_init_suboptimal :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ canonicalWitnessProblem.fullFeasible ∧
      ¬ uloContinue 0 0 ⊥ ⊤ ∧
      canonicalWitnessOracle.optReal < canonicalWitnessProblem.minPiece 0 ∧
      ¬ canonicalWitnessProblem.IsLocalMin 0 := by
  have hx0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ canonicalWitnessProblem.fullFeasible := by
    simp [MSProblem.mem_fullFeasible_iff]
  have hmin0 : canonicalWitnessProblem.minPiece 0 = 1 := by
    refine le_antisymm ?_ ?_
    · exact (canonicalWitnessProblem.minPiece_le_piece 0 0).trans_eq (by simp)
    · rw [MSProblem.le_minPiece_iff]; intro i
      fin_cases i <;> simp
  have hx_neg1 : vec1 (-1) ∈ canonicalWitnessProblem.fullFeasible := by
    rw [MSProblem.mem_fullFeasible_iff]
    exact ⟨vec1_mem_closedBall (-1) 2 (by norm_num),
      fun j ↦ by rw [canonicalWitnessProblem_constraint]; norm_num⟩
  have hopt_le0 : canonicalWitnessOracle.optReal ≤ 0 := by
    calc canonicalWitnessOracle.optReal
        ≤ canonicalWitnessProblem.minPiece (vec1 (-1)) :=
          canonicalWitnessOracle.optReal_le_minPiece hx_neg1
      _ ≤ canonicalWitnessProblem.piece 1 (vec1 (-1)) :=
          canonicalWitnessProblem.minPiece_le_piece 1 (vec1 (-1))
      _ = 0 := by simp
  refine ⟨hx0, (alg1_swapped_init_not_continue 0 0).2.1, by linarith, fun hloc ↦ ?_⟩
  obtain ⟨_, α, hα, hball⟩ := canonicalWitnessProblem.isLocalMin_iff.mp hloc
  let t : ℝ := min (α / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hα) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_α : t ≤ α := (min_le_left _ _).trans (half_le_self hα.le)
  have hxt_feas : vec1 t ∈ canonicalWitnessProblem.fullFeasible := by
    rw [MSProblem.mem_fullFeasible_iff]
    exact ⟨vec1_mem_closedBall t 2 ⟨by linarith, by linarith⟩,
      fun j ↦ by rw [canonicalWitnessProblem_constraint, vec1_apply]; linarith⟩
  have hxt_ball : vec1 t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) α :=
    vec1_mem_closedBall t α ⟨by linarith, ht_le_α⟩
  have hle := hball (vec1 t) ⟨hxt_feas, hxt_ball⟩
  have hmin_t : canonicalWitnessProblem.minPiece (vec1 t) ≤ (t - 1) ^ 2 :=
    (canonicalWitnessProblem.minPiece_le_piece 0 (vec1 t)).trans_eq (by simp)
  nlinarith

end Papers.arxiv_2412_04625
