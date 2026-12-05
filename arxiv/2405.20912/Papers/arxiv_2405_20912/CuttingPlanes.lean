module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch
Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with
Stochastic Travel Times", arXiv:2405.20912 (v1), https://arxiv.org/abs/2405.20912. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_20912/README.md. -/

public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_20912.AccelerationStrategies
import Papers.arxiv_2405_20912.MasterDominance
import Papers.arxiv_2405_20912.PricingNetwork

/-!
# Rank-1 Chvátal–Gomory Cuts, Polyhedral Closure Bridge, and Cut-Augmented Dominance

Formalization under standard Lean axioms of Section 5.6 of
Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v1`): rank-1 Chvátal–Gomory cuts (CGCs)
on the aggregated master problem, validity upon switching to the disaggregated master problem,
bridge to the canonical elementary Chvátal–Gomory closure `elemCGClosure`, Petersen's
fractional-resource pricing extension function, and cut-augmented label dominance.

## Main declarations

- `Papers.arxiv_2405_20912.cgcRouteCoeff`, `Papers.arxiv_2405_20912.cgcRHS`: repaired rank-1
  CGC column coefficient and right-hand side with negated task multipliers `-u_i` matching the
  `≥ 1` task covering constraints.
- `Papers.arxiv_2405_20912.rank1CGC_literal_counterexample`: genuine two-task binary AMP
  counterexample to the literal `+u_i` inequality displayed in Section 5.6.
- `Papers.arxiv_2405_20912.rank1CGC_valid_amp`,
  `Papers.arxiv_2405_20912.rank1CGC_valid_partitioning`,
  `Papers.arxiv_2405_20912.rank1CGC_valid_dmp_switch`,
  `Papers.arxiv_2405_20912.rank1CGC_valid_dmp_switch_partitioning`: validity of the repaired
  `-u_i` rank-1 CGC on all feasible integer AMP and DMP solutions, and validity of the `+u_i`
  rank-1 CGC under exact set partitioning on AMP and DMP.
- `Papers.arxiv_2405_20912.ampConstraintMatrix`, `Papers.arxiv_2405_20912.ampConstraintRHS`,
  `Papers.arxiv_2405_20912.mem_ampHalfspacePolyhedron_iff_isFeasibleAMPLP`,
  `Papers.arxiv_2405_20912.feasibleAMP_mem_elemCGClosure`,
  `Papers.arxiv_2405_20912.mem_elemCGClosure_satisfies_rank1CGC`: polyhedral bridge embedding
  AMP-LP into `Matrix.halfspacePolyhedron` and deriving `rank1CGC_valid_amp` from
  `elemCGClosure`.
- `Papers.arxiv_2405_20912.cgcCutWeight`, `Papers.arxiv_2405_20912.cgcNextFrac`,
  `Papers.arxiv_2405_20912.cgcPathEval`, `Papers.arxiv_2405_20912.cgc_path_telescoping`,
  `Papers.arxiv_2405_20912.routeCGCIncrements_telescoping`: Petersen fractional-resource REF and
  exact telescoping along routes using half-open interior intervals `[F_m + 1, F_{m+1}]`.
- `Papers.arxiv_2405_20912.CGCLabel`, `Papers.arxiv_2405_20912.cgcInitLabel`,
  `Papers.arxiv_2405_20912.DominatesWithCGC`, `Papers.arxiv_2405_20912.dominatesWithCGC_step`,
  `Papers.arxiv_2405_20912.cgcExtendSuffixReturn_cost_eq_ampReducedCost`,
  `Papers.arxiv_2405_20912.dominatesWithCGC_suffix`,
  `Papers.arxiv_2405_20912.dominatesWithCGC_suffix_teamRoute`: Definition 3 cut-augmented label
  dominance, reduced-cost telescoping, and suffix / `TeamRoute` soundness.

## Source correspondence

- `main.tex` (`\label{section:cutting_planes}`, `\eqref{dominance_cg:red_cost}`,
  `\eqref{dominance_cg:coefficients_leq}`, `arXiv:2405.20912v1`).

## Formalization notes

- Section 5.6 (`main.tex`, L1073): the displayed rank-1 CGC writes RHS task sum over unbound
  `i ∈ I^r` (instead of `i ∈ I`), dummy `u_{k,t}` inside the `τ` sum, and `+u_i` with `u_i ≥ 0`
  alongside `≤` on the `≥ 1` task covering constraints of the AMP. Even after replacing RHS `I^r`
  with `I` and `u_{k,t}` with `u_{k,τ}`, a binary feasible AMP solution that over-covers tasks can
  violate the `+u_i` inequality (`rank1CGC_literal_counterexample`). Negating the task multipliers
  to `-u_i` (`rank1CGC_valid_amp`, `rank1CGC_valid_dmp_switch`) or restricting to exact set
  partitioning (`rank1CGC_valid_partitioning`) restores validity; similarly, the arc-wise CGC REF
  (L1078–1079) avoids double-counting shared boundary instants `F_v^L(ω_γ)` by summing over
  `[tl, F_0]` on the start arc and `[F_v^L(ω_γ) + 1, F_{v'}^{L'}(ω_γ)]` on subsequent arcs
  (`routeCGCIncrements_telescoping`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_20912

/-! ### Repaired Rank-1 Chvátal–Gomory Cuts and Literal Counterexample -/

section Rank1CGCs

/-- Repaired rank-1 CGC column coefficient before rounding (with `-u_i`). -/
noncomputable def cgcRouteCoeff (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ) (tr : TeamRoute P M) : ℝ :=
  -(∑ i ∈ tr.route.taskSet, uTask i) +
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
      (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ

theorem cgcRouteCoeff_def (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ) (tr : TeamRoute P M) :
    cgcRouteCoeff P M uTask uWork tr =
      -(∑ i ∈ tr.route.taskSet, uTask i) +
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ := by rfl

/-- Repaired rank-1 CGC right-hand side before rounding (with `-∑_i u_i`). -/
def cgcRHS (P : TaskRoutingProblem) (uTask : Fin P.numTasks → ℝ)
    (uWork : Fin P.numSkills → ℕ → ℝ) : ℝ :=
  -(∑ i : Fin P.numTasks, uTask i) +
    ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ

theorem cgcRHS_def (P : TaskRoutingProblem) (uTask : Fin P.numTasks → ℝ)
    (uWork : Fin P.numSkills → ℕ → ℝ) :
    cgcRHS P uTask uWork =
      -(∑ i : Fin P.numTasks, uTask i) +
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ := by rfl

section CGCCounterexample

private def cgcCeProblem : TaskRoutingProblem where
  numTasks := 2; numSkills := 1; numProfiles := 1; numBins := 1
  supply := fun _ ↦ 2; supply_pos := fun _ ↦ by omega
  req := fun _ _ ↦ 1; req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ {0}; compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 1; procTime_pos := fun _ _ ↦ Nat.zero_lt_one
  earliestStart := fun _ ↦ 0; latestFinish := fun _ ↦ 5; extLatestFinish := fun _ ↦ 5
  es_le_lf := fun _ ↦ Nat.zero_le 5
  lf_le_ext := fun _ ↦ le_rfl
  weight := fun _ ↦ 1; weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 10; binSet := fun _ ↦ Finset.range 10
  binOf := fun _ ↦ 0; binSet_subset := fun _ ↦ Finset.Subset.refl _
  mem_binSet_iff := fun _ hτ b ↦ ⟨fun _ ↦ Subsingleton.elim 0 b, fun _ ↦ hτ⟩
  minServiceLevel := 1; alpha_nonneg := zero_le_one; alpha_le_one := le_rfl
  workforceQuantile := 1; gamma_nonneg := zero_le_one; gamma_le_one := le_rfl

private abbrev cgcCeTask0 : Fin cgcCeProblem.numTasks := ⟨0, by decide⟩
private abbrev cgcCeTask1 : Fin cgcCeProblem.numTasks := ⟨1, by decide⟩
private abbrev cgcCeProf0 : Fin cgcCeProblem.numProfiles := ⟨0, Nat.zero_lt_one⟩
private abbrev cgcCeSkill0 : Fin cgcCeProblem.numSkills := ⟨0, Nat.zero_lt_one⟩

private noncomputable def cgcCeTravel : StochasticTravelModel cgcCeProblem where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ _ _ ↦ FinDist.dirac 0

private lemma cgcCe_travel_distinct (b : Fin cgcCeProblem.numBins)
    {u v : cgcCeProblem.Location} (huv : u ≠ v) :
    cgcCeTravel.travelTimeDist b u v = FinDist.dirac 1 := by
  apply FinDist.ext_prob; intro n
  rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]; simp [cgcCeTravel, huv]

private lemma cgcCe_step_dirac {st : StochasticTravelModel.PathTimingState cgcCeProblem}
    {i : Fin cgcCeProblem.numTasks} (hloc : st.loc ≠ some i) {t : ℕ}
    (hdist : st.dist = FinDist.dirac t) (hq : st.qTime = t) :
    (cgcCeTravel.stepTimingState cgcCeProf0 st i).dist = FinDist.dirac (t + 2) ∧
      (cgcCeTravel.stepTimingState cgcCeProf0 st i).qTime = t + 2 := by
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.quantileTravelTime_def]
  dsimp only
  rw [cgcCe_travel_distinct _ hloc, hdist, hq,
    (by simp [cgcCeProblem] : cgcCeProblem.workforceQuantile = 1),
    FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
  refine ⟨FinDist.ext_prob fun n ↦ ?_, by simp [cgcCeProblem]⟩
  rw [FinDist.stepDist_eq_map_add, FinDist.prob_map, FinDist.support_add,
    FinDist.support_dirac, FinDist.support_dirac,
    (by ext x; simp : Finset.image₂ (· + ·) ({t} : Finset ℕ) ({1} : Finset ℕ) = {t + 1}),
    Finset.sum_singleton, FinDist.prob_add]
  simp [FinDist.prob_dirac, cgcCeProblem]

private lemma cgcCe_dirac_feas (i : Fin cgcCeProblem.numTasks) {t : ℕ} (ht : t ≤ 5) :
    SatisfiesChanceConstraint cgcCeProblem i (FinDist.dirac t) ∧
      SatisfiesExtTimeWindow cgcCeProblem i (FinDist.dirac t) := by
  have hmax : (FinDist.dirac t).maxSupport ≤ cgcCeProblem.latestFinish i := by
    rw [FinDist.maxSupport_dirac]; exact ht
  rw [satisfiesChanceConstraint_def, satisfiesExtTimeWindow_iff_forall_support,
    FinDist.cdf_eq_one_of_maxSupport_le _ hmax]
  refine ⟨by simp [cgcCeProblem], fun s hs ↦ ?_⟩
  rw [FinDist.support_dirac, Finset.mem_singleton] at hs; subst hs; exact ht

private noncomputable def cgcCeMkRoute (a b : Fin cgcCeProblem.numTasks) (hab : a ≠ b) :
    TeamRoute cgcCeProblem cgcCeTravel where
  route := ⟨[a, b], by simp⟩; profile := cgcCeProf0; leaveTime := 0
  feasible := by
    have hloc0 : (StochasticTravelModel.initTimingState cgcCeProblem 0).loc ≠ some a := by
      rw [StochasticTravelModel.initTimingState_def]; simp
    have hs0 := cgcCe_step_dirac hloc0 rfl rfl
    let st0 := cgcCeTravel.stepTimingState cgcCeProf0
      (StochasticTravelModel.initTimingState cgcCeProblem 0) a
    have hs1 := cgcCe_step_dirac (st := st0) (fun h ↦ hab (Option.some.inj h)) hs0.1 hs0.2
    rw [isFeasibleTeamRoute_def]
    refine ⟨List.nodup_cons.mpr ⟨by simp [hab], List.nodup_singleton _⟩,
      (TaskRoutingProblem.mem_routeProfiles_iff cgcCeProblem _ _).mpr
        fun _ _ ↦ Finset.mem_singleton_self _,
      ?_, fun rec hrec ↦ ?_⟩
    · rw [StochasticTravelModel.routeReturnTime_def, StochasticTravelModel.routeFinalTaskState_def]
      dsimp only; rw [StochasticTravelModel.quantileTravelTime_def]
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      change Finset.Icc 0 ((cgcCeTravel.stepTimingState cgcCeProf0 st0 b).qTime +
        (cgcCeTravel.travelTimeDist _ (some b) none).quantile cgcCeProblem.workforceQuantile) ⊆
          cgcCeProblem.horizon
      rw [hs1.2, cgcCe_travel_distinct _ (by simp),
        (by simp [cgcCeProblem] : cgcCeProblem.workforceQuantile = 1),
        FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
      intro τ hτ; rw [Finset.mem_Icc] at hτ
      change τ ∈ Finset.range 10; rw [Finset.mem_range]; omega
    · simp only [StochasticTravelModel.routeStepRecords_def,
        StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hrec
      rcases hrec with rfl | rfl
      · change SatisfiesChanceConstraint cgcCeProblem a st0.dist ∧
          SatisfiesExtTimeWindow cgcCeProblem a st0.dist
        rw [hs0.1]; exact cgcCe_dirac_feas a (by decide)
      · rw [hs1.1]; exact cgcCe_dirac_feas b (by decide)

/-- Counterexample to the literal `+u_i` rank-1 CGC inequality: on a genuine two-task AMP instance
with equal-size time bins and strictly positive travel times between distinct locations, a binary
feasible AMP solution violates the `+u_i` cut (`2 > 1`) even after replacing RHS `I^r` with `I`. -/
theorem rank1CGC_literal_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (lam : TeamRoute P M →₀ ℕ)
      (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ),
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      (∀ b₁ b₂, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      IsFeasibleAMP P M lam ∧ (∀ tr, lam tr ≤ 1) ∧
      (∀ i, 0 ≤ uTask i ∧ uTask i < 1) ∧ (∀ k τ, 0 ≤ uWork k τ ∧ uWork k τ < 1) ∧
      ((⌊∑ i : Fin P.numTasks, uTask i +
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ⌋ : ℝ) <
        lam.sum fun tr v ↦
          (⌊∑ i ∈ tr.route.taskSet, uTask i +
            ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
              (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ⌋ : ℝ) * (v : ℝ)) := by
  classical
  have h01 : cgcCeTask0 ≠ cgcCeTask1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  let r01 := cgcCeMkRoute cgcCeTask0 cgcCeTask1 h01
  let r10 := cgcCeMkRoute cgcCeTask1 cgcCeTask0 (Ne.symm h01)
  have hne : r01 ≠ r10 := fun h ↦ by
    have ht := congrArg (fun tr : TeamRoute cgcCeProblem cgcCeTravel ↦ tr.route.tasks) h
    simp only [r01, r10, cgcCeMkRoute, List.cons.injEq] at ht; exact h01 ht.1
  let lam : TeamRoute cgcCeProblem cgcCeTravel →₀ ℕ := Finsupp.single r01 1 + Finsupp.single r10 1
  let uTask : Fin cgcCeProblem.numTasks → ℝ := fun _ ↦ 1 / 2
  let uWork : Fin cgcCeProblem.numSkills → ℕ → ℝ := fun _ _ ↦ 0
  have hl01 : lam r01 = 1 := by simp [lam, hne]
  have hl10 : lam r10 = 1 := by simp [lam, Ne.symm hne]
  have hl_other : ∀ tr, tr ≠ r01 → tr ≠ r10 → lam tr = 0 := fun tr h1 h2 ↦
    by simp [lam, Ne.symm h1, Ne.symm h2]
  have hsupp : lam.support ⊆ {r01, r10} := fun tr htr ↦ by
    rw [Finsupp.mem_support_iff] at htr; rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hn; push Not at hn; exact htr (hl_other tr hn.1 hn.2)
  have hfeas : IsFeasibleAMP cgcCeProblem cgcCeTravel lam := by
    rw [isFeasibleAMP_def]; refine ⟨fun i ↦ ?_, fun k τ _ ↦ ?_⟩
    · rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp), Finset.sum_pair hne,
        hl01, hl10]
      have hi : i ∈ r01.route.taskSet := by
        rw [Route.mem_taskSet_iff]; fin_cases i <;> simp [r01, cgcCeMkRoute, cgcCeTask0, cgcCeTask1]
      simp [hi]
    · rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp), Finset.sum_pair hne,
        hl01, hl10]
      have hk : k = cgcCeSkill0 := Fin.ext (by dsimp [cgcCeProblem] at *; omega)
      subst hk
      have hsup : cgcCeProblem.cumSupply cgcCeSkill0 = 2 := by
        rw [TaskRoutingProblem.cumSupply_def,
          show (Finset.univ : Finset (Fin cgcCeProblem.numSkills)).filter
            (fun l ↦ cgcCeSkill0 ≤ l) = {cgcCeSkill0} from by
              ext l; simp [Fin.ext (by dsimp [cgcCeProblem] at *; omega : l.1 = cgcCeSkill0.1)],
          Finset.sum_singleton]; rfl
      have h1 : aggWorkforceUsage cgcCeProblem cgcCeTravel r01 cgcCeSkill0 τ ≤ 1 := by
        rw [aggWorkforceUsage_def]; split_ifs <;> simp [cgcCeProblem]
      have h2 : aggWorkforceUsage cgcCeProblem cgcCeTravel r10 cgcCeSkill0 τ ≤ 1 := by
        rw [aggWorkforceUsage_def]; split_ifs <;> simp [cgcCeProblem]
      rw [hsup]; omega
  refine ⟨cgcCeProblem, cgcCeTravel, lam, uTask, uWork,
    fun u v huv ↦ by simp [cgcCeTravel, huv], fun _ _ ↦ rfl, hfeas, fun tr ↦ ?_,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
  · by_cases h1 : tr = r01
    · rw [h1, hl01]
    · by_cases h2 : tr = r10
      · rw [h2, hl10]
      · rw [hl_other tr h1 h2]; exact Nat.zero_le 1
  · have huniv :
        (Finset.univ : Finset (Fin cgcCeProblem.numTasks)) = {cgcCeTask0, cgcCeTask1} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases i <;> simp [cgcCeTask0, cgcCeTask1]
    have hts01 : r01.route.taskSet = {cgcCeTask0, cgcCeTask1} := by
      ext i; rw [Route.mem_taskSet_iff]
      fin_cases i <;> simp [r01, cgcCeMkRoute, cgcCeTask0, cgcCeTask1]
    have hts10 : r10.route.taskSet = {cgcCeTask0, cgcCeTask1} := by
      ext i; rw [Route.mem_taskSet_iff]
      fin_cases i <;> simp [r10, cgcCeMkRoute, cgcCeTask0, cgcCeTask1]
    have hrhs : (∑ i : Fin cgcCeProblem.numTasks, uTask i) +
        ∑ k : Fin cgcCeProblem.numSkills, (cgcCeProblem.cumSupply k : ℝ) *
          ∑ τ ∈ cgcCeProblem.horizon, uWork k τ = 1 := by
      rw [huniv, Finset.sum_pair h01]; simp [uTask, uWork]; norm_num
    have hlhs :
        (lam.sum fun tr v ↦
          (⌊∑ i ∈ tr.route.taskSet, uTask i +
            ∑ k : Fin cgcCeProblem.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
              (aggWorkforceUsage cgcCeProblem cgcCeTravel tr k τ : ℝ) * uWork k τ⌋ : ℝ) *
            (v : ℝ)) = 2 := by
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp), Finset.sum_pair hne,
        hl01, hl10, hts01, hts10, Finset.sum_pair h01]
      simp [uTask, uWork]; norm_num
    change (⌊∑ i : Fin cgcCeProblem.numTasks, uTask i +
        ∑ k : Fin cgcCeProblem.numSkills, (cgcCeProblem.cumSupply k : ℝ) *
          ∑ τ ∈ cgcCeProblem.horizon, uWork k τ⌋ : ℝ) < _
    rw [hrhs, hlhs]; norm_num

end CGCCounterexample

private lemma sum_lam_taskSet_eq (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : TeamRoute P M →₀ ℕ) (uTask : Fin P.numTasks → ℝ) :
    (lam.sum fun tr v ↦ (∑ i ∈ tr.route.taskSet, uTask i) * (v : ℝ)) =
      ∑ i : Fin P.numTasks, uTask i *
        (lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then (v : ℝ) else 0) := by
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [show (∑ x : Fin P.numTasks, uTask x * if x ∈ tr.route.taskSet then (lam tr : ℝ) else 0) =
      ∑ x : Fin P.numTasks, if x ∈ tr.route.taskSet then uTask x * (lam tr : ℝ) else 0 from
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp,
    Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_lam_work_le (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : TeamRoute P M →₀ ℕ)
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)
    (uWork : Fin P.numSkills → ℕ → ℝ) (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun tr v ↦
      (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ) * (v : ℝ)) ≤
      ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ := by
  have hhor (tr : TeamRoute P M) (k : Fin P.numSkills) :
      (∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ) =
        ∑ τ ∈ P.horizon, (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ :=
    Finset.sum_subset tr.interval_subset_horizon fun τ _ hnot ↦ by
      rw [Finset.mem_Icc] at hnot
      rw [aggWorkforceUsage_of_not_mem P M hnot, Nat.cast_zero, zero_mul]
  simp only [Finsupp.sum, hhor, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun τ hτ ↦ ?_
  have hwk : ((lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v : ℕ) : ℝ) ≤
      (P.cumSupply k : ℝ) := by exact_mod_cast hwork k τ hτ
  rw [show (∑ tr ∈ lam.support, (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ * (lam tr : ℝ)) =
      uWork k τ * ((lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v : ℕ) : ℝ) from by
    simp only [Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun tr _ ↦ by push_cast; ring, mul_comm (P.cumSupply k : ℝ)]
  exact mul_le_mul_of_nonneg_left hwk (huW k τ)

private lemma rank1CGC_floor_core (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : TeamRoute P M →₀ ℕ)
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)
    (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ) (rhsT : ℝ)
    (huW : ∀ k τ, 0 ≤ uW k τ)
    (htask : (lam.sum fun tr v ↦ (∑ i ∈ tr.route.taskSet, uT i) * (v : ℝ)) ≤ rhsT) :
    (lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uT i) +
      ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ⌋ : ℝ) * (v : ℝ)) ≤
      (⌊rhsT + ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uW k τ⌋ : ℝ) := by
  have hfloor :
      (lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uT i) +
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ⌋ : ℝ) * (v : ℝ)) ≤
        (lam.sum fun tr v ↦ (∑ i ∈ tr.route.taskSet, uT i) * (v : ℝ)) +
          lam.sum fun tr v ↦ (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
            (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ) * (v : ℝ) := by
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun tr _ ↦ by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _)
  have hle := hfloor.trans (add_le_add htask (sum_lam_work_le P M lam hwork uW huW))
  let Z : ℤ := lam.sum fun tr v ↦ ⌊(∑ i ∈ tr.route.taskSet, uT i) +
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
      (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ⌋ * (v : ℤ)
  rw [← show (Z : ℝ) = lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uT i) +
      ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ⌋ : ℝ) * (v : ℝ) from by
    simp only [Z, Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]] at hle ⊢
  exact Int.cast_le.mpr (Int.le_floor.mpr hle)

/-- Repaired rank-1 Chvátal–Gomory cut valid for every feasible integer AMP solution. -/
theorem rank1CGC_valid_amp (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : TeamRoute P M →₀ ℕ) (hfeas : IsFeasibleAMP P M lam)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (huT : ∀ i, 0 ≤ uTask i) (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun tr v ↦ (⌊cgcRouteCoeff P M uTask uWork tr⌋ : ℝ) * (v : ℝ)) ≤
      (⌊cgcRHS P uTask uWork⌋ : ℝ) := by
  rcases (isFeasibleAMP_def P M lam).mp hfeas with ⟨hcov, hwork⟩
  have htask : (lam.sum fun tr v ↦ (∑ i ∈ tr.route.taskSet, -uTask i) * (v : ℝ)) ≤
      -(∑ i : Fin P.numTasks, uTask i) := by
    rw [sum_lam_taskSet_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [neg_mul, neg_le_neg_iff]
    refine le_mul_of_one_le_right (huT i) ?_
    rw [← show ((lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0 : ℕ) : ℝ) =
        lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then (v : ℝ) else 0 from by
      simp only [Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun tr _ ↦ by split_ifs <;> simp]
    exact_mod_cast hcov i
  simpa only [cgcRouteCoeff_def, cgcRHS_def, Finset.sum_neg_distrib] using
    rank1CGC_floor_core P M lam hwork (fun i ↦ -uTask i) uWork
      (-(∑ i : Fin P.numTasks, uTask i)) huW htask

/-- Under exact set partitioning, the literal `+u_i` rank-1 CGC inequality is valid on AMP. -/
theorem rank1CGC_valid_partitioning (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : TeamRoute P M →₀ ℕ)
    (hpart : ∀ i : Fin P.numTasks,
      (lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 1)
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun tr v ↦
      (⌊(∑ i ∈ tr.route.taskSet, uTask i) +
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ⌋ : ℝ) * (v : ℝ)) ≤
      (⌊(∑ i : Fin P.numTasks, uTask i) +
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ⌋ : ℝ) := by
  refine rank1CGC_floor_core P M lam hwork uTask uWork (∑ i : Fin P.numTasks, uTask i) huW ?_
  rw [sum_lam_taskSet_eq]; refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← show ((lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0 : ℕ) : ℝ) =
      lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then (v : ℝ) else 0 from by
    simp only [Finsupp.sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun tr _ ↦ by split_ifs <;> simp, hpart i, Nat.cast_one, mul_one]

private lemma sum_projectToAMP_linear (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : DisaggTeamRoute P M →₀ ℕ) (c : TeamRoute P M → ℝ) :
    ((projectToAMP P M lam).sum fun tr v ↦ c tr * (v : ℝ)) =
      lam.sum fun dtr v ↦ c dtr.teamRoute * (v : ℝ) := by
  classical
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
  simp_rw [show ∀ tr : TeamRoute P M, c tr * (projectToAMP P M lam tr : ℝ) =
      ∑ dtr : DisaggTeamRoute P M, if dtr.teamRoute = tr then c tr * (lam dtr : ℝ) else 0 from
    fun tr ↦ by
      rw [projectToAMP_apply,
        Finsupp.sum_of_support_subset lam (Finset.subset_univ _) _ (by intro _ _; simp),
        Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun dtr _ ↦ by split_ifs <;> simp]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun dtr _ ↦ ?_
  rw [Finset.sum_eq_single dtr.teamRoute]
  · simp
  · intro tr _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ dtr.teamRoute) hnot

/-- DRMP switch validity: every repaired AMP rank-1 CGC remains valid when lifted to any feasible
integer solution `lam` of the Disaggregated Master Problem. -/
theorem rank1CGC_valid_dmp_switch (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (lam : DisaggTeamRoute P M →₀ ℕ) (hfeas : IsFeasibleDMP P M lam)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (huT : ∀ i, 0 ≤ uTask i) (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun dtr v ↦
      (⌊cgcRouteCoeff P M uTask uWork dtr.teamRoute⌋ : ℝ) * (v : ℝ)) ≤
      (⌊cgcRHS P uTask uWork⌋ : ℝ) := by
  rw [← sum_projectToAMP_linear P M lam (fun tr ↦ (⌊cgcRouteCoeff P M uTask uWork tr⌋ : ℝ))]
  exact rank1CGC_valid_amp P M (projectToAMP P M lam) (isFeasibleAMP_projectToAMP P M hfeas)
    uTask uWork huT huW

/-- DRMP switch validity under exact set partitioning: the `+u_i` rank-1 CGC remains valid on any
feasible integer DMP solution covering each task exactly once. -/
theorem rank1CGC_valid_dmp_switch_partitioning (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (lam : DisaggTeamRoute P M →₀ ℕ)
    (hfeas : IsFeasibleDMP P M lam)
    (hpart : ∀ i : Fin P.numTasks,
      (lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) = 1)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun dtr v ↦
      (⌊(∑ i ∈ dtr.teamRoute.route.taskSet, uTask i) +
        ∑ k : Fin P.numSkills,
          ∑ τ ∈ Finset.Icc dtr.teamRoute.leaveTime dtr.teamRoute.returnTime,
            (aggWorkforceUsage P M dtr.teamRoute k τ : ℝ) * uWork k τ⌋ : ℝ) * (v : ℝ)) ≤
      (⌊(∑ i : Fin P.numTasks, uTask i) +
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ⌋ : ℝ) := by
  have hamp := isFeasibleAMP_projectToAMP P M hfeas
  have hpart_amp : ∀ i : Fin P.numTasks,
      ((projectToAMP P M lam).sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 1 := by
    intro i
    have hcast := sum_projectToAMP_linear P M lam
      (fun tr ↦ if i ∈ tr.route.taskSet then (1 : ℝ) else 0)
    rw [show ((projectToAMP P M lam).sum fun tr v ↦
          (if i ∈ tr.route.taskSet then (1 : ℝ) else 0) * (v : ℝ)) =
        (((projectToAMP P M lam).sum fun tr v ↦
          if i ∈ tr.route.taskSet then v else 0 : ℕ) : ℝ) from by
        simp only [Finsupp.sum, Nat.cast_sum]
        exact Finset.sum_congr rfl fun tr _ ↦ by split_ifs <;> simp,
      show (lam.sum fun dtr v ↦
          (if i ∈ dtr.teamRoute.route.taskSet then (1 : ℝ) else 0) * (v : ℝ)) =
        ((lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0 : ℕ) : ℝ) from by
        simp only [Finsupp.sum, Nat.cast_sum]
        exact Finset.sum_congr rfl fun dtr _ ↦ by split_ifs <;> simp,
      hpart i, Nat.cast_one] at hcast
    exact_mod_cast hcast
  rw [← sum_projectToAMP_linear P M lam (fun tr ↦
    (⌊(∑ i ∈ tr.route.taskSet, uTask i) +
      ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ⌋ : ℝ))]
  exact rank1CGC_valid_partitioning P M (projectToAMP P M lam) hpart_amp
    ((isFeasibleAMP_def P M _).mp hamp).2 uTask uWork huW

/-! #### Canonical Carrier Bridge to `ChvatalGomory` -/

/-- Row index type for the AMP-LP constraint matrix. -/
abbrev ampRowIndex (P : TaskRoutingProblem) (M : StochasticTravelModel P) : Type :=
  TeamRoute P M ⊕ Fin P.numTasks ⊕ (Fin P.numSkills × ↥P.horizon)

/-- Integer constraint matrix `A` for the AMP-LP system `A *ᵥ x ≤ b`. -/
noncomputable def ampConstraintMatrix (P : TaskRoutingProblem) (M : StochasticTravelModel P) :
    Matrix (ampRowIndex P M) (TeamRoute P M) ℤ :=
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  Matrix.of fun row tr ↦
    match row with
    | Sum.inl tr₀ => if tr = tr₀ then -1 else 0
    | Sum.inr (Sum.inl i) => if i ∈ tr.route.taskSet then -1 else 0
    | Sum.inr (Sum.inr (k, τ)) => (aggWorkforceUsage P M tr k τ.1 : ℤ)

/-- Integer right-hand side `b` for the AMP-LP system `A *ᵥ x ≤ b`. -/
def ampConstraintRHS (P : TaskRoutingProblem) (M : StochasticTravelModel P) :
    ampRowIndex P M → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr (k, _)) => (P.cumSupply k : ℤ)

/-- The half-space polyhedron of `(ampConstraintMatrix, ampConstraintRHS)` is `IsFeasibleAMPLP`. -/
theorem mem_ampHalfspacePolyhedron_iff_isFeasibleAMPLP (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) [Fintype (TeamRoute P M)] (x : TeamRoute P M → ℝ) :
    x ∈ ((ampConstraintMatrix P M).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦ (ampConstraintRHS P M r : ℝ)) ↔
      IsFeasibleAMPLP P M (Finsupp.equivFunOnFinite.symm x) := by
  classical
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  rw [Matrix.mem_halfspacePolyhedron_iff, isFeasibleAMPLP_def]
  simp only [Pi.le_def, Matrix.mulVec, dotProduct, Matrix.map_apply, Sum.forall,
    Prod.forall, Subtype.forall]
  have hsingle (tr : TeamRoute P M) :
      (∑ tr' : TeamRoute P M,
        ((ampConstraintMatrix P M (Sum.inl tr) tr' : ℤ) : ℝ) * x tr') = -x tr := by
    rw [Finset.sum_eq_single tr]
    · simp [ampConstraintMatrix]
    · intro b _ hb; simp [ampConstraintMatrix, hb]
    · simp
  have hcov_sum (i : Fin P.numTasks) :
      (∑ tr : TeamRoute P M,
        ((ampConstraintMatrix P M (Sum.inr (Sum.inl i)) tr : ℤ) : ℝ) * x tr) =
        -(∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then x tr else 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun tr _ ↦ by
      simp only [ampConstraintMatrix, Matrix.of_apply]; split_ifs <;> simp
  have hsup_cov (i : Fin P.numTasks) :
      ((Finsupp.equivFunOnFinite.symm x).sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) =
        ∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then x tr else 0 :=
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  have hsup_wk (k : Fin P.numSkills) (τ : ℕ) :
      ((Finsupp.equivFunOnFinite.symm x).sum fun tr v ↦
        (aggWorkforceUsage P M tr k τ : ℝ) * v) =
        ∑ tr : TeamRoute P M, (aggWorkforceUsage P M tr k τ : ℝ) * x tr :=
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  refine ⟨fun ⟨hnn, hcov, hwk⟩ ↦ ⟨fun tr ↦ ?_, fun i ↦ ?_, fun k τ hτ ↦ ?_⟩,
      fun ⟨hnn, hcov, hwk⟩ ↦ ⟨fun tr ↦ ?_, fun i ↦ ?_, fun k τ hτ ↦ ?_⟩⟩
  · have htr := hnn tr; rwa [hsingle, ampConstraintRHS, Int.cast_zero, neg_nonpos] at htr
  · have hi := hcov i
    rw [hcov_sum, ampConstraintRHS, Int.cast_neg, Int.cast_one, neg_le_neg_iff] at hi
    rwa [hsup_cov]
  · rw [hsup_wk]; simpa [ampConstraintMatrix, ampConstraintRHS] using hwk k τ hτ
  · rw [hsingle, ampConstraintRHS, Int.cast_zero, neg_nonpos]; exact hnn tr
  · rw [hcov_sum, ampConstraintRHS, Int.cast_neg, Int.cast_one, neg_le_neg_iff, ← hsup_cov]
    exact hcov i
  · have h := hwk k τ hτ; rw [hsup_wk] at h; simpa [ampConstraintMatrix, ampConstraintRHS] using h

/-- Every feasible integer AMP solution induces an integer point in `elemCGClosure`. -/
theorem feasibleAMP_mem_elemCGClosure (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    [Fintype (TeamRoute P M)] (lam : TeamRoute P M →₀ ℕ) (hfeas : IsFeasibleAMP P M lam) :
    (fun tr : TeamRoute P M ↦ (lam tr : ℝ)) ∈
      elemCGClosure (((ampConstraintMatrix P M).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦ (ampConstraintRHS P M r : ℝ))) := by
  apply inter_intPoints_subset_elemCGClosure
  refine ⟨?_, intCast_mem_intPoints (fun tr ↦ (lam tr : ℤ))⟩
  rw [mem_ampHalfspacePolyhedron_iff_isFeasibleAMPLP, isFeasibleAMPLP_def]
  rcases (isFeasibleAMP_def P M lam).mp hfeas with ⟨hcov, hwork⟩
  refine ⟨fun tr ↦ by simp, fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
  · have hc := hcov i
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)] at hc
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), ← show
        ((∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then lam tr else 0 : ℕ) : ℝ) =
        ∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then
          (Finsupp.equivFunOnFinite.symm (fun tr ↦ (lam tr : ℝ))) tr else 0 from by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun tr _ ↦ by split_ifs <;> simp]
    exact_mod_cast hc
  · have hw := hwork k τ hτ
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)] at hw
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), ← show
        ((∑ tr : TeamRoute P M, aggWorkforceUsage P M tr k τ * lam tr : ℕ) : ℝ) =
        ∑ tr : TeamRoute P M, (aggWorkforceUsage P M tr k τ : ℝ) *
          (Finsupp.equivFunOnFinite.symm (fun tr ↦ (lam tr : ℝ))) tr from by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun tr _ ↦ by simp]
    exact_mod_cast hw

/-- Every point in `elemCGClosure` of the AMP-LP polyhedron satisfies the repaired rank-1 CGC. -/
theorem mem_elemCGClosure_satisfies_rank1CGC (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) [Fintype (TeamRoute P M)] {x : TeamRoute P M → ℝ}
    (hx : x ∈ elemCGClosure (((ampConstraintMatrix P M).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun r ↦ (ampConstraintRHS P M r : ℝ))))
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (huT : ∀ i, 0 ≤ uTask i) (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (∑ tr : TeamRoute P M, (⌊cgcRouteCoeff P M uTask uWork tr⌋ : ℝ) * x tr) ≤
      (⌊cgcRHS P uTask uWork⌋ : ℝ) := by
  classical
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  rw [← (ampConstraintMatrix P M).cgClosure_eq_elemCGClosure (ampConstraintRHS P M)] at hx
  have hmem := (Matrix.mem_cgClosure_iff.mp hx).2
  let u : ampRowIndex P M → ℝ := fun row ↦ match row with
    | Sum.inl tr => Int.fract (cgcRouteCoeff P M uTask uWork tr)
    | Sum.inr (Sum.inl i) => uTask i
    | Sum.inr (Sum.inr (k, τ)) => uWork k τ.1
  let c : TeamRoute P M → ℤ := fun tr ↦ ⌊cgcRouteCoeff P M uTask uWork tr⌋
  have hu_nn : 0 ≤ u := by
    rintro (tr | i | ⟨k, τ⟩); exacts [Int.fract_nonneg _, huT i, huW k τ.1]
  have hAu : ((ampConstraintMatrix P M).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = fun tr ↦ (c tr : ℝ) := by
    ext tr
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl : (∑ tr₀ : TeamRoute P M,
        ((ampConstraintMatrix P M (Sum.inl tr₀) tr : ℤ) : ℝ) * u (Sum.inl tr₀)) =
        -Int.fract (cgcRouteCoeff P M uTask uWork tr) := by
      rw [Finset.sum_eq_single tr]
      · simp [ampConstraintMatrix, u]
      · intro tr₀ _ hne; simp [ampConstraintMatrix, Ne.symm hne]
      · simp
    have htask : (∑ i : Fin P.numTasks,
        ((ampConstraintMatrix P M (Sum.inr (Sum.inl i)) tr : ℤ) : ℝ) * u (Sum.inr (Sum.inl i))) =
        -(∑ i ∈ tr.route.taskSet, uTask i) := by
      simp_rw [show ∀ i : Fin P.numTasks,
          ((ampConstraintMatrix P M (Sum.inr (Sum.inl i)) tr : ℤ) : ℝ) * u (Sum.inr (Sum.inl i)) =
            if i ∈ tr.route.taskSet then -uTask i else 0 from fun i ↦ by
        simp only [ampConstraintMatrix, Matrix.of_apply, u]; split_ifs <;> simp,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
    have hwork : (∑ k : Fin P.numSkills, ∑ τ : ↥P.horizon,
        ((ampConstraintMatrix P M (Sum.inr (Sum.inr (k, τ))) tr : ℤ) : ℝ) *
          u (Sum.inr (Sum.inr (k, τ)))) =
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [show ∀ τ : ↥P.horizon,
          ((ampConstraintMatrix P M (Sum.inr (Sum.inr (k, τ))) tr : ℤ) : ℝ) *
            u (Sum.inr (Sum.inr (k, τ))) =
          (aggWorkforceUsage P M tr k τ.1 : ℝ) * uWork k τ.1 from fun τ ↦ by
        simp [ampConstraintMatrix, u]]
      rw [Finset.sum_coe_sort P.horizon (fun τ ↦ (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ)]
      refine (Finset.sum_subset tr.interval_subset_horizon fun τ _ hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hnot
      rw [aggWorkforceUsage_of_not_mem P M hnot, Nat.cast_zero, zero_mul]
    rw [hinl, htask, hwork, ← cgcRouteCoeff_def]
    linarith [Int.floor_add_fract (cgcRouteCoeff P M uTask uWork tr)]
  have hub : u ⬝ᵥ (fun r ↦ (ampConstraintRHS P M r : ℝ)) = cgcRHS P uTask uWork := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h2 : (∑ k : Fin P.numSkills, ∑ τ : ↥P.horizon,
        u (Sum.inr (Sum.inr (k, τ))) * (ampConstraintRHS P M (Sum.inr (Sum.inr (k, τ))) : ℝ)) =
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [show ∀ τ : ↥P.horizon,
          u (Sum.inr (Sum.inr (k, τ))) * (ampConstraintRHS P M (Sum.inr (Sum.inr (k, τ))) : ℝ) =
          (P.cumSupply k : ℝ) * uWork k τ.1 from fun τ ↦ by
        simp [ampConstraintRHS, u, mul_comm]]
      rw [Finset.sum_coe_sort P.horizon (fun τ ↦ (P.cumSupply k : ℝ) * uWork k τ), Finset.mul_sum]
    rw [h2]; simp [ampConstraintRHS, u, Finset.sum_neg_distrib, cgcRHS_def]
  have hcut := hmem u c hu_nn hAu
  rw [hub] at hcut
  simpa [dotProduct, c] using hcut

/-! #### Petersen Fractional-Resource REF and Cut-Augmented Dominance -/

/-- Integer cut weight $\lfloor T + \mathrm{inc} \rfloor$ extracted along one CGC step. -/
noncomputable def cgcCutWeight (T inc : ℝ) : ℤ := ⌊T + inc⌋

theorem cgcCutWeight_def (T inc : ℝ) : cgcCutWeight T inc = ⌊T + inc⌋ := by rfl

/-- Updated fractional CGC resource $\mathrm{fract}(T + \mathrm{inc}) \in [0, 1)$. -/
noncomputable def cgcNextFrac (T inc : ℝ) : ℝ := Int.fract (T + inc)

theorem cgcNextFrac_def (T inc : ℝ) : cgcNextFrac T inc = Int.fract (T + inc) := by rfl

/-- Range invariant `cgcNextFrac T inc ∈ [0, 1)`. -/
theorem cgcNextFrac_mem_Ico (T inc : ℝ) : 0 ≤ cgcNextFrac T inc ∧ cgcNextFrac T inc < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Accumulated integer CGC weights and final fractional resource along a list of increments. -/
noncomputable def cgcPathEval (init : ℝ) : List ℝ → ℤ × ℝ
  | [] => (0, init)
  | inc :: rest =>
    let res := cgcPathEval (cgcNextFrac init inc) rest
    (cgcCutWeight init inc + res.1, res.2)

@[simp] theorem cgcPathEval_nil (init : ℝ) : cgcPathEval init [] = (0, init) := by rfl

@[simp] theorem cgcPathEval_cons (init inc : ℝ) (rest : List ℝ) :
    cgcPathEval init (inc :: rest) =
      let res := cgcPathEval (cgcNextFrac init inc) rest
      (cgcCutWeight init inc + res.1, res.2) := by rfl

/-- Exact telescoping of Petersen's fractional-resource REF for `0 ≤ init < 1`. -/
theorem cgc_path_telescoping (init : ℝ) (h0 : 0 ≤ init) (h1 : init < 1) (incs : List ℝ) :
    (cgcPathEval init incs).1 = ⌊init + incs.sum⌋ ∧
      (cgcPathEval init incs).2 = Int.fract (init + incs.sum) := by
  induction incs generalizing init with
  | nil =>
    simp only [cgcPathEval_nil, List.sum_nil, add_zero]
    exact ⟨(Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩).symm, (Int.fract_eq_self.mpr ⟨h0, h1⟩).symm⟩
  | cons inc rest ih =>
    simp only [cgcPathEval_cons, List.sum_cons]
    have hm := cgcNextFrac_mem_Ico init inc
    obtain ⟨ih_q, ih_T⟩ := ih (cgcNextFrac init inc) hm.1 hm.2
    rw [ih_q, ih_T, cgcNextFrac_def, cgcCutWeight_def]
    have hs : Int.fract (init + inc) + rest.sum =
        (init + (inc + rest.sum)) + ((-⌊init + inc⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]; ring
    rw [hs, Int.floor_add_intCast, Int.fract_add_intCast]
    exact ⟨by ring, rfl⟩

/-- Zero-initialized specialization of `cgc_path_telescoping`. -/
theorem cgc_path_telescoping_zero (incs : List ℝ) :
    (cgcPathEval 0 incs).1 = ⌊incs.sum⌋ ∧ (cgcPathEval 0 incs).2 = Int.fract incs.sum := by
  simpa using cgc_path_telescoping 0 le_rfl zero_lt_one incs

/-- Arc-wise CGC increment evaluation over a list of `TaskStepRecord`s using `[prevTau, qTime]`. -/
noncomputable def evalCGCIncrements {P : TaskRoutingProblem}
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (req : Fin P.numSkills → ℕ) (retTime : ℕ) :
    ℕ → List (StochasticTravelModel.TaskStepRecord P) → List ℝ
  | prevTau, [] =>
    [∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau retTime, (req k : ℝ) * uWork k τ]
  | prevTau, rec :: rest =>
    (-uTask rec.task +
      ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau rec.qTime, (req k : ℝ) * uWork k τ) ::
      evalCGCIncrements uTask uWork req retTime (rec.qTime + 1) rest

/-- Repaired arc-wise CGC increment list along a `TeamRoute` using `[tl, F_0]`,
`[F_m + 1, F_{m+1}]`, and `[F_{last} + 1, tr]` to avoid double-counting shared endpoints. -/
noncomputable def routeCGCIncrements (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (tr : TeamRoute P M) : List ℝ :=
  evalCGCIncrements uTask uWork (P.req tr.profile) tr.returnTime tr.leaveTime
    (M.routeStepRecords tr.route tr.profile tr.leaveTime)

private lemma evalCGCIncrements_sum {P : TaskRoutingProblem}
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ)
    (req : Fin P.numSkills → ℕ) (retTime : ℕ) :
    ∀ (prevTau : ℕ) (recs : List (StochasticTravelModel.TaskStepRecord P)),
      (∀ rec ∈ recs, prevTau ≤ rec.qTime ∧ rec.qTime ≤ retTime) →
      (recs.map StochasticTravelModel.TaskStepRecord.qTime).Pairwise (· < ·) →
      (evalCGCIncrements uTask uWork req retTime prevTau recs).sum =
        -(recs.map (fun rec ↦ uTask rec.task)).sum +
          ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau retTime, (req k : ℝ) * uWork k τ := by
  intro prevTau recs
  induction recs generalizing prevTau with
  | nil => intro _ _; simp [evalCGCIncrements]
  | cons rec rest ih =>
    intro hb hp; simp only [List.map_cons, List.pairwise_cons] at hp
    have hrec := hb rec (List.mem_cons_self ..)
    rw [evalCGCIncrements, List.sum_cons, ih (rec.qTime + 1)
      (fun r hr ↦ ⟨hp.1 r.qTime (List.mem_map_of_mem hr), (hb r (List.mem_cons_of_mem _ hr)).2⟩)
      hp.2, List.map_cons, List.sum_cons]
    have hu : Finset.Icc prevTau rec.qTime ∪ Finset.Icc (rec.qTime + 1) retTime =
        Finset.Icc prevTau retTime := by
      ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hsplit :
        (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau rec.qTime, (req k : ℝ) * uWork k τ) +
          ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (rec.qTime + 1) retTime,
            (req k : ℝ) * uWork k τ =
          ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau retTime, (req k : ℝ) * uWork k τ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun τ h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega), hu]
    linarith

private lemma sum_taskSet_eq_list_of_nodup {n : ℕ} (f : Fin n → ℝ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (s : Finset (Fin n)), (∀ x, x ∈ s ↔ x ∈ l) →
      (∑ i ∈ s, f i) = (l.map f).sum := by
  intro l; induction l with
  | nil =>
    intro _ s hs
    have hemp : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by simpa using (hs x).mp hx
    subst hemp; simp
  | cons hd tl ih =>
    intro hnd s hs; rw [List.nodup_cons] at hnd
    rw [← Finset.insert_erase ((hs hd).mpr (List.mem_cons_self ..)),
      Finset.sum_insert (Finset.notMem_erase hd s), List.map_cons, List.sum_cons]
    refine congrArg (_ + ·) (ih hnd.2 (s.erase hd) fun x ↦ ?_)
    rw [Finset.mem_erase, hs x, List.mem_cons]
    exact ⟨fun ⟨hne, hm⟩ ↦ hm.resolve_left hne, fun hm ↦ ⟨fun h ↦ hnd.1 (h ▸ hm), Or.inr hm⟩⟩

/-- Repaired arc-wise CGC increments telescope to `⌊cgcRouteCoeff P M uTask uWork tr⌋`. -/
theorem routeCGCIncrements_telescoping (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ) (tr : TeamRoute P M) :
    (cgcPathEval 0 (routeCGCIncrements P M uTask uWork tr)).1 =
      ⌊cgcRouteCoeff P M uTask uWork tr⌋ := by
  rw [(cgc_path_telescoping_zero _).1, routeCGCIncrements]; congr 1
  obtain ⟨_, hbounds, hchain⟩ := routeStepRecords_qTime_ordered P M tr
  rw [evalCGCIncrements_sum uTask uWork (P.req tr.profile) tr.returnTime tr.leaveTime _
    (fun rec hr ↦ ⟨(hbounds rec hr).1.le, (hbounds rec hr).2⟩)
    (List.isChain_iff_pairwise.mp hchain)]
  have hm := M.evalTaskSteps_tasks_map tr.profile
    (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
  have htask_sum :
      ((M.routeStepRecords tr.route tr.profile tr.leaveTime).map
        (fun rec ↦ uTask rec.task)).sum = ∑ i ∈ tr.route.taskSet, uTask i := by
    rw [show ((M.routeStepRecords tr.route tr.profile tr.leaveTime).map
        (fun rec ↦ uTask rec.task)) = tr.route.tasks.map uTask from by rw [← hm, List.map_map]; rfl]
    exact (sum_taskSet_eq_list_of_nodup uTask tr.route.tasks
      ((tr.route.isElementary_def).mp tr.isElementary) tr.route.taskSet
      (Route.mem_taskSet_iff tr.route)).symm
  have hwork_sum :
      (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (P.req tr.profile k : ℝ) * uWork k τ) =
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ hτ ↦ by
      rw [Finset.mem_Icc] at hτ; rw [aggWorkforceUsage_of_mem P M hτ.1 hτ.2]
  rw [htask_sum, hwork_sum, cgcRouteCoeff_def]

/-- Pricing label augmented with Petersen fractional CGC resources $T_{v,g} \in [0, 1)$. -/
@[ext]
structure CGCLabel (P : TaskRoutingProblem) (ι : Type*) where
  /-- Depot leave time $\mathrm{tl}^L$. -/
  leaveTime : ℕ
  /-- Working profile $q \in \mathcal{Q}$. -/
  profile : Fin P.numProfiles
  /-- Partial task sequence visited from the depot. -/
  path : List (Fin P.numTasks)
  /-- Current terminal location, finish-time distribution, and $\omega_\gamma$-finish time. -/
  timing : StochasticTravelModel.PathTimingState P
  /-- Task availability resources $T_{v,i}^{\mathrm{perf}}$. -/
  perf : Fin P.numTasks → ℕ
  /-- Accumulated reduced cost $T_v^{\mathrm{cost}}$ including CGC dual penalties. -/
  cost : ℝ
  /-- Fractional CGC resources $T_{v,g} \in [0, 1)$ indexed by `g : ι`. -/
  cgcRes : ι → ℝ
  /-- Nonnegativity $0 \le T_{v,g}$. -/
  cgcRes_nonneg : ∀ g, 0 ≤ cgcRes g
  /-- Upper bound $T_{v,g} < 1$. -/
  cgcRes_lt_one : ∀ g, cgcRes g < 1

/-- Initial `CGCLabel` at the depot `d` for working profile `q` and depot leave time `tl`. -/
noncomputable def cgcInitLabel (P : TaskRoutingProblem) {ι : Type*}
    (q : Fin P.numProfiles) (tl : ℕ) : CGCLabel P ι where
  leaveTime := tl
  profile := q
  path := []
  timing := StochasticTravelModel.initTimingState P tl
  perf := fun _ ↦ 1
  cost := 0
  cgcRes := fun _ ↦ 0
  cgcRes_nonneg := fun _ ↦ le_rfl
  cgcRes_lt_one := fun _ ↦ zero_lt_one

/-- Arc reduced-cost increment (excluding CGC dual penalties) from `st` to task `j`. -/
noncomputable def cgcArcReducedCostInc (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks) : ℝ :=
  let st' := M.stepTimingState q st j
  let prevTau := match st.loc with | none => st.qTime | some _ => st.qTime + 1
  taskExpectedCost P j st'.dist - dual.mu j -
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau st'.qTime, dual.delta k τ * (P.req q k : ℝ)

/-- Extension of a `CGCLabel` along an arc to task `j`. -/
noncomputable def cgcExtendTask {P : TaskRoutingProblem} (M : StochasticTravelModel P) {ι : Type*}
    (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L : CGCLabel P ι) (j : Fin P.numTasks) : CGCLabel P ι :=
  let st' := M.stepTimingState L.profile L.timing j
  let prevTau := match L.timing.loc with | none => L.timing.qTime | some _ => L.timing.qTime + 1
  let inc : ι → ℝ := fun g ↦
    -uTask g j + ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau st'.qTime,
      (P.req L.profile k : ℝ) * uWork g k τ
  { leaveTime := L.leaveTime, profile := L.profile, path := L.path ++ [j], timing := st',
    perf := Function.update L.perf j 0,
    cost := L.cost + cgcArcReducedCostInc P M dual L.profile L.timing j +
      ∑ g ∈ G, (cgcCutWeight (L.cgcRes g) (inc g) : ℝ) * psi g,
    cgcRes := fun g ↦ cgcNextFrac (L.cgcRes g) (inc g),
    cgcRes_nonneg := fun g ↦ (cgcNextFrac_mem_Ico (L.cgcRes g) (inc g)).1,
    cgcRes_lt_one := fun g ↦ (cgcNextFrac_mem_Ico (L.cgcRes g) (inc g)).2 }

/-- Extension of a `CGCLabel` along the final return arc `(v, d)` to the depot. -/
noncomputable def cgcExtendReturn {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uWork : ι → Fin P.numSkills → ℕ → ℝ) (L : CGCLabel P ι) : CGCLabel P ι :=
  let retTime := L.timing.qTime +
    M.quantileTravelTime (P.binOf L.timing.dist.median) L.timing.loc none
  let prevTau := L.timing.qTime + 1
  let inc : ι → ℝ := fun g ↦
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau retTime, (P.req L.profile k : ℝ) * uWork g k τ
  { leaveTime := L.leaveTime, profile := L.profile, path := L.path,
    timing := ⟨none, L.timing.dist, retTime⟩,
    perf := L.perf,
    cost := L.cost - (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau retTime,
        dual.delta k τ * (P.req L.profile k : ℝ)) +
      ∑ g ∈ G, (cgcCutWeight (L.cgcRes g) (inc g) : ℝ) * psi g,
    cgcRes := fun g ↦ cgcNextFrac (L.cgcRes g) (inc g),
    cgcRes_nonneg := fun g ↦ (cgcNextFrac_mem_Ico (L.cgcRes g) (inc g)).1,
    cgcRes_lt_one := fun g ↦ (cgcNextFrac_mem_Ico (L.cgcRes g) (inc g)).2 }

/-- The index set $\mathcal{G}^{>} = \{g \in \mathcal{G} : T^1_{v,g} > T^2_{v,g}\}$. -/
noncomputable def cgcGtSet {P : TaskRoutingProblem} {ι : Type*} (G : Finset ι)
    (L₁ L₂ : CGCLabel P ι) : Finset ι :=
  @Finset.filter _ (fun g ↦ L₂.cgcRes g < L₁.cgcRes g) (Classical.decPred _) G

@[simp, grind =]
theorem mem_cgcGtSet_iff {P : TaskRoutingProblem} {ι : Type*} (G : Finset ι)
    (L₁ L₂ : CGCLabel P ι) (g : ι) :
    g ∈ cgcGtSet G L₁ L₂ ↔ g ∈ G ∧ L₂.cgcRes g < L₁.cgcRes g := by
  rw [cgcGtSet, @Finset.mem_filter]

/-- Cut-augmented label dominance: `L₁` dominates `L₂` with active CGCs `G` and nonnegative cut
duals `psi` when standard resource/stochastic dominance holds together with the CGC penalty bound
$T_v^{1,\mathrm{cost}} + \sum_{g \in \mathcal{G}^{>}} \psi_g \le T_v^{2,\mathrm{cost}}$ and
$T_{v,g}^1 \le T_{v,g}^2$ outside $\mathcal{G}^{>}$. -/
def DominatesWithCGC {P : TaskRoutingProblem} {ι : Type*} (G : Finset ι) (psi : ι → ℝ)
    (L₁ L₂ : CGCLabel P ι) : Prop :=
  L₁.profile = L₂.profile ∧ L₁.timing.loc = L₂.timing.loc ∧
    (∀ i : Fin P.numTasks, L₂.perf i ≤ L₁.perf i) ∧
    FinDist.FsdLe L₁.timing.dist L₂.timing.dist ∧
    L₁.timing.dist.median = L₂.timing.dist.median ∧ L₁.timing.qTime = L₂.timing.qTime ∧
    L₁.cost + ∑ g ∈ cgcGtSet G L₁ L₂, psi g ≤ L₂.cost ∧
    (∀ g ∈ G, g ∉ cgcGtSet G L₁ L₂ → L₁.cgcRes g ≤ L₂.cgcRes g)

theorem dominatesWithCGC_def {P : TaskRoutingProblem} {ι : Type*} (G : Finset ι) (psi : ι → ℝ)
    (L₁ L₂ : CGCLabel P ι) :
    DominatesWithCGC G psi L₁ L₂ =
      (L₁.profile = L₂.profile ∧ L₁.timing.loc = L₂.timing.loc ∧
        (∀ i : Fin P.numTasks, L₂.perf i ≤ L₁.perf i) ∧
        FinDist.FsdLe L₁.timing.dist L₂.timing.dist ∧
        L₁.timing.dist.median = L₂.timing.dist.median ∧ L₁.timing.qTime = L₂.timing.qTime ∧
        L₁.cost + ∑ g ∈ cgcGtSet G L₁ L₂, psi g ≤ L₂.cost ∧
        (∀ g ∈ G, g ∉ cgcGtSet G L₁ L₂ → L₁.cgcRes g ≤ L₂.cgcRes g)) := by rfl

/-- Exact single-step Petersen CGC identity for `T₁, T₂ ∈ [0, 1)` and increment `δ`. -/
theorem cgc_step_penalty_identity {T₁ T₂ : ℝ} (h10 : 0 ≤ T₁) (h11 : T₁ < 1)
    (h20 : 0 ≤ T₂) (h21 : T₂ < 1) (δ : ℝ) :
    (⌊T₁ + δ⌋ : ℝ) + (if Int.fract (T₂ + δ) < Int.fract (T₁ + δ) then (1 : ℝ) else 0) =
      (⌊T₂ + δ⌋ : ℝ) + (if T₂ < T₁ then (1 : ℝ) else 0) := by
  set A := T₁ + δ; set B := T₂ + δ
  have hA := Int.floor_add_fract A; have hB := Int.floor_add_fract B
  have hfA0 := Int.fract_nonneg A; have hfA1 := Int.fract_lt_one A
  have hfB0 := Int.fract_nonneg B; have hfB1 := Int.fract_lt_one B
  have hlt_z : -2 < ⌊A⌋ - ⌊B⌋ :=
    Int.cast_lt.mp (by push_cast; linarith : ((-2 : ℤ) : ℝ) < ((⌊A⌋ - ⌊B⌋ : ℤ) : ℝ))
  have hgt_z : ⌊A⌋ - ⌊B⌋ < 2 :=
    Int.cast_lt.mp (by push_cast; linarith : ((⌊A⌋ - ⌊B⌋ : ℤ) : ℝ) < ((2 : ℤ) : ℝ))
  rcases (by omega : ⌊A⌋ - ⌊B⌋ = -1 ∨ ⌊A⌋ - ⌊B⌋ = 0 ∨ ⌊A⌋ - ⌊B⌋ = 1) with hk | hk | hk
  · have hcast : (⌊A⌋ : ℝ) - (⌊B⌋ : ℝ) = -1 := by exact_mod_cast hk
    simp only [show Int.fract B < Int.fract A by linarith,
      show ¬ (T₂ < T₁) by linarith, ↓reduceIte]; linarith
  · have hcast : (⌊A⌋ : ℝ) - (⌊B⌋ : ℝ) = 0 := by exact_mod_cast hk
    by_cases hT : T₂ < T₁
    · simp only [show Int.fract B < Int.fract A by linarith, hT, ↓reduceIte]; linarith
    · simp only [show ¬ (Int.fract B < Int.fract A) by linarith, hT, ↓reduceIte]; linarith
  · have hcast : (⌊A⌋ : ℝ) - (⌊B⌋ : ℝ) = 1 := by exact_mod_cast hk
    simp only [show ¬ (Int.fract B < Int.fract A) by linarith,
      show T₂ < T₁ by linarith, ↓reduceIte]; linarith

private lemma cgc_sum_step_ineq {P : TaskRoutingProblem} {ι : Type*} (G : Finset ι)
    (psi : ι → ℝ) (L₁ L₂ : CGCLabel P ι) (inc : ι → ℝ) :
    L₁.cost + (∑ g ∈ G, (cgcCutWeight (L₁.cgcRes g) (inc g) : ℝ) * psi g) +
        (∑ g ∈ @Finset.filter _ (fun g ↦ cgcNextFrac (L₂.cgcRes g) (inc g) <
          cgcNextFrac (L₁.cgcRes g) (inc g)) (Classical.decPred _) G, psi g) =
      L₂.cost + (∑ g ∈ G, (cgcCutWeight (L₂.cgcRes g) (inc g) : ℝ) * psi g) +
        (L₁.cost + ∑ g ∈ cgcGtSet G L₁ L₂, psi g - L₂.cost) := by
  have h1 :
      (∑ g ∈ @Finset.filter _ (fun g ↦ cgcNextFrac (L₂.cgcRes g) (inc g) <
          cgcNextFrac (L₁.cgcRes g) (inc g)) (Classical.decPred _) G, psi g) =
        ∑ g ∈ G, (if cgcNextFrac (L₂.cgcRes g) (inc g) <
          cgcNextFrac (L₁.cgcRes g) (inc g) then (1 : ℝ) else 0) * psi g := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring
  have h2 : (∑ g ∈ cgcGtSet G L₁ L₂, psi g) =
      ∑ g ∈ G, (if L₂.cgcRes g < L₁.cgcRes g then (1 : ℝ) else 0) * psi g := by
    rw [cgcGtSet, Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring
  have hid :
      (∑ g ∈ G, (cgcCutWeight (L₁.cgcRes g) (inc g) : ℝ) * psi g) +
        (∑ g ∈ G, (if cgcNextFrac (L₂.cgcRes g) (inc g) <
          cgcNextFrac (L₁.cgcRes g) (inc g) then (1 : ℝ) else 0) * psi g) =
        (∑ g ∈ G, (cgcCutWeight (L₂.cgcRes g) (inc g) : ℝ) * psi g) +
          ∑ g ∈ G, (if L₂.cgcRes g < L₁.cgcRes g then (1 : ℝ) else 0) * psi g := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← add_mul, ← add_mul]
    exact congrArg (· * psi g) (cgc_step_penalty_identity (L₁.cgcRes_nonneg g)
      (L₁.cgcRes_lt_one g) (L₂.cgcRes_nonneg g) (L₂.cgcRes_lt_one g) (inc g))
  rw [h1, h2]; linarith

private lemma cgcExtendTask_step_aux {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    {L₁ L₂ : CGCLabel P ι} (j : Fin P.numTasks)
    (hprof : L₁.profile = L₂.profile) (hloc : L₁.timing.loc = L₂.timing.loc)
    (hperf : ∀ i : Fin P.numTasks, L₂.perf i ≤ L₁.perf i)
    (hq : L₁.timing.qTime = L₂.timing.qTime)
    (htq : M.quantileTravelTime (P.binOf L₁.timing.dist.median) L₁.timing.loc (some j) =
      M.quantileTravelTime (P.binOf L₂.timing.dist.median) L₂.timing.loc (some j))
    (hfsd' : FinDist.FsdLe (M.stepTimingState L₁.profile L₁.timing j).dist
      (M.stepTimingState L₂.profile L₂.timing j).dist)
    (hcost : L₁.cost + ∑ g ∈ cgcGtSet G L₁ L₂, psi g ≤ L₂.cost) :
    let L₁' := cgcExtendTask M dual G psi uTask uWork L₁ j
    let L₂' := cgcExtendTask M dual G psi uTask uWork L₂ j
    L₁'.profile = L₂'.profile ∧ L₁'.timing.loc = L₂'.timing.loc ∧
      (∀ i : Fin P.numTasks, L₂'.perf i ≤ L₁'.perf i) ∧
      FinDist.FsdLe L₁'.timing.dist L₂'.timing.dist ∧ L₁'.timing.qTime = L₂'.timing.qTime ∧
      L₁'.cost + ∑ g ∈ cgcGtSet G L₁' L₂', psi g ≤ L₂'.cost := by
  intro L₁' L₂'
  have hq' : (M.stepTimingState L₁.profile L₁.timing j).qTime =
      (M.stepTimingState L₂.profile L₂.timing j).qTime := by
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.stepTimingState_def]
    dsimp only; rw [hprof, hq, htq]
  have hprev :
      (match L₁.timing.loc with | none => L₁.timing.qTime | some _ => L₁.timing.qTime + 1) =
        (match L₂.timing.loc with | none => L₂.timing.qTime | some _ => L₂.timing.qTime + 1) := by
    rw [hloc, hq]
  have harc : cgcArcReducedCostInc P M dual L₁.profile L₁.timing j ≤
      cgcArcReducedCostInc P M dual L₂.profile L₂.timing j := by
    rw [cgcArcReducedCostInc, cgcArcReducedCostInc, hprev, hq']
    have htc := taskExpectedCost_le_of_fsdLe P j hfsd'
    rw [hprof] at htc ⊢; linarith
  let prevTau :=
    match L₁.timing.loc with | none => L₁.timing.qTime | some _ => L₁.timing.qTime + 1
  let inc : ι → ℝ := fun g ↦ -uTask g j + ∑ k : Fin P.numSkills,
    ∑ τ ∈ Finset.Icc prevTau (M.stepTimingState L₁.profile L₁.timing j).qTime,
      (P.req L₁.profile k : ℝ) * uWork g k τ
  have hinc₂ : ∀ g, -uTask g j + ∑ k : Fin P.numSkills,
      ∑ τ ∈ Finset.Icc (match L₂.timing.loc with
        | none => L₂.timing.qTime | some _ => L₂.timing.qTime + 1)
        (M.stepTimingState L₂.profile L₂.timing j).qTime,
        (P.req L₂.profile k : ℝ) * uWork g k τ = inc g := fun g ↦ by rw [← hq', ← hprev, ← hprof]
  have hgt_eq : cgcGtSet G L₁' L₂' =
      @Finset.filter _ (fun g ↦ cgcNextFrac (L₂.cgcRes g) (inc g) <
        cgcNextFrac (L₁.cgcRes g) (inc g)) (Classical.decPred _) G := by
    ext g; simp only [mem_cgcGtSet_iff, @Finset.mem_filter, L₁', L₂', cgcExtendTask]; rw [hinc₂ g]
  refine ⟨hprof, rfl, fun i ↦ ?_, hfsd', hq', ?_⟩
  · dsimp only [L₁', L₂', cgcExtendTask]; by_cases hij : i = j <;> simp [hij, hperf i]
  · rw [hgt_eq]; dsimp only [L₁', L₂', cgcExtendTask]
    simp_rw [hinc₂]; linarith [cgc_sum_step_ineq G psi L₁ L₂ inc, harc, hcost]

/-- Core single-step preservation of `DominatesWithCGC` along arc `(v, j)`. -/
theorem dominatesWithCGC_step_core {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L₁ L₂ : CGCLabel P ι) (j : Fin P.numTasks) (hdom : DominatesWithCGC G psi L₁ L₂) :
    let L₁' := cgcExtendTask M dual G psi uTask uWork L₁ j
    let L₂' := cgcExtendTask M dual G psi uTask uWork L₂ j
    L₁'.profile = L₂'.profile ∧ L₁'.timing.loc = L₂'.timing.loc ∧
      (∀ i : Fin P.numTasks, L₂'.perf i ≤ L₁'.perf i) ∧
      FinDist.FsdLe L₁'.timing.dist L₂'.timing.dist ∧ L₁'.timing.qTime = L₂'.timing.qTime ∧
      L₁'.cost + ∑ g ∈ cgcGtSet G L₁' L₂', psi g ≤ L₂'.cost ∧
      (∀ g ∈ G, g ∉ cgcGtSet G L₁' L₂' → L₁'.cgcRes g ≤ L₂'.cgcRes g) := by
  rcases hdom with ⟨hprof, hloc, hperf, hfsd, hmed, hq, hcost, _⟩
  have hstep := M.stepTimingState_fsdLe_of_median_eq L₁.profile hloc hfsd hmed hq.le j
  have htq : M.quantileTravelTime (P.binOf L₁.timing.dist.median) L₁.timing.loc (some j) =
      M.quantileTravelTime (P.binOf L₂.timing.dist.median) L₂.timing.loc (some j) := by
    rw [hloc, hmed]
  have haux := cgcExtendTask_step_aux M dual G psi uTask uWork j hprof hloc hperf hq htq
    (by rw [← hprof]; exact hstep.2.1) hcost
  refine ⟨haux.1, haux.2.1, haux.2.2.1, haux.2.2.2.1, haux.2.2.2.2.1, haux.2.2.2.2.2,
    fun g hg hnot ↦ ?_⟩
  rw [mem_cgcGtSet_iff, not_and, not_lt] at hnot; exact hnot hg

/-- Full step-by-step preservation of `DominatesWithCGC` when next-step medians match. -/
theorem dominatesWithCGC_step {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L₁ L₂ : CGCLabel P ι) (j : Fin P.numTasks) (hdom : DominatesWithCGC G psi L₁ L₂)
    (hmed' : (cgcExtendTask M dual G psi uTask uWork L₁ j).timing.dist.median =
      (cgcExtendTask M dual G psi uTask uWork L₂ j).timing.dist.median) :
    DominatesWithCGC G psi (cgcExtendTask M dual G psi uTask uWork L₁ j)
      (cgcExtendTask M dual G psi uTask uWork L₂ j) := by
  have hc := dominatesWithCGC_step_core M dual G psi uTask uWork L₁ L₂ j hdom
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hmed', hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2⟩

/-- Multi-step suffix extension of a `CGCLabel` along `tasks` followed by depot return. -/
noncomputable def cgcExtendSuffixReturn {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L : CGCLabel P ι) (tasks : List (Fin P.numTasks)) : CGCLabel P ι :=
  cgcExtendReturn M dual G psi uWork (tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L)

private noncomputable def cgcBaseTaskCost {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles) :
    StochasticTravelModel.PathTimingState P → List (Fin P.numTasks) → ℝ
  | _, [] => 0
  | st, j :: rest =>
    cgcArcReducedCostInc P M dual q st j +
      cgcBaseTaskCost M dual q (M.stepTimingState q st j) rest

private noncomputable def cgcTaskIncrements {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ) :
    StochasticTravelModel.PathTimingState P → List (Fin P.numTasks) → List ℝ
  | _, [] => []
  | st, j :: rest =>
    let st' := M.stepTimingState q st j
    let prevTau := match st.loc with | none => st.qTime | some _ => st.qTime + 1
    (-uT j + ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau st'.qTime,
      (P.req q k : ℝ) * uW k τ) :: cgcTaskIncrements M q uT uW st' rest

private lemma cgcPathEval_append_singleton (init : ℝ) (incs : List ℝ) (x : ℝ) :
    cgcPathEval init (incs ++ [x]) =
      ((cgcPathEval init incs).1 + cgcCutWeight (cgcPathEval init incs).2 x,
        cgcNextFrac (cgcPathEval init incs).2 x) := by
  induction incs generalizing init with
  | nil => simp [cgcPathEval]
  | cons a rest ih =>
    simp only [List.cons_append, cgcPathEval_cons, ih (cgcNextFrac init a), add_assoc]

private lemma cgcExtendTask_foldl_spec {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (tasks : List (Fin P.numTasks)) (L : CGCLabel P ι) :
    let F := tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L
    F.leaveTime = L.leaveTime ∧ F.profile = L.profile ∧ F.path = L.path ++ tasks ∧
      F.timing = (M.evalTaskSteps L.profile L.timing tasks).2 ∧
      (∀ g, F.cgcRes g =
        (cgcPathEval (L.cgcRes g)
          (cgcTaskIncrements M L.profile (uTask g) (uWork g) L.timing tasks)).2) ∧
      F.cost = L.cost + cgcBaseTaskCost M dual L.profile L.timing tasks +
        ∑ g ∈ G, ((cgcPathEval (L.cgcRes g)
          (cgcTaskIncrements M L.profile (uTask g) (uWork g) L.timing tasks)).1 : ℝ) *
          psi g := by
  induction tasks generalizing L with
  | nil => simp [cgcBaseTaskCost, cgcTaskIncrements]
  | cons j rest ih =>
    let L₁ := cgcExtendTask M dual G psi uTask uWork L j
    have ih₁ := ih L₁
    have hp : L₁.profile = L.profile := rfl
    have htim : L₁.timing = M.stepTimingState L.profile L.timing j := rfl
    refine ⟨ih₁.1, ih₁.2.1, ?_, ?_, fun g ↦ ?_, ?_⟩
    · rw [List.foldl_cons, ih₁.2.2.1]; simp [L₁, cgcExtendTask]
    · rw [List.foldl_cons, ih₁.2.2.2.1, hp, htim, StochasticTravelModel.evalTaskSteps_cons]
    · rw [List.foldl_cons, ih₁.2.2.2.2.1 g, hp, htim]
      simp [L₁, cgcExtendTask, cgcTaskIncrements, cgcPathEval_cons]
    · rw [List.foldl_cons, ih₁.2.2.2.2.2, hp, htim]; dsimp only [L₁, cgcExtendTask]
      simp only [cgcBaseTaskCost, cgcTaskIncrements, cgcPathEval_cons, Int.cast_add, add_mul,
        Finset.sum_add_distrib]
      ring

private lemma cgcTaskIncrements_append_return_of_some {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ) (retTime : ℕ) :
    ∀ (st : StochasticTravelModel.PathTimingState P) (rest : List (Fin P.numTasks)),
      (∃ x, st.loc = some x) →
      cgcTaskIncrements M q uT uW st rest ++
          [∑ k : Fin P.numSkills,
            ∑ τ ∈ Finset.Icc ((M.evalTaskSteps q st rest).2.qTime + 1) retTime,
              (P.req q k : ℝ) * uW k τ] =
        evalCGCIncrements uT uW (P.req q) retTime (st.qTime + 1)
          (M.evalTaskSteps q st rest).1 := by
  intro st rest; induction rest generalizing st with
  | nil => intro _; rfl
  | cons j rest' ih =>
    rintro ⟨x, hx⟩
    simp only [cgcTaskIncrements, StochasticTravelModel.evalTaskSteps_cons, List.cons_append,
      evalCGCIncrements, hx]
    exact congrArg (_ :: ·) (ih (M.stepTimingState q st j) ⟨j, rfl⟩)

private lemma cgcTaskIncrements_append_return_init {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (q : Fin P.numProfiles) (tl retTime : ℕ)
    (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ)
    (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    let st₀ := StochasticTravelModel.initTimingState P tl
    cgcTaskIncrements M q uT uW st₀ (j :: rest) ++
        [∑ k : Fin P.numSkills,
          ∑ τ ∈ Finset.Icc ((M.evalTaskSteps q st₀ (j :: rest)).2.qTime + 1) retTime,
            (P.req q k : ℝ) * uW k τ] =
      evalCGCIncrements uT uW (P.req q) retTime tl
        (M.evalTaskSteps q st₀ (j :: rest)).1 := by
  intro st₀
  simp only [cgcTaskIncrements, StochasticTravelModel.evalTaskSteps_cons, List.cons_append,
    evalCGCIncrements, st₀, StochasticTravelModel.initTimingState_def]
  exact congrArg (_ :: ·) (cgcTaskIncrements_append_return_of_some M q uT uW retTime
    (M.stepTimingState q ⟨none, FinDist.dirac tl, tl⟩ j) rest ⟨j, rfl⟩)

private lemma cgcBaseTaskCost_eq_chainWeightWith {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles) :
    ∀ (st : StochasticTravelModel.PathTimingState P) (rest : List (Fin P.numTasks)),
      (∃ x, st.loc = some x) →
      cgcBaseTaskCost M dual q st rest = chainWeightWith P M dual q (P.req q) st rest := by
  intro st rest; induction rest generalizing st with
  | nil => intro _; simp [cgcBaseTaskCost]
  | cons j rest' ih =>
    rintro ⟨x, hx⟩
    simp only [cgcBaseTaskCost, cgcArcReducedCostInc, hx, chainWeightWith_cons,
      labelWorkforcePenalty_def]
    exact congrArg (_ + ·) (ih (M.stepTimingState q st j) ⟨j, rfl⟩)

private lemma cgcBaseTaskCost_init_eq_ampPrefixWeight {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (tl : ℕ) (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    cgcBaseTaskCost M dual q (StochasticTravelModel.initTimingState P tl) (j :: rest) =
      ampPrefixWeight P M dual q tl (j :: rest) := by
  simp only [cgcBaseTaskCost, cgcArcReducedCostInc, StochasticTravelModel.initTimingState_def,
    ampPrefixWeight_def, prefixWeightWith_cons, labelWorkforcePenalty_def]
  exact congrArg (_ + ·) (cgcBaseTaskCost_eq_chainWeightWith M dual q
    (M.stepTimingState q ⟨none, FinDist.dirac tl, tl⟩ j) rest ⟨j, rfl⟩)

/-- Exact reduced-cost telescoping along any feasible `TeamRoute`: evaluating
`cgcExtendSuffixReturn` from `cgcInitLabel P tr.profile tr.leaveTime` along `tr.route.tasks`
yields `ampReducedCost` plus the rounded rank-1 CGC dual contributions. -/
theorem cgcExtendSuffixReturn_cost_eq_ampReducedCost (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) {ι : Type*} (dual : DualSolution P) (G : Finset ι)
    (psi : ι → ℝ) (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (tr : TeamRoute P M) :
    (cgcExtendSuffixReturn M dual G psi uTask uWork
      (cgcInitLabel P tr.profile tr.leaveTime) tr.route.tasks).cost =
      ampReducedCost P M dual tr +
        ∑ g ∈ G, (⌊cgcRouteCoeff P M (uTask g) (uWork g) tr⌋ : ℝ) * psi g := by
  let st₀ := StochasticTravelModel.initTimingState P tr.leaveTime
  let L₀ : CGCLabel P ι := cgcInitLabel P tr.profile tr.leaveTime
  let F := tr.route.tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₀
  obtain ⟨_, hF_prof, _, hF_tim, hF_res, hF_cost⟩ :=
    cgcExtendTask_foldl_spec M dual G psi uTask uWork tr.route.tasks L₀
  change F.profile = tr.profile at hF_prof
  change F.timing = (M.evalTaskSteps tr.profile st₀ tr.route.tasks).2 at hF_tim
  change ∀ g, F.cgcRes g = (cgcPathEval 0
    (cgcTaskIncrements M tr.profile (uTask g) (uWork g) st₀ tr.route.tasks)).2 at hF_res
  change F.cost = 0 + cgcBaseTaskCost M dual tr.profile st₀ tr.route.tasks +
    ∑ g ∈ G, ((cgcPathEval 0
      (cgcTaskIncrements M tr.profile (uTask g) (uWork g) st₀ tr.route.tasks)).1 : ℝ) *
      psi g at hF_cost
  let retTime := F.timing.qTime +
    M.quantileTravelTime (P.binOf F.timing.dist.median) F.timing.loc none
  have hret_eq : retTime = tr.returnTime := by
    dsimp only [retTime]; rw [hF_tim, TeamRoute.returnTime_def,
      StochasticTravelModel.routeReturnTime_def, StochasticTravelModel.routeFinalTaskState_def]
  obtain ⟨j, rest, htasks⟩ := List.exists_cons_of_ne_nil tr.route.tasks_ne_nil
  have hbase_eq :
      cgcBaseTaskCost M dual tr.profile st₀ tr.route.tasks -
          (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (F.timing.qTime + 1) retTime,
            dual.delta k τ * (P.req F.profile k : ℝ)) =
        ampReducedCost P M dual tr := by
    rw [hF_prof, hret_eq, ← pathWeight_eq_ampReducedCost P M dual tr]
    conv_lhs => rw [htasks]
    conv_rhs => rw [htasks]
    rw [cgcBaseTaskCost_init_eq_ampPrefixWeight, ampPathWeight_cons, ampArcWeightEnd_def,
      labelWorkforcePenalty_def,
      show (M.evalTaskSteps tr.profile (M.stepTimingState tr.profile st₀ j) rest).2 =
        F.timing from by rw [hF_tim, htasks, StochasticTravelModel.evalTaskSteps_cons],
      show F.timing.qTime +
        M.quantileTravelTime (P.binOf F.timing.dist.median) F.timing.loc none =
        tr.returnTime from hret_eq]
    ring
  have hcgc_eq :
      (∑ g ∈ G, ((cgcPathEval 0
          (cgcTaskIncrements M tr.profile (uTask g) (uWork g) st₀ tr.route.tasks)).1 : ℝ) *
          psi g) +
        (∑ g ∈ G, (cgcCutWeight (F.cgcRes g)
          (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (F.timing.qTime + 1) retTime,
            (P.req F.profile k : ℝ) * uWork g k τ) : ℝ) * psi g) =
        ∑ g ∈ G, (⌊cgcRouteCoeff P M (uTask g) (uWork g) tr⌋ : ℝ) * psi g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hF_res g, hF_prof, hret_eq, ← add_mul, ← Int.cast_add,
      ← show ∀ init incs x, (cgcPathEval init (incs ++ [x])).1 =
        (cgcPathEval init incs).1 + cgcCutWeight (cgcPathEval init incs).2 x from
        fun init incs x ↦ congrArg Prod.fst (cgcPathEval_append_singleton init incs x),
      hF_tim, show cgcTaskIncrements M tr.profile (uTask g) (uWork g) st₀ tr.route.tasks ++
          [∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc
            ((M.evalTaskSteps tr.profile st₀ tr.route.tasks).2.qTime + 1) tr.returnTime,
            (P.req tr.profile k : ℝ) * uWork g k τ] =
          routeCGCIncrements P M (uTask g) (uWork g) tr from by
        rw [routeCGCIncrements, StochasticTravelModel.routeStepRecords_def]
        conv_lhs => rw [htasks]
        conv_rhs => rw [htasks]
        exact cgcTaskIncrements_append_return_init M tr.profile tr.leaveTime tr.returnTime
          (uTask g) (uWork g) j rest,
      routeCGCIncrements_telescoping]
  change F.cost - (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (F.timing.qTime + 1) retTime,
      dual.delta k τ * (P.req F.profile k : ℝ)) +
    (∑ g ∈ G, (cgcCutWeight (F.cgcRes g)
      (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (F.timing.qTime + 1) retTime,
        (P.req F.profile k : ℝ) * uWork g k τ) : ℝ) * psi g) = _
  rw [hF_cost]; linarith [hbase_eq, hcgc_eq]

private lemma cgcExtendSuffixReturn_leaveTime {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) {ι : Type*} (dual : DualSolution P) (G : Finset ι)
    (psi : ι → ℝ) (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L : CGCLabel P ι) (tasks : List (Fin P.numTasks)) :
    (cgcExtendSuffixReturn M dual G psi uTask uWork L tasks).leaveTime = L.leaveTime :=
  (cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L).1

private lemma cgcExtendTask_foldl_aux {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ) :
    ∀ (ts : List (Fin P.numTasks)) (A B : CGCLabel P ι),
      A.profile = B.profile → A.timing.loc = B.timing.loc →
      (∀ i, B.perf i ≤ A.perf i) → FinDist.FsdLe A.timing.dist B.timing.dist →
      A.timing.qTime = B.timing.qTime → A.cost + ∑ g ∈ cgcGtSet G A B, psi g ≤ B.cost →
      let A' := ts.foldl (cgcExtendTask M dual G psi uTask uWork) A
      let B' := ts.foldl (cgcExtendTask M dual G psi uTask uWork) B
      A'.profile = B'.profile ∧ A'.timing.loc = B'.timing.loc ∧
        (∀ i, B'.perf i ≤ A'.perf i) ∧ FinDist.FsdLe A'.timing.dist B'.timing.dist ∧
        A'.timing.qTime = B'.timing.qTime ∧ A'.cost + ∑ g ∈ cgcGtSet G A' B', psi g ≤ B'.cost := by
  intro ts; induction ts with
  | nil => exact fun A B hp hl hpf hf hqt hc ↦ ⟨hp, hl, hpf, hf, hqt, hc⟩
  | cons t _ ih =>
    intro A B hp hl hpf hf hqt hc
    have hst := M.evalTaskSteps_fsdLe_of_binInvariant hbin A.profile hl hf hqt.le [t]
    simp only [StochasticTravelModel.evalTaskSteps_cons,
      StochasticTravelModel.evalTaskSteps_nil] at hst
    have htq : M.quantileTravelTime (P.binOf A.timing.dist.median) A.timing.loc (some t) =
        M.quantileTravelTime (P.binOf B.timing.dist.median) B.timing.loc (some t) := by
      rw [StochasticTravelModel.quantileTravelTime_def,
        StochasticTravelModel.quantileTravelTime_def, hl,
        hbin (P.binOf A.timing.dist.median) (P.binOf B.timing.dist.median)]
    have hs := cgcExtendTask_step_aux M dual G psi uTask uWork t hp hl hpf hqt htq
      (by rw [← hp]; exact hst.2.1) hc
    exact ih _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2

private lemma forall_of_forall₂ {α : Type*} {R : α → α → Prop} {P₁ P₂ : α → Prop}
    {l₁ l₂ : List α} (hf : List.Forall₂ R l₁ l₂) (himp : ∀ a b, R a b → P₂ b → P₁ a)
    (hp : ∀ b ∈ l₂, P₂ b) : ∀ a ∈ l₁, P₁ a := by
  induction hf with
  | nil => intro _ ha; cases ha
  | cons hab _ ih =>
    intro a ha; rcases List.mem_cons.mp ha with rfl | htl
    · exact himp _ _ hab (hp _ (List.mem_cons_self ..))
    · exact ih (fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)) a htl

/-- Suffix reduced-cost and feasibility preservation for `DominatesWithCGC` under bin-invariance.
-/
theorem dominatesWithCGC_suffix {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (hpsi : ∀ g ∈ G, 0 ≤ psi g)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    {L₁ L₂ : CGCLabel P ι} (hdom : DominatesWithCGC G psi L₁ L₂)
    (tasks : List (Fin P.numTasks))
    (hfeas₂ : ∀ rec ∈ (M.evalTaskSteps L₂.profile L₂.timing tasks).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist)
    (hhor₁ : Finset.Icc L₁.leaveTime L₁.timing.qTime ⊆ P.horizon)
    (hhor₂ : Finset.Icc L₂.timing.qTime
      (cgcExtendSuffixReturn M dual G psi uTask uWork L₂ tasks).timing.qTime ⊆ P.horizon) :
    let S₁ := cgcExtendSuffixReturn M dual G psi uTask uWork L₁ tasks
    let S₂ := cgcExtendSuffixReturn M dual G psi uTask uWork L₂ tasks
    S₁.cost ≤ S₂.cost ∧
      (∀ rec ∈ (M.evalTaskSteps L₁.profile L₁.timing tasks).1,
        SatisfiesChanceConstraint P rec.task rec.dist ∧
          SatisfiesExtTimeWindow P rec.task rec.dist) ∧
      Finset.Icc S₁.leaveTime S₁.timing.qTime ⊆ P.horizon := by
  rcases hdom with ⟨hprof, hloc, hperf, hfsd, _, hq, hcost, _⟩
  obtain ⟨hp', hl', _, _, hqt', hcost'⟩ := cgcExtendTask_foldl_aux M hbin dual G psi uTask uWork
    tasks L₁ L₂ hprof hloc hperf hfsd hq hcost
  let F₁ := tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₁
  let F₂ := tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₂
  have hret_eq :
      M.quantileTravelTime (P.binOf F₁.timing.dist.median) F₁.timing.loc none =
        M.quantileTravelTime (P.binOf F₂.timing.dist.median) F₂.timing.loc none := by
    rw [StochasticTravelModel.quantileTravelTime_def,
      StochasticTravelModel.quantileTravelTime_def, hl',
      hbin (P.binOf F₁.timing.dist.median) (P.binOf F₂.timing.dist.median)]
  let incR : ι → ℝ := fun g ↦ ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (F₁.timing.qTime + 1)
    (F₁.timing.qTime + M.quantileTravelTime (P.binOf F₁.timing.dist.median) F₁.timing.loc none),
    (P.req F₁.profile k : ℝ) * uWork g k τ
  have hS₁_le :
      (cgcExtendSuffixReturn M dual G psi uTask uWork L₁ tasks).cost ≤
        (cgcExtendSuffixReturn M dual G psi uTask uWork L₂ tasks).cost := by
    have hgt_nn : 0 ≤ ∑ g ∈ @Finset.filter _ (fun g ↦ cgcNextFrac (F₂.cgcRes g) (incR g) <
        cgcNextFrac (F₁.cgcRes g) (incR g)) (Classical.decPred _) G, psi g :=
      Finset.sum_nonneg fun g hg ↦
        hpsi g ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg).1
    dsimp only [cgcExtendSuffixReturn, cgcExtendReturn]
    rw [← hp', ← hqt', ← hret_eq]
    linarith [cgc_sum_step_ineq G psi F₁ F₂ incR, hcost', hgt_nn]
  have hrecs_fsd := M.evalTaskSteps_fsdLe_of_binInvariant hbin L₁.profile hloc hfsd hq.le tasks
  refine ⟨hS₁_le, ?_, fun τ hτ ↦ ?_⟩
  · rw [← hprof] at hfeas₂
    refine forall_of_forall₂ hrecs_fsd.2.2.2 (fun r₁ r₂ hr hr₂ ↦ ?_) hfeas₂
    rw [hr.1]
    exact ⟨satisfiesChanceConstraint_of_fsdLe P hr.2.1 hr₂.1,
      satisfiesExtTimeWindow_of_fsdLe P hr.2.1 hr₂.2⟩
  · rw [Finset.mem_Icc, cgcExtendSuffixReturn_leaveTime] at hτ
    have hq₁_eq : (cgcExtendSuffixReturn M dual G psi uTask uWork L₁ tasks).timing.qTime =
        (cgcExtendSuffixReturn M dual G psi uTask uWork L₂ tasks).timing.qTime := by
      change F₁.timing.qTime + M.quantileTravelTime (P.binOf F₁.timing.dist.median)
          F₁.timing.loc none =
        F₂.timing.qTime + M.quantileTravelTime (P.binOf F₂.timing.dist.median)
          F₂.timing.loc none
      rw [hqt', hret_eq]
    rcases le_or_gt τ L₁.timing.qTime with hle | hgt
    · exact hhor₁ (Finset.mem_Icc.mpr ⟨hτ.1, hle⟩)
    · exact hhor₂ (Finset.mem_Icc.mpr ⟨by rw [← hq]; exact hgt.le, by rw [← hq₁_eq]; exact hτ.2⟩)

/-- Companion to `dominatesWithCGC_suffix` constructing the feasible `TeamRoute` `tr₁` on
`L₁.path ++ tasks` and equating `S₁.cost` to its CGC-augmented reduced cost when `L₁` starts from
`cgcInitLabel`. -/
theorem dominatesWithCGC_suffix_teamRoute {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    {ι : Type*} (dual : DualSolution P) (G : Finset ι) (psi : ι → ℝ)
    (hpsi : ∀ g ∈ G, 0 ≤ psi g)
    (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    {L₁ L₂ : CGCLabel P ι} (hdom : DominatesWithCGC G psi L₁ L₂)
    (hnd₁ : L₁.path.Nodup)
    (htiming₁ : L₁.timing =
      (M.evalTaskSteps L₁.profile (StochasticTravelModel.initTimingState P L₁.leaveTime)
        L₁.path).2)
    (hcompat₁ : ∀ i ∈ L₁.path, L₁.profile ∈ P.compatProfiles i)
    (hfeas₁ : ∀ rec ∈
      (M.evalTaskSteps L₁.profile (StochasticTravelModel.initTimingState P L₁.leaveTime)
        L₁.path).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist)
    (hperf₁ : ∀ i ∈ L₁.path, L₁.perf i = 0)
    (tasks : List (Fin P.numTasks)) (hne : tasks ≠ []) (hnd₂ : tasks.Nodup)
    (hperf₂ : ∀ i ∈ tasks, L₂.perf i = 1)
    (hcompat₂ : ∀ i ∈ tasks, L₁.profile ∈ P.compatProfiles i)
    (hfeas₂ : ∀ rec ∈ (M.evalTaskSteps L₂.profile L₂.timing tasks).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist)
    (hhor₁ : Finset.Icc L₁.leaveTime L₁.timing.qTime ⊆ P.horizon)
    (hhor₂ : Finset.Icc L₂.timing.qTime
      (cgcExtendSuffixReturn M dual G psi uTask uWork L₂ tasks).timing.qTime ⊆ P.horizon) :
    let S₁ := cgcExtendSuffixReturn M dual G psi uTask uWork L₁ tasks
    let S₂ := cgcExtendSuffixReturn M dual G psi uTask uWork L₂ tasks
    S₁.cost ≤ S₂.cost ∧
      ∃ tr₁ : TeamRoute P M,
        tr₁.route.tasks = L₁.path ++ tasks ∧
        tr₁.profile = L₁.profile ∧
        tr₁.leaveTime = L₁.leaveTime ∧
        (L₁ = L₁.path.foldl (cgcExtendTask M dual G psi uTask uWork)
            (cgcInitLabel P L₁.profile L₁.leaveTime) →
          S₁.cost = ampReducedCost P M dual tr₁ +
            ∑ g ∈ G, (⌊cgcRouteCoeff P M (uTask g) (uWork g) tr₁⌋ : ℝ) * psi g) := by
  intro S₁ S₂
  obtain ⟨hcost_le, hsuf_feas, hhor_S₁⟩ :=
    dominatesWithCGC_suffix M hbin dual G psi hpsi uTask uWork hdom tasks hfeas₂ hhor₁ hhor₂
  let r₁ : Route P.numTasks := ⟨L₁.path ++ tasks, List.append_ne_nil_of_right_ne_nil L₁.path hne⟩
  have htr₁_feas : IsFeasibleTeamRoute P M r₁ L₁.profile L₁.leaveTime := by
    rw [isFeasibleTeamRoute_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Route.isElementary_def, List.nodup_append]
      refine ⟨hnd₁, hnd₂, fun a ha b hb heq ↦ ?_⟩
      subst heq; have h1 := hperf₁ a ha; have h2 := hperf₂ a hb; have hle := hdom.2.2.1 a; omega
    · rw [TaskRoutingProblem.mem_routeProfiles_iff]
      intro i hi; rw [Route.mem_taskSet_iff, List.mem_append] at hi
      rcases hi with hi | hi; exacts [hcompat₁ i hi, hcompat₂ i hi]
    · have hF₁_tim :
          (tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₁).timing =
            M.routeFinalTaskState r₁ L₁.profile L₁.leaveTime := by
        rw [(cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L₁).2.2.2.1,
          StochasticTravelModel.routeFinalTaskState_def]
        dsimp only [r₁]; rw [M.evalTaskSteps_append]; dsimp only; rw [← htiming₁]
      rw [show M.routeReturnTime r₁ L₁.profile L₁.leaveTime = S₁.timing.qTime from by
          rw [StochasticTravelModel.routeReturnTime_def, ← hF₁_tim]; rfl,
        ← cgcExtendSuffixReturn_leaveTime M dual G psi uTask uWork L₁ tasks]
      exact hhor_S₁
    · intro rec hrec
      rw [StochasticTravelModel.routeStepRecords_def] at hrec
      dsimp only [r₁] at hrec; rw [M.evalTaskSteps_append] at hrec
      dsimp only at hrec; rw [← htiming₁, List.mem_append] at hrec
      rcases hrec with hrec | hrec; exacts [hfeas₁ rec hrec, hsuf_feas rec hrec]
  let tr₁ : TeamRoute P M := ⟨r₁, L₁.profile, L₁.leaveTime, htr₁_feas⟩
  refine ⟨hcost_le, tr₁, rfl, rfl, rfl, fun hinit ↦ ?_⟩
  rw [show S₁ = cgcExtendSuffixReturn M dual G psi uTask uWork
      (cgcInitLabel P tr₁.profile tr₁.leaveTime) tr₁.route.tasks from by
    change cgcExtendReturn M dual G psi uWork
        (tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₁) =
      cgcExtendReturn M dual G psi uWork
        ((L₁.path ++ tasks).foldl (cgcExtendTask M dual G psi uTask uWork)
          (cgcInitLabel P L₁.profile L₁.leaveTime))
    rw [List.foldl_append, ← hinit]]
  exact cgcExtendSuffixReturn_cost_eq_ampReducedCost P M dual G psi uTask uWork tr₁

end Rank1CGCs

end Papers.arxiv_2405_20912
