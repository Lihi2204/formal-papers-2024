module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch
Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with
Stochastic Travel Times", arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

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
Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`): rank-1 Chvátal–Gomory cuts (CGCs)
on the aggregated master problem, validity upon switching to the disaggregated master problem,
bridge to the canonical elementary Chvátal–Gomory closure `elemCGClosure`, Petersen's
fractional-resource pricing extension function, and cut-augmented label dominance.

## Main declarations

- `cgcRouteCoeff`, `cgcRHS`, `rank1CGC_literal_counterexample`: repaired `-u_i` rank-1 CGC
  coefficients/RHS and genuine two-task binary counterexample to the literal `+u_i` cut.
- `rank1CGC_valid_amp`, `rank1CGC_valid_partitioning`, `rank1CGC_valid_dmp_switch`,
  `rank1CGC_valid_dmp_switch_partitioning`: validity of `-u_i` CGCs on AMP/DMP and `+u_i` under
  exact partitioning.
- `ampConstraintMatrix`, `ampConstraintRHS`, `mem_ampHalfspacePolyhedron_iff_isFeasibleAMPLP`,
  `feasibleAMP_mem_elemCGClosure`, `mem_elemCGClosure_satisfies_rank1CGC`: polyhedral bridge to
  `Matrix.halfspacePolyhedron` and `elemCGClosure`.
- `cgcCutWeight`, `cgcNextFrac`, `cgcPathEval`, `cgc_path_telescoping`,
  `routeCGCIncrements_telescoping`: Petersen fractional-resource REF and exact telescoping.
- `CGCLabel`, `cgcInitLabel`, `DominatesWithCGC`, `dominatesWithCGC_step`,
  `cgcExtendSuffixReturn_cost_eq_ampReducedCost`, `dominatesWithCGC_suffix`,
  `dominatesWithCGC_suffix_teamRoute`: Definition 3 dominance and multi-step/`TeamRoute` soundness
  under `IsBinFsdMonotone` and `uWork ≥ 0`.

## Source correspondence & Formalization notes

- `sections/solution_approach.tex` (Section 5.6, Eq. (28), Eq. (29), `arXiv:2405.20912v6`).
- Section 5.6 (`sections/solution_approach.tex:229–235`): the displayed rank-1 CGC writes RHS
  task sum over unbound `i ∈ I^r` (instead of `i ∈ I`), dummy `u_{k,t}` inside the `τ` sum, and
  `+u_i ≥ 0` alongside `≤` on `≥ 1` AMP covering constraints; over-covering binary AMP solutions
  can violate it (`rank1CGC_literal_counterexample`), while negating to `-u_i` or exact
  partitioning restores validity. Consecutive arcs use `[tl, F_0]` and `[F_v^L + 1, F_{v'}^{L'}]`
  to avoid double-counting boundary instants (`routeCGCIncrements_telescoping`).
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
  es_le_lf := fun _ ↦ Nat.zero_le 5; lf_le_ext := fun _ ↦ le_rfl
  weight := fun _ ↦ 1; weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 10; binSet := fun _ ↦ Finset.range 10; binOf := fun _ ↦ 0
  binSet_subset := fun _ ↦ Finset.Subset.refl _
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
  dsimp only; rw [cgcCe_travel_distinct _ hloc, hdist, hq,
    (by simp [cgcCeProblem] : cgcCeProblem.workforceQuantile = 1),
    FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
  refine ⟨FinDist.ext_prob fun n ↦ ?_, by simp [cgcCeProblem]⟩
  rw [FinDist.stepDist_eq_map_add, FinDist.prob_map, FinDist.support_add, FinDist.support_dirac,
    FinDist.support_dirac, (by ext x; simp :
      Finset.image₂ (· + ·) ({t} : Finset ℕ) ({1} : Finset ℕ) = {t + 1}),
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
    have h0 := StochasticTravelModel.initTimingState_def cgcCeProblem 0
    have hs0 := cgcCe_step_dirac (st := StochasticTravelModel.initTimingState cgcCeProblem 0)
      (i := a) (by rw [h0]; simp) (by rw [h0]) (by rw [h0])
    let st0 := cgcCeTravel.stepTimingState cgcCeProf0
      (StochasticTravelModel.initTimingState cgcCeProblem 0) a
    have hs1 := cgcCe_step_dirac (st := st0) (i := b) (fun h ↦ by
      dsimp only [st0] at h; rw [StochasticTravelModel.stepTimingState_def] at h
      exact hab (Option.some.inj h)) hs0.1 hs0.2
    rw [isFeasibleTeamRoute_def]
    refine ⟨List.nodup_cons.mpr ⟨by simp [hab], List.nodup_singleton _⟩,
      (TaskRoutingProblem.mem_routeProfiles_iff cgcCeProblem _ _).mpr
        fun _ _ ↦ Finset.mem_singleton_self _, ?_, fun rec hrec ↦ ?_⟩
    · rw [StochasticTravelModel.routeReturnTime_def, StochasticTravelModel.routeFinalTaskState_def]
      dsimp only; rw [StochasticTravelModel.quantileTravelTime_def]
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      rw [show (cgcCeTravel.stepTimingState cgcCeProf0 st0 b).loc = some b by
          dsimp only [st0]; rw [StochasticTravelModel.stepTimingState_def],
        hs1.2, cgcCe_travel_distinct _ (by simp),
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
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (lam : TeamRoute P M →₀ ℕ)
      (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ),
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      (∀ b₁ b₂, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      IsFeasibleAMP P M lam ∧ (∀ tr, lam tr ≤ 1) ∧
      (∀ i, 0 ≤ uTask i ∧ uTask i < 1) ∧ (∀ k τ, 0 ≤ uWork k τ ∧ uWork k τ < 1) ∧
      ((⌊∑ i : Fin P.numTasks, uTask i +
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ⌋ : ℝ) <
        lam.sum fun tr v ↦ (⌊∑ i ∈ tr.route.taskSet, uTask i + ∑ k : Fin P.numSkills,
          ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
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
      have hk : k = cgcCeSkill0 := Fin.ext (by dsimp [cgcCeProblem] at *; omega); subst hk
      have hsup : cgcCeProblem.cumSupply cgcCeSkill0 = 2 := by
        rw [TaskRoutingProblem.cumSupply_def, show (Finset.univ : Finset (Fin
            cgcCeProblem.numSkills)).filter (fun l ↦ cgcCeSkill0 ≤ l) = {cgcCeSkill0} from by
              ext l; simp [Fin.ext (by dsimp [cgcCeProblem] at *; omega : l.1 = cgcCeSkill0.1)],
          Finset.sum_singleton]; rfl
      have h1 : aggWorkforceUsage cgcCeProblem cgcCeTravel r01 cgcCeSkill0 τ ≤ 1 := by
        rw [aggWorkforceUsage_def]; split_ifs <;> simp [cgcCeProblem]
      have h2 : aggWorkforceUsage cgcCeProblem cgcCeTravel r10 cgcCeSkill0 τ ≤ 1 := by
        rw [aggWorkforceUsage_def]; split_ifs <;> simp [cgcCeProblem]
      rw [hsup]; omega
  refine ⟨cgcCeProblem, cgcCeTravel, lam, uTask, uWork, fun u v huv ↦ by simp [cgcCeTravel, huv],
    fun _ _ ↦ rfl, hfeas, fun tr ↦ ?_, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
  · by_cases h1 : tr = r01
    · rw [h1, hl01]
    · by_cases h2 : tr = r10 <;> [rw [h2, hl10]; (rw [hl_other tr h1 h2]; exact Nat.zero_le 1)]
  · have huniv : (Finset.univ : Finset (Fin cgcCeProblem.numTasks)) = {cgcCeTask0, cgcCeTask1} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases i <;> simp [cgcCeTask0, cgcCeTask1]
    have hts01 : r01.route.taskSet = {cgcCeTask0, cgcCeTask1} := by
      ext i; rw [Route.mem_taskSet_iff]; fin_cases i <;>
        simp [r01, cgcCeMkRoute, cgcCeTask0, cgcCeTask1]
    have hts10 : r10.route.taskSet = {cgcCeTask0, cgcCeTask1} := by
      ext i; rw [Route.mem_taskSet_iff]; fin_cases i <;>
        simp [r10, cgcCeMkRoute, cgcCeTask0, cgcCeTask1]
    have hrhs : (∑ i : Fin cgcCeProblem.numTasks, uTask i) + ∑ k : Fin cgcCeProblem.numSkills,
        (cgcCeProblem.cumSupply k : ℝ) * ∑ τ ∈ cgcCeProblem.horizon, uWork k τ = 1 := by
      rw [huniv, Finset.sum_pair h01]; simp [uTask, uWork]; norm_num
    have hlhs : (lam.sum fun tr v ↦ (⌊∑ i ∈ tr.route.taskSet, uTask i +
        ∑ k : Fin cgcCeProblem.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage cgcCeProblem cgcCeTravel tr k τ : ℝ) * uWork k τ⌋ : ℝ) *
        (v : ℝ)) = 2 := by
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp), Finset.sum_pair hne,
        hl01, hl10, hts01, hts10, Finset.sum_pair h01]; simp [uTask, uWork]; norm_num
    change (⌊∑ i : Fin cgcCeProblem.numTasks, uTask i + ∑ k : Fin cgcCeProblem.numSkills,
        (cgcCeProblem.cumSupply k : ℝ) * ∑ τ ∈ cgcCeProblem.horizon, uWork k τ⌋ : ℝ) < _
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
    (lam : TeamRoute P M →₀ ℕ) (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)
    (uWork : Fin P.numSkills → ℕ → ℝ) (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun tr v ↦ (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
        (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ) * (v : ℝ)) ≤
      ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ := by
  have hhor (tr : TeamRoute P M) (k : Fin P.numSkills) : (∑ τ ∈ Finset.Icc tr.leaveTime
      tr.returnTime, (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ) =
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
    (lam : TeamRoute P M →₀ ℕ) (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)
    (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ) (rhsT : ℝ)
    (huW : ∀ k τ, 0 ≤ uW k τ)
    (htask : (lam.sum fun tr v ↦ (∑ i ∈ tr.route.taskSet, uT i) * (v : ℝ)) ≤ rhsT) :
    (lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uT i) + ∑ k : Fin P.numSkills,
        ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime, (aggWorkforceUsage P M tr k τ : ℝ) *
          uW k τ⌋ : ℝ) * (v : ℝ)) ≤
      (⌊rhsT + ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uW k τ⌋ : ℝ) := by
  have hfloor : (lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uT i) + ∑ k : Fin P.numSkills,
      ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime, (aggWorkforceUsage P M tr k τ : ℝ) *
        uW k τ⌋ : ℝ) * (v : ℝ)) ≤ (lam.sum fun tr v ↦ (∑ i ∈ tr.route.taskSet, uT i) *
      (v : ℝ)) + lam.sum fun tr v ↦ (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime
        tr.returnTime, (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ) * (v : ℝ) := by
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun tr _ ↦ by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _)
  have hle := hfloor.trans (add_le_add htask (sum_lam_work_le P M lam hwork uW huW))
  let Z : ℤ := lam.sum fun tr v ↦ ⌊(∑ i ∈ tr.route.taskSet, uT i) + ∑ k : Fin P.numSkills,
    ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
      (aggWorkforceUsage P M tr k τ : ℝ) * uW k τ⌋ * (v : ℤ)
  rw [← show (Z : ℝ) = lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uT i) + ∑ k : Fin
      P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime, (aggWorkforceUsage P M tr k τ : ℝ) *
        uW k τ⌋ : ℝ) * (v : ℝ) from by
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
    rw [sum_lam_taskSet_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [neg_mul, neg_le_neg_iff]; refine le_mul_of_one_le_right (huT i) ?_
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
    (hpart : ∀ i : Fin P.numTasks, (lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 1)
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ) (huW : ∀ k τ, 0 ≤ uWork k τ) :
    (lam.sum fun tr v ↦ (⌊(∑ i ∈ tr.route.taskSet, uTask i) + ∑ k : Fin P.numSkills,
        ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime, (aggWorkforceUsage P M tr k τ : ℝ) *
          uWork k τ⌋ : ℝ) * (v : ℝ)) ≤
      (⌊(∑ i : Fin P.numTasks, uTask i) + ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) *
        ∑ τ ∈ P.horizon, uWork k τ⌋ : ℝ) := by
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
      rw [projectToAMP_apply, Finsupp.sum_of_support_subset lam (Finset.subset_univ _) _
        (by intro _ _; simp), Nat.cast_sum, Finset.mul_sum]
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
    have hid1 : ((projectToAMP P M lam).sum fun tr v ↦
          (if i ∈ tr.route.taskSet then (1 : ℝ) else 0) * (v : ℝ)) =
        (((projectToAMP P M lam).sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0 : ℕ) :
          ℝ) := by
      simp only [Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun tr _ ↦ by split_ifs <;> simp
    have hid2 : (lam.sum fun dtr v ↦
          (if i ∈ dtr.teamRoute.route.taskSet then (1 : ℝ) else 0) * (v : ℝ)) =
        ((lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0 : ℕ) : ℝ) := by
      simp only [Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun dtr _ ↦ by split_ifs <;> simp
    rw [hid1, hid2, hpart i, Nat.cast_one] at hcast; exact_mod_cast hcast
  rw [← sum_projectToAMP_linear P M lam (fun tr ↦ (⌊(∑ i ∈ tr.route.taskSet, uTask i) +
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
  Matrix.of fun row tr ↦ match row with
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
  have hsingle (tr : TeamRoute P M) : (∑ tr' : TeamRoute P M,
      ((ampConstraintMatrix P M (Sum.inl tr) tr' : ℤ) : ℝ) * x tr') = -x tr := by
    rw [Finset.sum_eq_single tr]
    · simp [ampConstraintMatrix]
    · intro b _ hb; simp [ampConstraintMatrix, hb]
    · simp
  have hcov_sum (i : Fin P.numTasks) : (∑ tr : TeamRoute P M,
      ((ampConstraintMatrix P M (Sum.inr (Sum.inl i)) tr : ℤ) : ℝ) * x tr) =
      -(∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then x tr else 0) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun tr _ ↦ by
      simp only [ampConstraintMatrix, Matrix.of_apply]; split_ifs <;> simp
  have hsup_cov (i : Fin P.numTasks) : ((Finsupp.equivFunOnFinite.symm x).sum fun tr v ↦
      if i ∈ tr.route.taskSet then v else 0) =
      ∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then x tr else 0 :=
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  have hsup_wk (k : Fin P.numSkills) (τ : ℕ) : ((Finsupp.equivFunOnFinite.symm x).sum fun tr v ↦
      (aggWorkforceUsage P M tr k τ : ℝ) * v) =
      ∑ tr : TeamRoute P M, (aggWorkforceUsage P M tr k τ : ℝ) * x tr :=
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  refine ⟨fun ⟨hnn, hcov, hwk⟩ ↦ ⟨fun tr ↦ ?_, fun i ↦ ?_, fun k τ hτ ↦ ?_⟩,
      fun ⟨hnn, hcov, hwk⟩ ↦ ⟨fun tr ↦ ?_, fun i ↦ ?_, fun k τ hτ ↦ ?_⟩⟩
  · have htr := hnn tr; rwa [hsingle, ampConstraintRHS, Int.cast_zero, neg_nonpos] at htr
  · have hi := hcov i; rw [hcov_sum, ampConstraintRHS, Int.cast_neg, Int.cast_one,
      neg_le_neg_iff] at hi; rwa [hsup_cov]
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
  have hu_nn : 0 ≤ u := by rintro (tr | i | ⟨k, τ⟩); exacts [Int.fract_nonneg _, huT i, huW k τ.1]
  have hAu : ((ampConstraintMatrix P M).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = fun tr ↦ (c tr : ℝ) := by
    ext tr; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl : (∑ tr₀ : TeamRoute P M, ((ampConstraintMatrix P M (Sum.inl tr₀) tr : ℤ) : ℝ) *
        u (Sum.inl tr₀)) = -Int.fract (cgcRouteCoeff P M uTask uWork tr) := by
      rw [Finset.sum_eq_single tr]
      · simp [ampConstraintMatrix, u]
      · intro tr₀ _ hne; simp [ampConstraintMatrix, Ne.symm hne]
      · simp
    have htask : (∑ i : Fin P.numTasks, ((ampConstraintMatrix P M (Sum.inr (Sum.inl i)) tr : ℤ) :
        ℝ) * u (Sum.inr (Sum.inl i))) = -(∑ i ∈ tr.route.taskSet, uTask i) := by
      simp_rw [show ∀ i : Fin P.numTasks, ((ampConstraintMatrix P M (Sum.inr (Sum.inl i)) tr : ℤ) :
          ℝ) * u (Sum.inr (Sum.inl i)) = if i ∈ tr.route.taskSet then -uTask i else 0 from
        fun i ↦ by simp only [ampConstraintMatrix, Matrix.of_apply, u]; split_ifs <;> simp,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
    have hwork : (∑ k : Fin P.numSkills, ∑ τ : ↥P.horizon,
        ((ampConstraintMatrix P M (Sum.inr (Sum.inr (k, τ))) tr : ℤ) : ℝ) *
          u (Sum.inr (Sum.inr (k, τ)))) =
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [show ∀ τ : ↥P.horizon, ((ampConstraintMatrix P M (Sum.inr (Sum.inr (k, τ))) tr :
          ℤ) : ℝ) * u (Sum.inr (Sum.inr (k, τ))) =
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
    have h2 : (∑ k : Fin P.numSkills, ∑ τ : ↥P.horizon, u (Sum.inr (Sum.inr (k, τ))) *
        (ampConstraintRHS P M (Sum.inr (Sum.inr (k, τ))) : ℝ)) =
        ∑ k : Fin P.numSkills, (P.cumSupply k : ℝ) * ∑ τ ∈ P.horizon, uWork k τ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [show ∀ τ : ↥P.horizon, u (Sum.inr (Sum.inr (k, τ))) *
          (ampConstraintRHS P M (Sum.inr (Sum.inr (k, τ))) : ℝ) =
          (P.cumSupply k : ℝ) * uWork k τ.1 from fun τ ↦ by simp [ampConstraintRHS, u, mul_comm]]
      rw [Finset.sum_coe_sort P.horizon (fun τ ↦ (P.cumSupply k : ℝ) * uWork k τ), Finset.mul_sum]
    rw [h2]; simp [ampConstraintRHS, u, Finset.sum_neg_distrib, cgcRHS_def]
  have hcut := hmem u c hu_nn hAu; rw [hub] at hcut; simpa [dotProduct, c] using hcut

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
  intro prevTau recs; induction recs generalizing prevTau with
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
    have hsplit : (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc prevTau rec.qTime,
        (req k : ℝ) * uWork k τ) + ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (rec.qTime + 1)
          retTime, (req k : ℝ) * uWork k τ =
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
    intro _ s hs; have hemp : s = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by simpa using (hs x).mp hx
    subst hemp; simp
  | cons hd tl ih =>
    intro hnd s hs; rw [List.nodup_cons] at hnd
    rw [← Finset.insert_erase ((hs hd).mpr (List.mem_cons_self ..)),
      Finset.sum_insert (Finset.notMem_erase hd s), List.map_cons, List.sum_cons]
    refine congrArg (_ + ·) (ih hnd.2 (s.erase hd) fun x ↦ ?_)
    rw [Finset.mem_erase, hs x, List.mem_cons]
    exact ⟨fun ⟨hne, hm⟩ ↦ hm.resolve_left hne, fun hm ↦ ⟨fun h ↦ hnd.1 (h ▸ hm), Or.inr hm⟩⟩

private lemma routeCGCIncrements_sum_eq (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ) (tr : TeamRoute P M) :
    (routeCGCIncrements P M uTask uWork tr).sum = cgcRouteCoeff P M uTask uWork tr := by
  rw [routeCGCIncrements]; obtain ⟨_, hbounds, hchain⟩ := routeStepRecords_qTime_ordered P M tr
  rw [evalCGCIncrements_sum uTask uWork (P.req tr.profile) tr.returnTime tr.leaveTime _
    (fun rec hr ↦ ⟨(hbounds rec hr).1.le, (hbounds rec hr).2⟩)
    (List.isChain_iff_pairwise.mp hchain)]
  have hm := M.evalTaskSteps_tasks_map tr.profile
    (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
  have htask_sum : ((M.routeStepRecords tr.route tr.profile tr.leaveTime).map
      (fun rec ↦ uTask rec.task)).sum = ∑ i ∈ tr.route.taskSet, uTask i := by
    rw [show ((M.routeStepRecords tr.route tr.profile tr.leaveTime).map
        (fun rec ↦ uTask rec.task)) = tr.route.tasks.map uTask from by
      rw [StochasticTravelModel.routeStepRecords_def]
      (conv_rhs => rw [← hm, List.map_map]); rfl]
    exact (sum_taskSet_eq_list_of_nodup uTask tr.route.tasks
      ((tr.route.isElementary_def).mp tr.isElementary) tr.route.taskSet
      (Route.mem_taskSet_iff tr.route)).symm
  have hwork_sum : (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
      (P.req tr.profile k : ℝ) * uWork k τ) = ∑ k : Fin P.numSkills,
        ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          (aggWorkforceUsage P M tr k τ : ℝ) * uWork k τ :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ hτ ↦ by
      rw [Finset.mem_Icc] at hτ; rw [aggWorkforceUsage_of_mem P M hτ.1 hτ.2]
  rw [htask_sum, hwork_sum, cgcRouteCoeff_def]

/-- Repaired arc-wise CGC increments telescope to `⌊cgcRouteCoeff P M uTask uWork tr⌋`. -/
theorem routeCGCIncrements_telescoping (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (uTask : Fin P.numTasks → ℝ) (uWork : Fin P.numSkills → ℕ → ℝ) (tr : TeamRoute P M) :
    (cgcPathEval 0 (routeCGCIncrements P M uTask uWork tr)).1 =
      ⌊cgcRouteCoeff P M uTask uWork tr⌋ := by
  rw [(cgc_path_telescoping_zero _).1, routeCGCIncrements_sum_eq P M uTask uWork tr]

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
  leaveTime := tl; profile := q; path := []; timing := StochasticTravelModel.initTimingState P tl
  perf := fun _ ↦ 1; cost := 0; cgcRes := fun _ ↦ 0
  cgcRes_nonneg := fun _ ↦ le_rfl; cgcRes_lt_one := fun _ ↦ zero_lt_one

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
  let inc : ι → ℝ := fun g ↦ -uTask g j + ∑ k : Fin P.numSkills,
    ∑ τ ∈ Finset.Icc prevTau st'.qTime, (P.req L.profile k : ℝ) * uWork g k τ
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
    timing := ⟨none, L.timing.dist, retTime⟩, perf := L.perf,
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

@[grind =]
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
    simp only [show Int.fract B < Int.fract A by linarith, show ¬ (T₂ < T₁) by linarith,
      ↓reduceIte]; linarith
  · have hcast : (⌊A⌋ : ℝ) - (⌊B⌋ : ℝ) = 0 := by exact_mod_cast hk
    by_cases hT : T₂ < T₁
    · simp only [show Int.fract B < Int.fract A by linarith, hT, ↓reduceIte]; linarith
    · simp only [show ¬ (Int.fract B < Int.fract A) by linarith, hT, ↓reduceIte]; linarith
  · have hcast : (⌊A⌋ : ℝ) - (⌊B⌋ : ℝ) = 1 := by exact_mod_cast hk
    simp only [show ¬ (Int.fract B < Int.fract A) by linarith, show T₂ < T₁ by linarith,
      ↓reduceIte]; linarith

private lemma cgc_sum_step_ineq {P : TaskRoutingProblem} {ι : Type*} (G : Finset ι)
    (psi : ι → ℝ) (L₁ L₂ : CGCLabel P ι) (inc : ι → ℝ) :
    L₁.cost + (∑ g ∈ G, (cgcCutWeight (L₁.cgcRes g) (inc g) : ℝ) * psi g) +
        (∑ g ∈ @Finset.filter _ (fun g ↦ cgcNextFrac (L₂.cgcRes g) (inc g) <
          cgcNextFrac (L₁.cgcRes g) (inc g)) (Classical.decPred _) G, psi g) =
      L₂.cost + (∑ g ∈ G, (cgcCutWeight (L₂.cgcRes g) (inc g) : ℝ) * psi g) +
        (L₁.cost + ∑ g ∈ cgcGtSet G L₁ L₂, psi g - L₂.cost) := by
  have h1 : (∑ g ∈ @Finset.filter _ (fun g ↦ cgcNextFrac (L₂.cgcRes g) (inc g) <
      cgcNextFrac (L₁.cgcRes g) (inc g)) (Classical.decPred _) G, psi g) = ∑ g ∈ G,
        (if cgcNextFrac (L₂.cgcRes g) (inc g) < cgcNextFrac (L₁.cgcRes g) (inc g) then (1 : ℝ)
          else 0) * psi g := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring
  have h2 : (∑ g ∈ cgcGtSet G L₁ L₂, psi g) =
      ∑ g ∈ G, (if L₂.cgcRes g < L₁.cgcRes g then (1 : ℝ) else 0) * psi g := by
    rw [cgcGtSet, Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring
  have hid : (∑ g ∈ G, (cgcCutWeight (L₁.cgcRes g) (inc g) : ℝ) * psi g) + ∑ g ∈ G,
        (if cgcNextFrac (L₂.cgcRes g) (inc g) < cgcNextFrac (L₁.cgcRes g) (inc g) then (1 : ℝ)
          else 0) * psi g = (∑ g ∈ G, (cgcCutWeight (L₂.cgcRes g) (inc g) : ℝ) * psi g) +
        ∑ g ∈ G, (if L₂.cgcRes g < L₁.cgcRes g then (1 : ℝ) else 0) * psi g := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [← add_mul, ← add_mul]
    exact congrArg (· * psi g) (cgc_step_penalty_identity (L₁.cgcRes_nonneg g)
      (L₁.cgcRes_lt_one g) (L₂.cgcRes_nonneg g) (L₂.cgcRes_lt_one g) (inc g))
  rw [h1, h2]; linarith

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
  intro L₁' L₂'
  rcases hdom with ⟨hprof, hloc, hperf, hfsd, hmed, hq, hcost, _⟩
  have hstep := M.stepTimingState_fsdLe_of_median_eq L₁.profile hloc hfsd hmed hq.le j
  have htq : M.quantileTravelTime (P.binOf L₁.timing.dist.median) L₁.timing.loc (some j) =
      M.quantileTravelTime (P.binOf L₂.timing.dist.median) L₂.timing.loc (some j) := by
    rw [hloc, hmed]
  have hq' : (M.stepTimingState L₁.profile L₁.timing j).qTime =
      (M.stepTimingState L₂.profile L₂.timing j).qTime := by
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.stepTimingState_def]
    dsimp only; rw [hprof, hq, htq]
  have hprev :
      (match L₁.timing.loc with | none => L₁.timing.qTime | some _ => L₁.timing.qTime + 1) =
        (match L₂.timing.loc with | none => L₂.timing.qTime | some _ => L₂.timing.qTime + 1) := by
    rw [hloc, hq]
  have hfsd' : FinDist.FsdLe (M.stepTimingState L₁.profile L₁.timing j).dist
      (M.stepTimingState L₂.profile L₂.timing j).dist := by rw [← hprof]; exact hstep.2.1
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
  refine ⟨hprof, by simp only [L₁', L₂', cgcExtendTask, M.stepTimingState_def], fun i ↦ ?_,
    hfsd', hq', ?_, fun g hg hnot ↦ ?_⟩
  · dsimp only [L₁', L₂', cgcExtendTask]; by_cases hij : i = j <;> simp [hij, hperf i]
  · rw [hgt_eq]; dsimp only [L₁', L₂', cgcExtendTask]
    simp_rw [hinc₂]; linarith [cgc_sum_step_ineq G psi L₁ L₂ inc, harc, hcost]
  · rw [mem_cgcGtSet_iff, not_and, not_lt] at hnot; exact hnot hg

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
      (∀ g, F.cgcRes g = (cgcPathEval (L.cgcRes g)
        (cgcTaskIncrements M L.profile (uTask g) (uWork g) L.timing tasks)).2) ∧
      F.cost = L.cost + cgcBaseTaskCost M dual L.profile L.timing tasks +
        ∑ g ∈ G, ((cgcPathEval (L.cgcRes g)
          (cgcTaskIncrements M L.profile (uTask g) (uWork g) L.timing tasks)).1 : ℝ) * psi g := by
  induction tasks generalizing L with
  | nil => simp [cgcBaseTaskCost, cgcTaskIncrements]
  | cons j rest ih =>
    let L₁ := cgcExtendTask M dual G psi uTask uWork L j; have ih₁ := ih L₁
    have hp : L₁.profile = L.profile := rfl
    have htim : L₁.timing = M.stepTimingState L.profile L.timing j := rfl
    refine ⟨ih₁.1, ih₁.2.1, ?_, ?_, fun g ↦ ?_, ?_⟩
    · rw [List.foldl_cons, ih₁.2.2.1]; simp [L₁, cgcExtendTask]
    · rw [List.foldl_cons, ih₁.2.2.2.1, hp, htim, StochasticTravelModel.evalTaskSteps_cons]
    · rw [List.foldl_cons, ih₁.2.2.2.2.1 g, hp, htim]
      simp [L₁, cgcExtendTask, cgcTaskIncrements, cgcPathEval_cons]
    · rw [List.foldl_cons, ih₁.2.2.2.2.2, hp, htim]; dsimp only [L₁, cgcExtendTask]
      simp only [cgcBaseTaskCost, cgcTaskIncrements, cgcPathEval_cons, Int.cast_add, add_mul,
        Finset.sum_add_distrib]; ring

private lemma cgcTaskIncrements_append_return_of_some {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (q : Fin P.numProfiles) (uT : Fin P.numTasks → ℝ)
    (uW : Fin P.numSkills → ℕ → ℝ) (retTime : ℕ) :
    ∀ (st : StochasticTravelModel.PathTimingState P) (rest : List (Fin P.numTasks)),
      (∃ x, st.loc = some x) →
      cgcTaskIncrements M q uT uW st rest ++ [∑ k : Fin P.numSkills,
        ∑ τ ∈ Finset.Icc ((M.evalTaskSteps q st rest).2.qTime + 1) retTime,
          (P.req q k : ℝ) * uW k τ] =
        evalCGCIncrements uT uW (P.req q) retTime (st.qTime + 1) (M.evalTaskSteps q st rest).1 := by
  intro st rest; induction rest generalizing st with
  | nil => intro _; rw [StochasticTravelModel.evalTaskSteps_nil]; rfl
  | cons j rest' ih =>
    rintro ⟨x, hx⟩; simp only [cgcTaskIncrements, StochasticTravelModel.evalTaskSteps_cons,
      List.cons_append, evalCGCIncrements, hx]
    exact congrArg (_ :: ·) (ih (M.stepTimingState q st j) ⟨j, by rw [M.stepTimingState_def]⟩)

private lemma cgcTaskIncrements_append_return {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (q : Fin P.numProfiles) (uT : Fin P.numTasks → ℝ)
    (uW : Fin P.numSkills → ℕ → ℝ) (retTime : ℕ) (st : StochasticTravelModel.PathTimingState P)
    (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    let prevTau := match st.loc with | none => st.qTime | some _ => st.qTime + 1
    cgcTaskIncrements M q uT uW st (j :: rest) ++ [∑ k : Fin P.numSkills,
      ∑ τ ∈ Finset.Icc ((M.evalTaskSteps q st (j :: rest)).2.qTime + 1) retTime,
        (P.req q k : ℝ) * uW k τ] =
      evalCGCIncrements uT uW (P.req q) retTime prevTau (M.evalTaskSteps q st (j :: rest)).1 := by
  intro prevTau; cases hloc : st.loc with
  | none =>
    simp only [cgcTaskIncrements, StochasticTravelModel.evalTaskSteps_cons, List.cons_append,
      evalCGCIncrements, prevTau, hloc]
    exact congrArg (_ :: ·) (cgcTaskIncrements_append_return_of_some M q uT uW retTime
      (M.stepTimingState q st j) rest ⟨j, by rw [M.stepTimingState_def]⟩)
  | some x =>
    simpa [prevTau, hloc] using
      cgcTaskIncrements_append_return_of_some M q uT uW retTime st (j :: rest) ⟨x, hloc⟩

private lemma cgcBaseTaskCost_eq_chainWeightWith {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles) :
    ∀ (st : StochasticTravelModel.PathTimingState P) (rest : List (Fin P.numTasks)),
      (∃ x, st.loc = some x) →
      cgcBaseTaskCost M dual q st rest = chainWeightWith P M dual q (P.req q) st rest := by
  intro st rest; induction rest generalizing st with
  | nil => intro _; simp [cgcBaseTaskCost]
  | cons j rest' ih =>
    rintro ⟨x, hx⟩; simp only [cgcBaseTaskCost, cgcArcReducedCostInc, hx, chainWeightWith_cons,
      labelWorkforcePenalty_def]
    exact congrArg (_ + ·) (ih (M.stepTimingState q st j) ⟨j, by rw [M.stepTimingState_def]⟩)

private lemma cgcBaseTaskCost_init_eq_ampPrefixWeight {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (tl : ℕ) (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    cgcBaseTaskCost M dual q (StochasticTravelModel.initTimingState P tl) (j :: rest) =
      ampPrefixWeight P M dual q tl (j :: rest) := by
  simp only [cgcBaseTaskCost, cgcArcReducedCostInc, StochasticTravelModel.initTimingState_def,
    ampPrefixWeight_def, prefixWeightWith_cons, labelWorkforcePenalty_def]
  exact congrArg (_ + ·) (cgcBaseTaskCost_eq_chainWeightWith M dual q
    (M.stepTimingState q ⟨none, FinDist.dirac tl, tl⟩ j) rest ⟨j, by rw [M.stepTimingState_def]⟩)

private noncomputable def cgcSuffixIncs {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ)
    (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks)) (ret : ℕ) :
    List ℝ :=
  cgcTaskIncrements M q uT uW st tasks ++ [∑ k : Fin P.numSkills,
    ∑ τ ∈ Finset.Icc ((M.evalTaskSteps q st tasks).2.qTime + 1) ret, (P.req q k : ℝ) * uW k τ]

private lemma cgcExtendSuffixReturn_cost_decomp {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) {ι : Type*} (dual : DualSolution P) (G : Finset ι)
    (psi : ι → ℝ) (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L : CGCLabel P ι) (tasks : List (Fin P.numTasks)) :
    let qEnd := (M.evalTaskSteps L.profile L.timing tasks).2.qTime
    let S := cgcExtendSuffixReturn M dual G psi uTask uWork L tasks
    S.cost = L.cost + (cgcBaseTaskCost M dual L.profile L.timing tasks -
        labelWorkforcePenalty P dual (P.req L.profile) (qEnd + 1) S.timing.qTime) +
      ∑ g ∈ G, (⌊L.cgcRes g +
        (cgcSuffixIncs M L.profile (uTask g) (uWork g) L.timing tasks S.timing.qTime).sum⌋ : ℝ) *
        psi g := by
  intro qEnd S
  obtain ⟨_, hFp, _, hFt, hFr, hFc⟩ := cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L
  let F := tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L
  have hS_def : S.cost = F.cost -
      labelWorkforcePenalty P dual (P.req F.profile) (F.timing.qTime + 1) S.timing.qTime +
      ∑ g ∈ G, (cgcCutWeight (F.cgcRes g) (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc
        (F.timing.qTime + 1) S.timing.qTime, (P.req F.profile k : ℝ) * uWork g k τ) : ℝ) *
        psi g := by
    dsimp only [S, cgcExtendSuffixReturn, cgcExtendReturn]; rw [labelWorkforcePenalty_def]
  have hcgc : (∑ g ∈ G, ((cgcPathEval (L.cgcRes g) (cgcTaskIncrements M L.profile (uTask g)
      (uWork g) L.timing tasks)).1 : ℝ) * psi g) + (∑ g ∈ G, (cgcCutWeight (F.cgcRes g)
        (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc (F.timing.qTime + 1) S.timing.qTime,
          (P.req F.profile k : ℝ) * uWork g k τ) : ℝ) * psi g) = ∑ g ∈ G, (⌊L.cgcRes g +
        (cgcSuffixIncs M L.profile (uTask g) (uWork g) L.timing tasks S.timing.qTime).sum⌋ : ℝ) *
        psi g := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hFr g, hFp, hFt, ← add_mul, ← Int.cast_add, ← show ∀ init incs x,
      (cgcPathEval init (incs ++ [x])).1 = (cgcPathEval init incs).1 +
        cgcCutWeight (cgcPathEval init incs).2 x from
      fun init incs x ↦ congrArg Prod.fst (cgcPathEval_append_singleton init incs x),
      (cgc_path_telescoping (L.cgcRes g) (L.cgcRes_nonneg g) (L.cgcRes_lt_one g) _).1,
      ← cgcSuffixIncs]
  rw [hFp, hFt] at hcgc; rw [hS_def, hFp, hFc, hFt]; dsimp only [qEnd]; linarith [hcgc]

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
  let L₀ : CGCLabel P ι := cgcInitLabel P tr.profile tr.leaveTime
  let st₀ := StochasticTravelModel.initTimingState P tr.leaveTime
  let F := tr.route.tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₀
  have hF_tim : F.timing = (M.evalTaskSteps tr.profile st₀ tr.route.tasks).2 :=
    (cgcExtendTask_foldl_spec M dual G psi uTask uWork tr.route.tasks L₀).2.2.2.1
  have hret_eq : (cgcExtendSuffixReturn M dual G psi uTask uWork L₀ tr.route.tasks).timing.qTime =
      tr.returnTime := by
    change F.timing.qTime + M.quantileTravelTime (P.binOf F.timing.dist.median)
        F.timing.loc none = tr.returnTime
    rw [hF_tim, TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
      StochasticTravelModel.routeFinalTaskState_def]
  obtain ⟨j, rest, htasks⟩ := List.exists_cons_of_ne_nil tr.route.tasks_ne_nil
  have hbase_eq : cgcBaseTaskCost M dual tr.profile st₀ tr.route.tasks - labelWorkforcePenalty P
      dual (P.req tr.profile) ((M.evalTaskSteps tr.profile st₀ tr.route.tasks).2.qTime + 1)
      tr.returnTime = ampReducedCost P M dual tr := by
    rw [← pathWeight_eq_ampReducedCost P M dual tr]; dsimp only [st₀]
    conv_lhs => rw [htasks]
    conv_rhs => rw [htasks]
    rw [cgcBaseTaskCost_init_eq_ampPrefixWeight, ampPathWeight_cons, ampArcWeightEnd_def,
      StochasticTravelModel.evalTaskSteps_cons, show (M.evalTaskSteps tr.profile
        (M.stepTimingState tr.profile (StochasticTravelModel.initTimingState P tr.leaveTime) j)
        rest).2.qTime + M.quantileTravelTime (P.binOf (M.evalTaskSteps tr.profile
          (M.stepTimingState tr.profile (StochasticTravelModel.initTimingState P tr.leaveTime) j)
          rest).2.dist.median) (M.evalTaskSteps tr.profile (M.stepTimingState tr.profile
            (StochasticTravelModel.initTimingState P tr.leaveTime) j) rest).2.loc none =
          tr.returnTime from by
        have hF : (M.evalTaskSteps tr.profile (M.stepTimingState tr.profile st₀ j) rest).2 =
            F.timing := by rw [hF_tim, htasks, StochasticTravelModel.evalTaskSteps_cons]
        rw [show StochasticTravelModel.initTimingState P tr.leaveTime = st₀ from rfl, hF]
        exact hret_eq]
    ring
  have hcgc_eq : ∀ g, (cgcSuffixIncs M tr.profile (uTask g) (uWork g) st₀ tr.route.tasks
      tr.returnTime).sum = cgcRouteCoeff P M (uTask g) (uWork g) tr := fun g ↦ by
    rw [← routeCGCIncrements_sum_eq P M (uTask g) (uWork g) tr]; refine congrArg List.sum ?_
    rw [routeCGCIncrements, StochasticTravelModel.routeStepRecords_def, cgcSuffixIncs, htasks]
    simpa [st₀, StochasticTravelModel.initTimingState_def] using cgcTaskIncrements_append_return
      M tr.profile (uTask g) (uWork g) tr.returnTime st₀ j rest
  change (cgcExtendSuffixReturn M dual G psi uTask uWork L₀ tr.route.tasks).cost = _
  rw [cgcExtendSuffixReturn_cost_decomp, hret_eq]
  dsimp only [L₀, cgcInitLabel]; dsimp only [st₀] at hbase_eq hcgc_eq
  simp_rw [zero_add, hbase_eq, hcgc_eq]

private lemma cgcExtendSuffixReturn_leaveTime {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) {ι : Type*} (dual : DualSolution P) (G : Finset ι)
    (psi : ι → ℝ) (uTask : ι → Fin P.numTasks → ℝ) (uWork : ι → Fin P.numSkills → ℕ → ℝ)
    (L : CGCLabel P ι) (tasks : List (Fin P.numTasks)) :
    (cgcExtendSuffixReturn M dual G psi uTask uWork L tasks).leaveTime = L.leaveTime :=
  (cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L).1

private lemma forall_of_forall₂ {α : Type*} {R : α → α → Prop} {P₁ P₂ : α → Prop}
    {l₁ l₂ : List α} (hf : List.Forall₂ R l₁ l₂) (himp : ∀ a b, R a b → P₂ b → P₁ a)
    (hp : ∀ b ∈ l₂, P₂ b) : ∀ a ∈ l₁, P₁ a := by
  induction hf with
  | nil => intro _ ha; cases ha
  | cons hab _ ih =>
    intro a ha; rcases List.mem_cons.mp ha with rfl | htl
    exacts [himp _ _ hab (hp _ (List.mem_cons_self ..)),
      ih (fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)) a htl]

private lemma sum_taskExpectedCost_le_of_forall₂ (P : TaskRoutingProblem)
    {l₁ l₂ : List (StochasticTravelModel.TaskStepRecord P)}
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist) l₁ l₂) :
    (l₁.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum ≤
      (l₂.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum := by
  induction hfor with
  | nil => exact le_rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h.1 ▸ taskExpectedCost_le_of_fsdLe P _ h.2) ih

private lemma cgc_floor_add_le_of_le {T₁ T₂ δ₁ δ₂ : ℝ} (h11 : T₁ < 1) (h20 : 0 ≤ T₂)
    (hδ : δ₁ ≤ δ₂) :
    (⌊T₁ + δ₁⌋ : ℝ) ≤ (⌊T₂ + δ₂⌋ : ℝ) + (if T₂ < T₁ then (1 : ℝ) else 0) := by
  let c : ℤ := if T₂ < T₁ then 1 else 0
  have hc_real : (c : ℝ) = if T₂ < T₁ then (1 : ℝ) else 0 := by dsimp only [c]; split_ifs <;> simp
  have hT : (0 : ℝ) ≤ T₂ - T₁ + (c : ℝ) := by rw [hc_real]; split_ifs <;> linarith
  have hnot : ¬ (⌊T₂ + δ₂⌋ + c - ⌊T₁ + δ₁⌋ ≤ -1) := by
    intro hle; have hreal : ((⌊T₂ + δ₂⌋ + c - ⌊T₁ + δ₁⌋ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
    push_cast at hreal; linarith [Int.floor_add_fract (T₁ + δ₁), Int.floor_add_fract (T₂ + δ₂),
      Int.fract_nonneg (T₁ + δ₁), Int.fract_lt_one (T₂ + δ₂)]
  have hcast : ((⌊T₁ + δ₁⌋ : ℤ) : ℝ) ≤ ((⌊T₂ + δ₂⌋ + c : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
  push_cast at hcast; linarith [hc_real]

private lemma evalTaskSteps_qTime_chain {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) :
    ∀ (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks)),
      (∀ rec ∈ (M.evalTaskSteps q st tasks).1,
        st.qTime < rec.qTime ∧ rec.qTime ≤ (M.evalTaskSteps q st tasks).2.qTime) ∧
        ((M.evalTaskSteps q st tasks).1.map StochasticTravelModel.TaskStepRecord.qTime).Pairwise
          (· < ·) := by
  intro st tasks; induction tasks generalizing st with
  | nil => simp
  | cons j rest ih =>
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.mem_cons, List.map_cons,
      List.pairwise_cons]
    obtain ⟨hb, hp⟩ := ih (M.stepTimingState q st j); have hgt := M.stepTimingState_qTime_gt q st j
    refine ⟨fun rec hrec ↦ ?_, fun q' hq' ↦ ?_, hp⟩
    · rcases hrec with rfl | hrest
      exacts [⟨hgt, M.evalTaskSteps_qTime_le_final q _ rest⟩,
        ⟨hgt.trans (hb rec hrest).1, (hb rec hrest).2⟩]
    · obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hq'; exact (hb rec hrec).1

private lemma cgcPrevTau_le_of_lt {P : TaskRoutingProblem}
    {st : StochasticTravelModel.PathTimingState P} {t : ℕ} (h : st.qTime < t) :
    (match st.loc with | none => st.qTime | some _ => st.qTime + 1) ≤ t := by
  cases st.loc <;> dsimp <;> omega

private lemma cgcBaseTaskCost_eq_of_cons {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks)
    (rest : List (Fin P.numTasks)) :
    let prevTau := match st.loc with | none => st.qTime | some _ => st.qTime + 1
    cgcBaseTaskCost M dual q st (j :: rest) =
      ((M.evalTaskSteps q st (j :: rest)).1.map
          (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum -
        ((j :: rest).map dual.mu).sum - labelWorkforcePenalty P dual (P.req q) prevTau
          (M.evalTaskSteps q st (j :: rest)).2.qTime := by
  intro prevTau; cases hloc : st.loc with
  | none =>
    simp only [cgcBaseTaskCost, cgcArcReducedCostInc, hloc, prevTau,
      cgcBaseTaskCost_eq_chainWeightWith M dual q (M.stepTimingState q st j) rest
        ⟨j, by rw [M.stepTimingState_def]⟩,
      chainWeightWith_eq, StochasticTravelModel.evalTaskSteps_cons, List.map_cons, List.sum_cons,
      labelWorkforcePenalty_def]
    have hsplit := labelWorkforcePenalty_split P dual (P.req q)
      (M.stepTimingState_qTime_gt q st j).le
      (M.evalTaskSteps_qTime_le_final q (M.stepTimingState q st j) rest)
    simp only [labelWorkforcePenalty_def] at hsplit; linarith
  | some x =>
    rw [cgcBaseTaskCost_eq_chainWeightWith M dual q st (j :: rest) ⟨x, hloc⟩, chainWeightWith_eq]
    simp [prevTau, hloc]

private lemma cgcSuffix_base_le {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles)
    (st₁ st₂ : StochasticTravelModel.PathTimingState P) (hloc : st₁.loc = st₂.loc)
    (hq : st₁.qTime = st₂.qTime) (tasks : List (Fin P.numTasks)) {ret₁ ret₂ : ℕ}
    (hFq₁ : (M.evalTaskSteps q st₁ tasks).2.qTime ≤ ret₁)
    (hFq₂ : (M.evalTaskSteps q st₂ tasks).2.qTime ≤ ret₂) (hret : ret₁ ≤ ret₂)
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q st₁ tasks).1 (M.evalTaskSteps q st₂ tasks).1) :
    cgcBaseTaskCost M dual q st₁ tasks - labelWorkforcePenalty P dual (P.req q)
        ((M.evalTaskSteps q st₁ tasks).2.qTime + 1) ret₁ ≤
      cgcBaseTaskCost M dual q st₂ tasks - labelWorkforcePenalty P dual (P.req q)
        ((M.evalTaskSteps q st₂ tasks).2.qTime + 1) ret₂ := by
  cases tasks with
  | nil =>
    simp only [cgcBaseTaskCost, StochasticTravelModel.evalTaskSteps_nil]
    linarith [labelWorkforcePenalty_mono_interval P dual (P.req q) (congrArg (· + 1) hq).symm.le
      hret]
  | cons j rest =>
    rw [cgcBaseTaskCost_eq_of_cons, cgcBaseTaskCost_eq_of_cons]
    let p₁ := match st₁.loc with | none => st₁.qTime | some _ => st₁.qTime + 1
    let p₂ := match st₂.loc with | none => st₂.qTime | some _ => st₂.qTime + 1
    have hp_eq : p₂ = p₁ := by dsimp only [p₁, p₂]; rw [← hloc, ← hq]
    have h1 := cgcPrevTau_le_of_lt (M.evalTaskSteps_qTime_lt_final_of_ne_nil q st₁
      (List.cons_ne_nil j rest))
    have h2 := cgcPrevTau_le_of_lt (M.evalTaskSteps_qTime_lt_final_of_ne_nil q st₂
      (List.cons_ne_nil j rest))
    have hs1 := labelWorkforcePenalty_split P dual (P.req q) h1 hFq₁
    have hs2 := labelWorkforcePenalty_split P dual (P.req q) h2 hFq₂
    have hsum := sum_taskExpectedCost_le_of_forall₂ P hfor
    have hpen := labelWorkforcePenalty_mono_interval P dual (P.req q) hp_eq.le hret
    change _ - labelWorkforcePenalty P dual (P.req q) _ _ ≤
      _ - labelWorkforcePenalty P dual (P.req q) _ _; linarith

private lemma cgcSuffix_inc_sum_le {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (uT : Fin P.numTasks → ℝ) (uW : Fin P.numSkills → ℕ → ℝ)
    (huW : ∀ k τ, 0 ≤ uW k τ) (st₁ st₂ : StochasticTravelModel.PathTimingState P)
    (hloc : st₁.loc = st₂.loc) (hq : st₁.qTime = st₂.qTime) (tasks : List (Fin P.numTasks))
    {ret₁ ret₂ : ℕ} (hFq₁ : (M.evalTaskSteps q st₁ tasks).2.qTime ≤ ret₁)
    (hFq₂ : (M.evalTaskSteps q st₂ tasks).2.qTime ≤ ret₂) (hret : ret₁ ≤ ret₂) :
    (cgcSuffixIncs M q uT uW st₁ tasks ret₁).sum ≤
      (cgcSuffixIncs M q uT uW st₂ tasks ret₂).sum := by
  have hwork : ∀ a r₁ r₂, r₁ ≤ r₂ →
      (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc a r₁, (P.req q k : ℝ) * uW k τ) ≤
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc a r₂, (P.req q k : ℝ) * uW k τ :=
    fun a r₁ r₂ hle ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun τ hτ ↦ by rw [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans hle⟩)
      (fun τ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (huW k τ))
  cases tasks with
  | nil =>
    simp only [cgcSuffixIncs, cgcTaskIncrements, List.nil_append, List.sum_singleton,
      StochasticTravelModel.evalTaskSteps_nil, hq]; exact hwork _ _ _ hret
  | cons j rest =>
    let p₁ := match st₁.loc with | none => st₁.qTime | some _ => st₁.qTime + 1
    have hp_eq : (match st₂.loc with | none => st₂.qTime | some _ => st₂.qTime + 1) = p₁ := by
      dsimp only [p₁]; rw [← hloc, ← hq]
    obtain ⟨hb₁, hp₁⟩ := evalTaskSteps_qTime_chain M q st₁ (j :: rest)
    obtain ⟨hb₂, hp₂⟩ := evalTaskSteps_qTime_chain M q st₂ (j :: rest)
    have hm1 : (M.evalTaskSteps q st₁ (j :: rest)).1.map (fun rec ↦ uT rec.task) =
        (j :: rest).map uT := by
      conv_rhs => rw [← M.evalTaskSteps_tasks_map q st₁ (j :: rest)]
      rw [List.map_map]; rfl
    have hm2 : (M.evalTaskSteps q st₂ (j :: rest)).1.map (fun rec ↦ uT rec.task) =
        (j :: rest).map uT := by
      conv_rhs => rw [← M.evalTaskSteps_tasks_map q st₂ (j :: rest)]
      rw [List.map_map]; rfl
    rw [cgcSuffixIncs, cgcSuffixIncs, cgcTaskIncrements_append_return M q uT uW ret₁ st₁ j rest,
      cgcTaskIncrements_append_return M q uT uW ret₂ st₂ j rest,
      evalCGCIncrements_sum uT uW (P.req q) ret₁ p₁ _
        (fun r hr ↦ ⟨cgcPrevTau_le_of_lt (hb₁ r hr).1, (hb₁ r hr).2.trans hFq₁⟩) hp₁, hp_eq,
      evalCGCIncrements_sum uT uW (P.req q) ret₂ p₁ _
        (fun r hr ↦ ⟨hp_eq ▸ cgcPrevTau_le_of_lt (hb₂ r hr).1, (hb₂ r hr).2.trans hFq₂⟩) hp₂,
      hm1, hm2]
    linarith [hwork p₁ ret₁ ret₂ hret]

/-- Suffix reduced-cost and feasibility preservation for `DominatesWithCGC` under time-bin FSD
monotonicity (`IsBinFsdMonotone`) and nonnegative CGC workforce multipliers `uWork ≥ 0`. -/
theorem dominatesWithCGC_suffix {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hmono : M.IsBinFsdMonotone) {ι : Type*} (dual : DualSolution P) (G : Finset ι)
    (psi : ι → ℝ) (hpsi : ∀ g ∈ G, 0 ≤ psi g) (uTask : ι → Fin P.numTasks → ℝ)
    (uWork : ι → Fin P.numSkills → ℕ → ℝ) (huW : ∀ g ∈ G, ∀ k τ, 0 ≤ uWork g k τ)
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
  intro S₁ S₂; rcases hdom with ⟨hprof, hloc, _, hfsd, _, hq, hcost, _⟩
  let F₁ := tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₁
  let F₂ := tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₂
  have hF₁ := (cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L₁).2.2.2.1
  have hF₂ := (cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L₂).2.2.2.1
  have hev := M.evalTaskSteps_fsdLe_of_binMono hmono L₁.profile hloc hfsd hq.le tasks
  have hret_le : S₁.timing.qTime ≤ S₂.timing.qTime := by
    have hF_loc : F₁.timing.loc = F₂.timing.loc := by rw [hF₁, hF₂, ← hprof]; exact hev.1
    have hmed' : F₁.timing.dist.median ≤ F₂.timing.dist.median := by
      rw [hF₁, hF₂, ← hprof, FinDist.median_def, FinDist.median_def]
      exact FinDist.quantile_le_of_fsdLe hev.2.1 (by norm_num)
    have hq_ret : M.quantileTravelTime (P.binOf F₁.timing.dist.median) F₁.timing.loc none ≤
        M.quantileTravelTime (P.binOf F₂.timing.dist.median) F₂.timing.loc none := by
      rw [hF_loc]; simp only [StochasticTravelModel.quantileTravelTime_def]
      exact FinDist.quantile_le_of_fsdLe (M.isBinFsdMonotone_def.mp hmono _ _ hmed' _ none)
        P.gamma_le_one
    exact Nat.add_le_add (by rw [hF₁, hF₂, ← hprof]; exact hev.2.2.1) hq_ret
  have hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps L₁.profile L₁.timing tasks).1
      (M.evalTaskSteps L₂.profile L₂.timing tasks).1 := by
    rw [← hprof]; exact hev.2.2.2.imp (fun _ _ ⟨ht, hf, _⟩ ↦ ⟨ht, hf⟩)
  have hFr₁ : (M.evalTaskSteps L₁.profile L₁.timing tasks).2.qTime ≤ S₁.timing.qTime := by
    rw [← hF₁]; exact Nat.le_add_right _ _
  have hFr₂ : (M.evalTaskSteps L₁.profile L₂.timing tasks).2.qTime ≤ S₂.timing.qTime := by
    rw [hprof, ← hF₂]; exact Nat.le_add_right _ _
  have hbase_le := cgcSuffix_base_le M dual L₁.profile L₁.timing L₂.timing hloc hq tasks
    hFr₁ hFr₂ hret_le (by rw [← hprof] at hfor; exact hfor)
  have hS₁_le : S₁.cost ≤ S₂.cost := by
    dsimp only [S₁, S₂]; rw [cgcExtendSuffixReturn_cost_decomp, cgcExtendSuffixReturn_cost_decomp]
    have hgt : ∑ g ∈ cgcGtSet G L₁ L₂, psi g =
        ∑ g ∈ G, (if L₂.cgcRes g < L₁.cgcRes g then (1 : ℝ) else 0) * psi g := by
      rw [cgcGtSet, Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring
    have hcgc_sum : (∑ g ∈ G, (⌊L₁.cgcRes g + (cgcSuffixIncs M L₁.profile (uTask g) (uWork g)
        L₁.timing tasks S₁.timing.qTime).sum⌋ : ℝ) * psi g) ≤ (∑ g ∈ G, (⌊L₂.cgcRes g +
          (cgcSuffixIncs M L₂.profile (uTask g) (uWork g) L₂.timing tasks S₂.timing.qTime).sum⌋ :
          ℝ) * psi g) + ∑ g ∈ cgcGtSet G L₁ L₂, psi g := by
      rw [hgt, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun g hg ↦ ?_; rw [← add_mul]
      have hinc := cgcSuffix_inc_sum_le M L₁.profile (uTask g) (uWork g) (huW g hg)
        L₁.timing L₂.timing hloc hq tasks hFr₁ hFr₂ hret_le
      rw [← hprof]; exact mul_le_mul_of_nonneg_right (cgc_floor_add_le_of_le
        (L₁.cgcRes_lt_one g) (L₂.cgcRes_nonneg g) hinc) (hpsi g hg)
    rw [← hprof] at hcgc_sum ⊢; linarith [hbase_le, hcgc_sum, hcost]
  refine ⟨hS₁_le, ?_, fun τ hτ ↦ ?_⟩
  · refine forall_of_forall₂ hfor (fun r₁ r₂ hr hr₂ ↦ ?_) hfeas₂; rw [hr.1]
    exact ⟨satisfiesChanceConstraint_of_fsdLe P hr.2 hr₂.1,
      satisfiesExtTimeWindow_of_fsdLe P hr.2 hr₂.2⟩
  · rw [Finset.mem_Icc, cgcExtendSuffixReturn_leaveTime] at hτ
    rcases le_or_gt τ L₁.timing.qTime with hle | hgt
    · exact hhor₁ (Finset.mem_Icc.mpr ⟨hτ.1, hle⟩)
    · exact hhor₂ (Finset.mem_Icc.mpr ⟨by rw [← hq]; exact hgt.le, hτ.2.trans hret_le⟩)

/-- Companion to `dominatesWithCGC_suffix` constructing the feasible `TeamRoute` `tr₁` on
`L₁.path ++ tasks` and equating `S₁.cost` to its CGC-augmented reduced cost when `L₁` starts from
`cgcInitLabel`. -/
theorem dominatesWithCGC_suffix_teamRoute {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hmono : M.IsBinFsdMonotone) {ι : Type*} (dual : DualSolution P) (G : Finset ι)
    (psi : ι → ℝ) (hpsi : ∀ g ∈ G, 0 ≤ psi g) (uTask : ι → Fin P.numTasks → ℝ)
    (uWork : ι → Fin P.numSkills → ℕ → ℝ) (huW : ∀ g ∈ G, ∀ k τ, 0 ≤ uWork g k τ)
    {L₁ L₂ : CGCLabel P ι} (hdom : DominatesWithCGC G psi L₁ L₂) (hnd₁ : L₁.path.Nodup)
    (htiming₁ : L₁.timing = (M.evalTaskSteps L₁.profile
      (StochasticTravelModel.initTimingState P L₁.leaveTime) L₁.path).2)
    (hcompat₁ : ∀ i ∈ L₁.path, L₁.profile ∈ P.compatProfiles i)
    (hfeas₁ : ∀ rec ∈ (M.evalTaskSteps L₁.profile
      (StochasticTravelModel.initTimingState P L₁.leaveTime) L₁.path).1,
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
    S₁.cost ≤ S₂.cost ∧ ∃ tr₁ : TeamRoute P M, tr₁.route.tasks = L₁.path ++ tasks ∧
      tr₁.profile = L₁.profile ∧ tr₁.leaveTime = L₁.leaveTime ∧
      (L₁ = L₁.path.foldl (cgcExtendTask M dual G psi uTask uWork)
          (cgcInitLabel P L₁.profile L₁.leaveTime) →
        S₁.cost = ampReducedCost P M dual tr₁ +
          ∑ g ∈ G, (⌊cgcRouteCoeff P M (uTask g) (uWork g) tr₁⌋ : ℝ) * psi g) := by
  intro S₁ S₂
  obtain ⟨hcost_le, hsuf_feas, hhor_S₁⟩ :=
    dominatesWithCGC_suffix M hmono dual G psi hpsi uTask uWork huW hdom tasks hfeas₂ hhor₁ hhor₂
  let r₁ : Route P.numTasks := ⟨L₁.path ++ tasks, List.append_ne_nil_of_right_ne_nil L₁.path hne⟩
  have htr₁_feas : IsFeasibleTeamRoute P M r₁ L₁.profile L₁.leaveTime := by
    rw [isFeasibleTeamRoute_def]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Route.isElementary_def, List.nodup_append]; refine ⟨hnd₁, hnd₂, fun a ha b hb heq ↦ ?_⟩
      subst heq; have h1 := hperf₁ a ha; have h2 := hperf₂ a hb; have hle := hdom.2.2.1 a; omega
    · rw [TaskRoutingProblem.mem_routeProfiles_iff]; intro i hi
      rw [Route.mem_taskSet_iff, List.mem_append] at hi
      rcases hi with hi | hi; exacts [hcompat₁ i hi, hcompat₂ i hi]
    · have hF₁_tim : (tasks.foldl (cgcExtendTask M dual G psi uTask uWork) L₁).timing =
          M.routeFinalTaskState r₁ L₁.profile L₁.leaveTime := by
        rw [(cgcExtendTask_foldl_spec M dual G psi uTask uWork tasks L₁).2.2.2.1,
          StochasticTravelModel.routeFinalTaskState_def]
        dsimp only [r₁]; rw [M.evalTaskSteps_append]; dsimp only; rw [← htiming₁]
      rw [show M.routeReturnTime r₁ L₁.profile L₁.leaveTime = S₁.timing.qTime from by
          rw [StochasticTravelModel.routeReturnTime_def, ← hF₁_tim]; rfl,
        ← cgcExtendSuffixReturn_leaveTime M dual G psi uTask uWork L₁ tasks]; exact hhor_S₁
    · intro rec hrec; rw [StochasticTravelModel.routeStepRecords_def] at hrec
      dsimp only [r₁] at hrec; rw [M.evalTaskSteps_append] at hrec; dsimp only at hrec
      rw [← htiming₁, List.mem_append] at hrec
      rcases hrec with hrec | hrec; exacts [hfeas₁ rec hrec, hsuf_feas rec hrec]
  let tr₁ : TeamRoute P M := ⟨r₁, L₁.profile, L₁.leaveTime, htr₁_feas⟩
  refine ⟨hcost_le, tr₁, rfl, rfl, rfl, fun hinit ↦ ?_⟩
  rw [show S₁ = cgcExtendSuffixReturn M dual G psi uTask uWork
      (cgcInitLabel P tr₁.profile tr₁.leaveTime) tr₁.route.tasks from by
    change cgcExtendReturn M dual G psi uWork (tasks.foldl
        (cgcExtendTask M dual G psi uTask uWork) L₁) = cgcExtendReturn M dual G psi uWork
      ((L₁.path ++ tasks).foldl (cgcExtendTask M dual G psi uTask uWork)
        (cgcInitLabel P L₁.profile L₁.leaveTime)); rw [List.foldl_append, ← hinit]]
  exact cgcExtendSuffixReturn_cost_eq_ampReducedCost P M dual G psi uTask uWork tr₁

end Rank1CGCs

end Papers.arxiv_2405_20912
