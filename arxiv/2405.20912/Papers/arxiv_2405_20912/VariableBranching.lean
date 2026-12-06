module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20912.Defs
import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_20912.BranchingStrategies

/-!
# Rule 3 Variable Branching and Forbidden-Prefix Dominance Guards

Formalization under standard Lean axioms of Rule 3 variable branching, forbidden-tour arc-segment
resources, DRMP skill-composition skipping, and the soundness and necessity of the forbidden-prefix
dominance guard from Section 5.5 of Hagn, Kolisch,
Dall'Olio, and Weltge (`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.forbidRouteBranch`, `Papers.arxiv_2405_20912.forceRouteBranch`,
  `Papers.arxiv_2405_20912.binary_route_branch_partition`: Rule 3 binary branching on route
  variables $\lambda^{r^*}_{q^*} = 0$ and $\lambda^{r^*}_{q^*} = 1$.
- `Papers.arxiv_2405_20912.forceRouteBranch_residual_amp`,
  `Papers.arxiv_2405_20912.disjoint_taskSet_of_partitioning_forceRouteBranch`,
  `Papers.arxiv_2405_20912.forceRouteBranch_residual_dmp`: residual covering, cumulative/exact
  skill-supply reduction, and task-disjointness under forced route fixing.
- `Papers.arxiv_2405_20912.forbiddenSegmentCount`,
  `Papers.arxiv_2405_20912.forbiddenSegmentCount_append_singleton_open`,
  `Papers.arxiv_2405_20912.forbiddenSegmentCount_eq_length_add_one_iff`,
  `Papers.arxiv_2405_20912.disaggTeamRoute_ne_iff`: forbidden-tour arc-segment resource
  characterization and DRMP skill-composition skip.
- `Papers.arxiv_2405_20912.prefix_guard_preserves_nonforbidden`,
  `Papers.arxiv_2405_20912.unguarded_prefix_dominance_cuts_optimal`: soundness and strict
  necessity of the forbidden-prefix dominance guard on a genuine 3-task problem.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.5, `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Section 5.5 Rule 3: Branching on Variables and Forbidden-Route Guards -/

section VariableBranching

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Left child constraint for Rule 3 (forbidding `trStar`): $\lambda^{r^*}_{q^*} = 0$. -/
def forbidRouteBranch (trStar : TeamRoute P M) (lam : TeamRoute P M →₀ ℝ) : Prop := lam trStar = 0

theorem forbidRouteBranch_def (trStar : TeamRoute P M) (lam : TeamRoute P M →₀ ℝ) :
    forbidRouteBranch P M trStar lam = (lam trStar = 0) := by rfl

/-- Right child constraint for Rule 3 (forcing `trStar`): $\lambda^{r^*}_{q^*} = 1$. -/
def forceRouteBranch (trStar : TeamRoute P M) (lam : TeamRoute P M →₀ ℝ) : Prop := lam trStar = 1

theorem forceRouteBranch_def (trStar : TeamRoute P M) (lam : TeamRoute P M →₀ ℝ) :
    forceRouteBranch P M trStar lam = (lam trStar = 1) := by rfl

/-- Binary partition soundness for Rule 3. -/
theorem binary_route_branch_partition (trStar : TeamRoute P M) (lam : TeamRoute P M →₀ ℕ)
    (hbin : lam trStar ≤ 1) :
    let lamR : TeamRoute P M →₀ ℝ := lam.mapRange (Nat.cast : ℕ → ℝ) Nat.cast_zero
    forbidRouteBranch P M trStar lamR ∨ forceRouteBranch P M trStar lamR := by
  intro lamR
  have hval : lamR trStar = (lam trStar : ℝ) := Finsupp.mapRange_apply
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbin with h0 | h1
  · exact Or.inl (by rw [forbidRouteBranch_def, hval, h0, Nat.cast_zero])
  · exact Or.inr (by rw [forceRouteBranch_def, hval, h1, Nat.cast_one])

private lemma finsupp_residual_linear {α : Type*} (lam : α →₀ ℕ) (a : α) (ha : 1 ≤ lam a)
    (g : α → ℕ → ℕ) (hg0 : ∀ x, g x 0 = 0) (hga : ∀ x b c, g x (b + c) = g x b + g x c) :
    lam.sum g = (lam - Finsupp.single a 1).sum g + g a 1 := by
  classical
  have hadd : (lam - Finsupp.single a 1) + Finsupp.single a 1 = lam := by
    ext x; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  conv_lhs => rw [← hadd]
  rw [Finsupp.sum_add_index' hg0 hga, Finsupp.sum_single_index (hg0 a)]

/-- Residual AMP covering and cumulative supply reduction when forcing `lam trStar = 1`. -/
theorem forceRouteBranch_residual_amp (trStar : TeamRoute P M) (lam : TeamRoute P M →₀ ℕ)
    (hfeas : IsFeasibleAMP P M lam) (hforce : 1 ≤ lam trStar) :
    let lamRes := lam - Finsupp.single trStar 1
    (∀ i : Fin P.numTasks, i ∉ trStar.route.taskSet →
      1 ≤ lamRes.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) ∧
    (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lamRes.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤
        P.cumSupply k - aggWorkforceUsage P M trStar k τ) := by
  intro lamRes
  rcases (isFeasibleAMP_def P M lam).mp hfeas with ⟨hcov, hwork⟩
  refine ⟨fun i hi ↦ ?_, fun k τ hτ ↦ ?_⟩
  · have hlin := finsupp_residual_linear lam trStar hforce
      (fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) (fun _ ↦ by simp)
      (fun _ _ _ ↦ by split_ifs <;> simp)
    have hc := hcov i; simp only [hi, ↓reduceIte, add_zero] at hlin
    dsimp only [lamRes]; omega
  · have hlin := finsupp_residual_linear lam trStar hforce
      (fun tr v ↦ aggWorkforceUsage P M tr k τ * v) (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    have hw := hwork k τ hτ; simp only [mul_one] at hlin
    dsimp only [lamRes]; omega

/-- Under exact set partitioning with `lam trStar = 1`, other active routes are task-disjoint. -/
theorem disjoint_taskSet_of_partitioning_forceRouteBranch (trStar : TeamRoute P M)
    (lam : TeamRoute P M →₀ ℕ)
    (hpart : ∀ i : Fin P.numTasks,
      (lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 1)
    (hforce : 1 ≤ lam trStar) {tr : TeamRoute P M} (hne : tr ≠ trStar) (hact : lam tr ≠ 0) :
    Disjoint tr.route.taskSet trStar.route.taskSet :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne (unique_cover_route_eq P M lam hpart hact (by omega) h1 h2)

/-- Residual DMP covering and exact-skill supply reduction when forcing `lam dtrStar = 1`. -/
theorem forceRouteBranch_residual_dmp (dtrStar : DisaggTeamRoute P M)
    (lam : DisaggTeamRoute P M →₀ ℕ) (hfeas : IsFeasibleDMP P M lam)
    (hforce : 1 ≤ lam dtrStar) :
    let lamRes := lam - Finsupp.single dtrStar 1
    (∀ i : Fin P.numTasks, i ∉ dtrStar.teamRoute.route.taskSet →
      1 ≤ lamRes.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) ∧
    (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (lamRes.sum fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v) ≤
        P.supply k - disaggWorkforceUsage P M dtrStar k τ) := by
  intro lamRes
  rcases (isFeasibleDMP_def P M lam).mp hfeas with ⟨hcov, hwork⟩
  refine ⟨fun i hi ↦ ?_, fun k τ hτ ↦ ?_⟩
  · have hlin := finsupp_residual_linear lam dtrStar hforce
      (fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) (fun _ ↦ by simp)
      (fun _ _ _ ↦ by split_ifs <;> simp)
    have hc := hcov i; simp only [hi, ↓reduceIte, add_zero] at hlin
    dsimp only [lamRes]; omega
  · have hlin := finsupp_residual_linear lam dtrStar hforce
      (fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v) (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    have hw := hwork k τ hτ; simp only [mul_one] at hlin
    dsimp only [lamRes]; omega

/-- DRMP skill-composition skip characterization: a disaggregated column `dtr` differs from a
forbidden `dtrStar` iff either its underlying `teamRoute` differs or its `skillComp` differs. -/
theorem disaggTeamRoute_ne_iff (dtr dtrStar : DisaggTeamRoute P M) :
    dtr ≠ dtrStar ↔ dtr.teamRoute ≠ dtrStar.teamRoute ∨ dtr.skillComp ≠ dtrStar.skillComp := by
  rw [ne_eq, DisaggTeamRoute.ext_iff, not_and_or]

private inductive TourNode (n : ℕ) : Type
  | origin : TourNode n
  | task (i : Fin n) : TourNode n
  | sink : TourNode n
  deriving DecidableEq

private def chainTourArcs {n : ℕ} :
    TourNode n → List (Fin n) → Bool → List (TourNode n × TourNode n)
  | _, [], false => []
  | cur, [], true => [(cur, .sink)]
  | cur, j :: rest, closed => (cur, .task j) :: chainTourArcs (.task j) rest closed

private def tourArcList {n : ℕ} (path : List (Fin n)) (closed : Bool) :
    List (TourNode n × TourNode n) :=
  match path with
  | [] => []
  | j :: rest => (.origin, .task j) :: chainTourArcs (.task j) rest closed

/-- Forbidden-tour arc-segment resource counting how many directed arcs along `(o, path..., [o'])`
match consecutive segments of the closed forbidden tour `(o, rStar.tasks..., o')`. -/
def forbiddenSegmentCount {n : ℕ} (rStar : Route n) (path : List (Fin n)) (closed : Bool) : ℕ :=
  (tourArcList path closed).countP (fun e ↦ decide (e ∈ tourArcList rStar.tasks true))

@[simp]
theorem forbiddenSegmentCount_nil {n : ℕ} (rStar : Route n) (closed : Bool) :
    forbiddenSegmentCount rStar [] closed = 0 := by rfl

private lemma chainTourArcs_length_true {n : ℕ} (cur : TourNode n) (rest : List (Fin n)) :
    (chainTourArcs cur rest true).length = rest.length + 1 := by
  induction rest generalizing cur with
  | nil => rfl
  | cons j tl ih => simp [chainTourArcs, ih]

private lemma tourArcList_length_true {n : ℕ} {path : List (Fin n)} (hne : path ≠ []) :
    (tourArcList path true).length = path.length + 1 := by
  cases path with
  | nil => exact absurd rfl hne
  | cons j rest => simp [tourArcList, chainTourArcs_length_true]

private lemma chainTourArcs_append_open {n : ℕ} (i : Fin n) (rest : List (Fin n)) (j : Fin n) :
    chainTourArcs (.task i) (rest ++ [j]) false =
      chainTourArcs (.task i) rest false ++
        [(.task ((i :: rest).getLast (by simp)), .task j)] := by
  induction rest generalizing i with
  | nil => simp [chainTourArcs]
  | cons k tl ih => simp only [List.cons_append, chainTourArcs, ih k]; rfl

/-- Additive REF step of `forbiddenSegmentCount` when extending an open path `path` (`path ≠ []`)
along task `j`. -/
theorem forbiddenSegmentCount_append_singleton_open {n : ℕ} (rStar : Route n)
    {path : List (Fin n)} (hne : path ≠ []) (j : Fin n) :
    let last := path.getLast hne
    forbiddenSegmentCount rStar (path ++ [j]) false =
      forbiddenSegmentCount rStar path false +
        if [last, j].IsInfix rStar.tasks then 1 else 0 := by
  cases path with
  | nil => exact absurd rfl hne
  | cons i rest =>
    intro last
    have hmem_arc : ∀ u v : Fin n,
        (TourNode.task u, TourNode.task v) ∈ tourArcList rStar.tasks true ↔
          [u, v].IsInfix rStar.tasks := by
      intro u v
      cases hst : rStar.tasks with
      | nil => exact absurd hst rStar.tasks_ne_nil
      | cons s₀ srest =>
        simp only [tourArcList, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or]
        clear hst
        induction srest generalizing s₀ with
        | nil =>
          simp only [chainTourArcs, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, and_false,
            false_iff]
          rintro ⟨p, s, hps⟩
          have hlen := congrArg List.length hps; simp at hlen; omega
        | cons s₁ stl ih =>
          simp only [chainTourArcs, List.mem_cons, Prod.mk.injEq, TourNode.task.injEq, ih s₁]
          refine ⟨?_, ?_⟩
          · rintro (⟨rfl, rfl⟩ | ⟨p, s, hps⟩)
            · exact ⟨[], stl, rfl⟩
            · exact ⟨s₀ :: p, s, by simp [hps]⟩
          · rintro ⟨p, s, hps⟩
            cases p with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hps
              exact Or.inl ⟨hps.1, hps.2.1⟩
            | cons hp tp =>
              simp only [List.cons_append, List.cons.injEq] at hps
              exact Or.inr ⟨tp, s, hps.2⟩
    dsimp only [last, forbiddenSegmentCount]
    have h1 : tourArcList (i :: rest ++ [j]) false =
        (.origin, .task i) :: (chainTourArcs (.task i) rest false ++
          [(.task ((i :: rest).getLast (by simp)), .task j)]) := by
      rw [List.cons_append, tourArcList, chainTourArcs_append_open]
    have h2 : tourArcList (i :: rest) false =
        (.origin, .task i) :: chainTourArcs (.task i) rest false := by
      rw [tourArcList]
    rw [h1, h2, List.countP_cons, List.countP_append, List.countP_singleton, List.countP_cons]
    have hiff := hmem_arc ((i :: rest).getLast (by simp)) j
    by_cases hin : [((i :: rest).getLast (by simp)), j].IsInfix rStar.tasks
    · have hdt : decide ((TourNode.task ((i :: rest).getLast (by simp)), TourNode.task j) ∈
          tourArcList rStar.tasks true) = true := decide_eq_true (hiff.mpr hin)
      simp only [hdt, hin, ↓reduceIte]
      omega
    · have hdf : decide ((TourNode.task ((i :: rest).getLast (by simp)), TourNode.task j) ∈
          tourArcList rStar.tasks true) = false := decide_eq_false (fun h ↦ hin (hiff.mp h))
      simp only [hdf, hin, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma chainTourArcs_fst_mem {n : ℕ} {i : Fin n} {rest : List (Fin n)}
    {x y : TourNode n} (h : (x, y) ∈ chainTourArcs (.task i) rest true) :
    ∃ k ∈ i :: rest, x = .task k := by
  induction rest generalizing i with
  | nil =>
    simp only [chainTourArcs, List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨i, List.mem_cons_self .., h.1⟩
  | cons j tl ih =>
    simp only [chainTourArcs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htl
    · exact ⟨i, List.mem_cons_self .., rfl⟩
    · obtain ⟨k, hk, rfl⟩ := ih htl
      exact ⟨k, List.mem_cons_of_mem i hk, rfl⟩

private lemma chainTourArcs_nodup_and_unique {n : ℕ} {i : Fin n} {rest : List (Fin n)}
    (hnd : (i :: rest).Nodup) :
    (chainTourArcs (.task i) rest true).Nodup ∧
      ∀ x y₁ y₂, (x, y₁) ∈ chainTourArcs (.task i) rest true →
        (x, y₂) ∈ chainTourArcs (.task i) rest true → y₁ = y₂ := by
  induction rest generalizing i with
  | nil =>
    refine ⟨by simp [chainTourArcs], fun _ _ _ h1 h2 ↦ ?_⟩
    simp only [chainTourArcs, List.mem_singleton, Prod.mk.injEq] at h1 h2
    rw [h1.2, h2.2]
  | cons j tl ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ih_nd, ih_uniq⟩ := ih hnd.2
    have hnot_head : ∀ y, (TourNode.task i, y) ∉ chainTourArcs (.task j) tl true := by
      intro y hm
      obtain ⟨k, hk, heq⟩ := chainTourArcs_fst_mem hm
      cases heq; exact hnd.1 hk
    refine ⟨List.nodup_cons.mpr ⟨hnot_head (.task j), ih_nd⟩, fun x y₁ y₂ h1 h2 ↦ ?_⟩
    simp only [chainTourArcs, List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1
    · rcases h2 with ⟨_, rfl⟩ | h2
      · rfl
      · exact absurd h2 (hnot_head y₂)
    · rcases h2 with ⟨rfl, rfl⟩ | h2
      · exact absurd h1 (hnot_head y₁)
      · exact ih_uniq x y₁ y₂ h1 h2

private lemma tourArcList_nodup_and_unique {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup) :
    (tourArcList l true).Nodup ∧
      ∀ x y₁ y₂, (x, y₁) ∈ tourArcList l true → (x, y₂) ∈ tourArcList l true → y₁ = y₂ := by
  cases l with
  | nil =>
    refine ⟨by simp [tourArcList], fun _ _ _ h1 _ ↦ ?_⟩
    simp [tourArcList] at h1
  | cons i rest =>
    obtain ⟨hc_nd, hc_uniq⟩ := chainTourArcs_nodup_and_unique hnd
    have hnot_orig : ∀ y, (TourNode.origin, y) ∉ chainTourArcs (.task i) rest true := by
      intro y hm
      obtain ⟨_, _, heq⟩ := chainTourArcs_fst_mem hm
      cases heq
    refine ⟨List.nodup_cons.mpr ⟨hnot_orig (.task i), hc_nd⟩, fun x y₁ y₂ h1 h2 ↦ ?_⟩
    simp only [tourArcList, List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1
    · rcases h2 with ⟨_, rfl⟩ | h2
      · rfl
      · exact absurd h2 (hnot_orig y₂)
    · rcases h2 with ⟨rfl, rfl⟩ | h2
      · exact absurd h1 (hnot_orig y₁)
      · exact hc_uniq x y₁ y₂ h1 h2

private lemma chainTourArcs_eq_of_subset_unique {n : ℕ} {R : List (TourNode n × TourNode n)}
    (huniq : ∀ x y₁ y₂, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂) :
    ∀ (vs us : List (Fin n)) (u₀ : Fin n),
      (∀ e ∈ chainTourArcs (.task u₀) vs true, e ∈ R) →
      (∀ e ∈ chainTourArcs (.task u₀) us true, e ∈ R) →
      vs = us := by
  intro vs
  induction vs with
  | nil =>
    intro us u₀ hvs hus
    have hsink : (TourNode.task u₀, TourNode.sink) ∈ R := hvs _ (by simp [chainTourArcs])
    cases us with
    | nil => rfl
    | cons u₁ utl =>
      have hu₁ : (TourNode.task u₀, TourNode.task u₁) ∈ R := hus _ (by simp [chainTourArcs])
      cases huniq _ _ _ hsink hu₁
  | cons v₁ vtl ih =>
    intro us u₀ hvs hus
    have hv₁ : (TourNode.task u₀, TourNode.task v₁) ∈ R := hvs _ (by simp [chainTourArcs])
    cases us with
    | nil =>
      have hsink : (TourNode.task u₀, TourNode.sink) ∈ R := hus _ (by simp [chainTourArcs])
      cases huniq _ _ _ hv₁ hsink
    | cons u₁ utl =>
      have hu₁ : (TourNode.task u₀, TourNode.task u₁) ∈ R := hus _ (by simp [chainTourArcs])
      have heq : v₁ = u₁ := by injection huniq _ _ _ hv₁ hu₁
      subst heq
      exact congrArg (v₁ :: ·)
        (ih utl v₁ (fun e he ↦ hvs e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hus e (List.mem_cons_of_mem _ he)))

/-- Exact characterization of the Rule 3 forbidden-tour segment resource: for any elementary route
`r`, the closed tour `(o, r.tasks..., o')` consumes all `rStar.tasks.length + 1` forbidden
segments if and only if `r = rStar`. -/
theorem forbiddenSegmentCount_eq_length_add_one_iff {n : ℕ} (rStar : Route n) {r : Route n}
    (helem : r.IsElementary) :
    forbiddenSegmentCount rStar r.tasks true = rStar.tasks.length + 1 ↔ r = rStar := by
  constructor
  · intro hcnt
    rw [forbiddenSegmentCount, List.countP_eq_length_filter] at hcnt
    let R := tourArcList r.tasks true
    let S := tourArcList rStar.tasks true
    obtain ⟨hR_nd, hR_uniq⟩ := tourArcList_nodup_and_unique ((r.isElementary_def).mp helem)
    let F := R.filter (fun e ↦ decide (e ∈ S))
    have hF_nd : F.Nodup := hR_nd.filter _
    have hF_len : F.length = S.length := by
      dsimp only [F, S]; rw [hcnt, tourArcList_length_true rStar.tasks_ne_nil]
    have hF_sub : F.toFinset ⊆ S.toFinset := fun e he ↦ by
      rw [List.mem_toFinset] at he ⊢; exact of_decide_eq_true (List.mem_filter.mp he).2
    have hcard_le : S.toFinset.card ≤ S.length := List.toFinset_card_le S
    have hF_card : F.toFinset.card = S.length := by
      rw [List.toFinset_card_of_nodup hF_nd, hF_len]
    have hfin_eq : F.toFinset = S.toFinset := Finset.eq_of_subset_of_card_le hF_sub (by omega)
    have hS_sub_R : ∀ e ∈ S, e ∈ R := fun e he ↦ by
      have hm : e ∈ F.toFinset := by rw [hfin_eq, List.mem_toFinset]; exact he
      exact (List.mem_filter.mp (List.mem_toFinset.mp hm)).1
    cases hr : r.tasks with
    | nil => exact absurd hr r.tasks_ne_nil
    | cons u₀ us =>
      cases hs : rStar.tasks with
      | nil => exact absurd hs rStar.tasks_ne_nil
      | cons v₀ vs =>
        have hv₀ : (TourNode.origin, TourNode.task v₀) ∈ R :=
          hS_sub_R _ (by simp [S, hs, tourArcList])
        have hu₀ : (TourNode.origin, TourNode.task u₀) ∈ R := by simp [R, hr, tourArcList]
        have hvu : v₀ = u₀ := by injection hR_uniq _ _ _ hv₀ hu₀
        subst hvu
        have hvs_eq := chainTourArcs_eq_of_subset_unique hR_uniq vs us v₀
          (fun e he ↦ hS_sub_R e (by simp [S, hs, tourArcList, he]))
          (fun e he ↦ by simp [hr, tourArcList, he])
        exact Route.ext (by rw [hr, hs, hvs_eq])
  · rintro rfl
    rw [forbiddenSegmentCount]
    have hall : (tourArcList r.tasks true).countP
        (fun e ↦ decide (e ∈ tourArcList r.tasks true)) =
        (tourArcList r.tasks true).length :=
      List.countP_eq_length.mpr fun e he ↦ decide_eq_true he
    rw [hall, tourArcList_length_true r.tasks_ne_nil]

/-- Soundness of the Rule 3 prefix-dominance guard: if an open label's task sequence `path` is not
a prefix of `rStar.tasks`, then no completion `path ++ sfx` can ever produce the forbidden route
`rStar`. -/
theorem prefix_guard_preserves_nonforbidden {n : ℕ} (rStar : Route n) {path : List (Fin n)}
    (hguard : ¬ path.IsPrefix rStar.tasks) (sfx : List (Fin n)) (hne : path ++ sfx ≠ []) :
    (⟨path ++ sfx, hne⟩ : Route n) ≠ rStar :=
  fun heq ↦ hguard ⟨sfx, congrArg Route.tasks heq⟩

section PrefixGuardCounterexample

private def pgProblem : TaskRoutingProblem where
  numTasks := 3; numSkills := 1; numProfiles := 1; numBins := 1
  supply := fun _ ↦ 1; supply_pos := fun _ ↦ Nat.zero_lt_one
  req := fun _ _ ↦ 1; req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ {0}; compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 1; procTime_pos := fun _ _ ↦ Nat.zero_lt_one
  earliestStart := fun i ↦ if i.1 = 0 then 4 else if i.1 = 1 then 6 else 0
  latestFinish := fun i ↦ if i.1 = 0 then 5 else if i.1 = 1 then 7 else 2
  extLatestFinish := fun i ↦ if i.1 = 0 then 5 else if i.1 = 1 then 7 else 2
  es_le_lf := fun i ↦ by fin_cases i <;> simp
  lf_le_ext := fun _ ↦ le_rfl
  weight := fun _ ↦ 0; weight_nonneg := fun _ ↦ le_rfl
  horizon := Finset.range 10; binSet := fun _ ↦ Finset.range 10
  binOf := fun _ ↦ 0; binSet_subset := fun _ ↦ Finset.Subset.refl _
  mem_binSet_iff := fun _ hτ b ↦ ⟨fun _ ↦ Subsingleton.elim 0 b, fun _ ↦ hτ⟩
  minServiceLevel := 1; alpha_nonneg := zero_le_one; alpha_le_one := le_rfl
  workforceQuantile := 1; gamma_nonneg := zero_le_one; gamma_le_one := le_rfl

private noncomputable def pgTravel : StochasticTravelModel pgProblem where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ _ _ ↦ FinDist.dirac 0

private lemma pgTravel_distinct (b : Fin pgProblem.numBins) {u v : pgProblem.Location}
    (huv : u ≠ v) : pgTravel.travelTimeDist b u v = FinDist.dirac 1 := by
  apply FinDist.ext_prob; intro n
  rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]; simp [pgTravel, huv]

private lemma pgStep_eq (loc : pgProblem.Location) (t : ℕ) (i : Fin pgProblem.numTasks)
    (hloc : loc ≠ some i) :
    let f := max (t + 1) (pgProblem.earliestStart i) + 1
    pgTravel.stepTimingState ⟨0, Nat.zero_lt_one⟩ ⟨loc, FinDist.dirac t, t⟩ i =
      ⟨some i, FinDist.dirac f, f⟩ := by
  intro f
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.quantileTravelTime_def]
  dsimp only
  rw [pgTravel_distinct _ hloc,
    (by simp [pgProblem] : pgProblem.workforceQuantile = 1),
    FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac,
    (by simp [pgProblem] : pgProblem.procTime i ⟨0, Nat.zero_lt_one⟩ = 1)]
  congr 1
  refine FinDist.ext_prob fun n ↦ ?_
  rw [FinDist.stepDist_eq_map_add, FinDist.prob_map, FinDist.support_add,
    FinDist.support_dirac, FinDist.support_dirac,
    (by ext x; simp : Finset.image₂ (· + ·) ({t} : Finset ℕ) ({1} : Finset ℕ) = {t + 1}),
    Finset.sum_singleton, FinDist.prob_add]
  simp [FinDist.prob_dirac, f]

private lemma pgRec_qTime_bounds (q : Fin pgProblem.numProfiles)
    (st : StochasticTravelModel.PathTimingState pgProblem) (tasks : List (Fin pgProblem.numTasks)) :
    ∀ rec ∈ (pgTravel.evalTaskSteps q st tasks).1,
      pgProblem.earliestStart rec.task + 1 ≤ rec.dist.minSupport := by
  induction tasks generalizing st with
  | nil => intro _ h; simp at h
  | cons i rest ih =>
    intro rec hrec
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.mem_cons] at hrec
    rcases hrec with rfl | hrest
    · have hms := pgTravel.stepTimingState_minSupport_ge q st i
      have hp : pgProblem.procTime i q = 1 := rfl
      dsimp only
      omega
    · exact ih (pgTravel.stepTimingState q st i) rec hrest

private lemma pgEval_minSupport_chain (q : Fin pgProblem.numProfiles)
    (st : StochasticTravelModel.PathTimingState pgProblem) (tasks : List (Fin pgProblem.numTasks)) :
    (∀ rec ∈ (pgTravel.evalTaskSteps q st tasks).1, st.dist.minSupport < rec.dist.minSupport) ∧
      ((pgTravel.evalTaskSteps q st tasks).1.map (fun r ↦ r.dist.minSupport)).IsChain (· < ·) := by
  induction tasks generalizing st with
  | nil => simp
  | cons i rest ih =>
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.map_cons]
    let st' := pgTravel.stepTimingState q st i
    have hstep : st.dist.minSupport < st'.dist.minSupport := by
      have hmem := st'.dist.minSupport_mem_support
      dsimp only [st'] at hmem ⊢
      rw [StochasticTravelModel.stepTimingState_def] at hmem
      dsimp only at hmem
      rw [FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add,
        Finset.mem_image] at hmem
      obtain ⟨arr, harr, heq⟩ := hmem
      rw [Finset.mem_image₂] at harr
      obtain ⟨a, ha, t, _, rfl⟩ := harr
      have ha_le := st.dist.minSupport_le ha
      rw [StochasticTravelModel.stepTimingState_def]; dsimp only
      rw [FinDist.stepDist_eq_map_add, ← heq]
      have hp : pgProblem.procTime i q = 1 := rfl
      omega
    obtain ⟨hm, hc⟩ := ih st'
    refine ⟨fun rec hr ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hr with rfl | htl
      · exact hstep
      · exact hstep.trans (hm rec htl)
    · cases hrecs : (pgTravel.evalTaskSteps q st' rest).1 with
      | nil => simp
      | cons hd tl =>
        rw [hrecs, List.map_cons] at hc
        exact List.isChain_cons_cons.mpr ⟨hm hd (by simp [hrecs]), hc⟩

/-- Necessity of the Rule 3 prefix-dominance guard: on a genuine 3-task `TaskRoutingProblem` with
strictly positive distinct-location travel times, a partial path `p₁ = [i₀]` that is a prefix of a
forbidden route `rStar = [i₀, i₁]` reaches `i₀` with the exact same `PathTimingState` and strictly
larger available task set than `p₂ = [i₂, i₀]` at equal accumulated dual reward, yet extending
`p₁` by `[i₁]` produces the forbidden route `rStar` while extending `p₂` by `[i₁]` yields the
strictly unique optimal non-forbidden route `trOpt.route`. -/
theorem unguarded_prefix_dominance_cuts_optimal :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
      (trStar trOpt : TeamRoute P M) (p₁ p₂ sfx : List (Fin P.numTasks)),
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      p₁.IsPrefix trStar.route.tasks ∧
      ¬ p₂.IsPrefix trStar.route.tasks ∧
      (∀ i : Fin P.numTasks, i ∉ p₂ → i ∉ p₁) ∧
      (M.evalTaskSteps trOpt.profile (StochasticTravelModel.initTimingState P 0) p₁).2 =
        (M.evalTaskSteps trOpt.profile (StochasticTravelModel.initTimingState P 0) p₂).2 ∧
      (p₁.map dual.mu).sum = (p₂.map dual.mu).sum ∧
      p₁ ++ sfx = trStar.route.tasks ∧
      p₂ ++ sfx = trOpt.route.tasks ∧
      trOpt.route ≠ trStar.route ∧
      ampReducedCost P M dual trOpt < 0 ∧
      (∀ tr : TeamRoute P M, tr.route ≠ trStar.route → tr.route ≠ trOpt.route →
        ampReducedCost P M dual trOpt < ampReducedCost P M dual tr) := by
  let i₀ : Fin pgProblem.numTasks := ⟨0, by decide⟩
  let i₁ : Fin pgProblem.numTasks := ⟨1, by decide⟩
  let i₂ : Fin pgProblem.numTasks := ⟨2, by decide⟩
  let q₀ : Fin pgProblem.numProfiles := ⟨0, Nat.zero_lt_one⟩
  let dual : DualSolution pgProblem :=
    { mu := fun i ↦ if i.1 = 0 ∨ i.1 = 1 then 5 else 0
      delta := fun _ _ ↦ 0
      mu_nonneg := fun i ↦ by split_ifs <;> norm_num
      delta_nonpos := fun _ _ ↦ le_rfl }
  let stInit := StochasticTravelModel.initTimingState pgProblem 0
  have hst_p1 : pgTravel.stepTimingState q₀ stInit i₀ = ⟨some i₀, FinDist.dirac 5, 5⟩ := by
    dsimp only [q₀, stInit]
    rw [StochasticTravelModel.initTimingState_def]
    exact pgStep_eq none 0 i₀ (by simp)
  have hst_rStar : pgTravel.stepTimingState q₀ ⟨some i₀, FinDist.dirac 5, 5⟩ i₁ =
      ⟨some i₁, FinDist.dirac 7, 7⟩ := by
    exact pgStep_eq (some i₀) 5 i₁ (by simp [i₀, i₁])
  have hst_p2_0 : pgTravel.stepTimingState q₀ stInit i₂ = ⟨some i₂, FinDist.dirac 2, 2⟩ := by
    dsimp only [q₀, stInit]
    rw [StochasticTravelModel.initTimingState_def]
    exact pgStep_eq none 0 i₂ (by simp)
  have hst_p2 : pgTravel.stepTimingState q₀ ⟨some i₂, FinDist.dirac 2, 2⟩ i₀ =
      ⟨some i₀, FinDist.dirac 5, 5⟩ := by
    exact pgStep_eq (some i₂) 2 i₀ (by simp [i₂, i₀])
  have hwin : ∀ (idx : Fin pgProblem.numTasks) (t : ℕ),
      (idx = i₀ ∧ t = 5) ∨ (idx = i₁ ∧ t = 7) ∨ (idx = i₂ ∧ t = 2) →
      SatisfiesChanceConstraint pgProblem idx (FinDist.dirac t) ∧
        SatisfiesExtTimeWindow pgProblem idx (FinDist.dirac t) := by
    intro idx t hcases
    rw [satisfiesChanceConstraint_def, satisfiesExtTimeWindow_iff_forall_support]
    have hle : t ≤ pgProblem.latestFinish idx ∧ t ≤ pgProblem.extLatestFinish idx := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pgProblem, i₀, i₁, i₂]
    rw [FinDist.cdf_eq_one_of_maxSupport_le _ (by rw [FinDist.maxSupport_dirac]; exact hle.1)]
    refine ⟨by simp [pgProblem], fun x hx ↦ ?_⟩
    rw [FinDist.support_dirac, Finset.mem_singleton] at hx; subst hx; exact hle.2
  let trStar : TeamRoute pgProblem pgTravel :=
    { route := ⟨[i₀, i₁], by simp⟩, profile := q₀, leaveTime := 0
      feasible := by
        rw [isFeasibleTeamRoute_def]
        refine ⟨by rw [Route.isElementary_def]; decide,
          (TaskRoutingProblem.mem_routeProfiles_iff _ _ _).mpr
            fun _ _ ↦ Finset.mem_singleton.mpr (Fin.ext rfl), ?_, ?_⟩
        · rw [StochasticTravelModel.routeReturnTime_def,
            StochasticTravelModel.routeFinalTaskState_def]
          simp only [StochasticTravelModel.evalTaskSteps_cons,
            StochasticTravelModel.evalTaskSteps_nil]
          change Finset.Icc 0
            ((pgTravel.stepTimingState q₀ (pgTravel.stepTimingState q₀ stInit i₀) i₁).qTime +
              pgTravel.quantileTravelTime _ _ none) ⊆ pgProblem.horizon
          rw [hst_p1, hst_rStar, StochasticTravelModel.quantileTravelTime_def,
            pgTravel_distinct _ (by simp),
            (by simp [pgProblem] : pgProblem.workforceQuantile = 1),
            FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
          intro τ hτ; rw [Finset.mem_Icc] at hτ; dsimp only at hτ
          change τ ∈ Finset.range 10; rw [Finset.mem_range]; omega
        · intro rec hrec
          simp only [StochasticTravelModel.routeStepRecords_def,
            StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
            at hrec
          change rec ∈ [⟨i₀, (pgTravel.stepTimingState q₀ stInit i₀).dist, _⟩,
            ⟨i₁, (pgTravel.stepTimingState q₀ (pgTravel.stepTimingState q₀ stInit i₀) i₁).dist,
              _⟩] at hrec
          rw [hst_p1, hst_rStar] at hrec
          rcases List.mem_cons.mp hrec with rfl | hrec
          · exact hwin i₀ 5 (Or.inl ⟨rfl, rfl⟩)
          · simp only [List.mem_singleton] at hrec; subst hrec
            exact hwin i₁ 7 (Or.inr (Or.inl ⟨rfl, rfl⟩)) }
  let trOpt : TeamRoute pgProblem pgTravel :=
    { route := ⟨[i₂, i₀, i₁], by simp⟩, profile := q₀, leaveTime := 0
      feasible := by
        rw [isFeasibleTeamRoute_def]
        refine ⟨by rw [Route.isElementary_def]; decide,
          (TaskRoutingProblem.mem_routeProfiles_iff _ _ _).mpr
            fun _ _ ↦ Finset.mem_singleton.mpr (Fin.ext rfl), ?_, ?_⟩
        · rw [StochasticTravelModel.routeReturnTime_def,
            StochasticTravelModel.routeFinalTaskState_def]
          simp only [StochasticTravelModel.evalTaskSteps_cons,
            StochasticTravelModel.evalTaskSteps_nil]
          change Finset.Icc 0 ((pgTravel.stepTimingState q₀ (pgTravel.stepTimingState q₀
            (pgTravel.stepTimingState q₀ stInit i₂) i₀) i₁).qTime +
              pgTravel.quantileTravelTime _ _ none) ⊆ pgProblem.horizon
          rw [hst_p2_0, hst_p2, hst_rStar, StochasticTravelModel.quantileTravelTime_def,
            pgTravel_distinct _ (by simp),
            (by simp [pgProblem] : pgProblem.workforceQuantile = 1),
            FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
          intro τ hτ; rw [Finset.mem_Icc] at hτ; dsimp only at hτ
          change τ ∈ Finset.range 10; rw [Finset.mem_range]; omega
        · intro rec hrec
          simp only [StochasticTravelModel.routeStepRecords_def,
            StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
            at hrec
          change rec ∈ [⟨i₂, (pgTravel.stepTimingState q₀ stInit i₂).dist, _⟩,
            ⟨i₀, (pgTravel.stepTimingState q₀ (pgTravel.stepTimingState q₀ stInit i₂) i₀).dist, _⟩,
            ⟨i₁, (pgTravel.stepTimingState q₀ (pgTravel.stepTimingState q₀
              (pgTravel.stepTimingState q₀ stInit i₂) i₀) i₁).dist, _⟩] at hrec
          rw [hst_p2_0, hst_p2, hst_rStar] at hrec
          rcases List.mem_cons.mp hrec with rfl | hrec
          · exact hwin i₂ 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · rcases List.mem_cons.mp hrec with rfl | hrec
            · exact hwin i₀ 5 (Or.inl ⟨rfl, rfl⟩)
            · simp only [List.mem_singleton] at hrec; subst hrec
              exact hwin i₁ 7 (Or.inr (Or.inl ⟨rfl, rfl⟩)) }
  have hrc_eq : ∀ tr : TeamRoute pgProblem pgTravel,
      ampReducedCost pgProblem pgTravel dual tr = -(∑ i ∈ tr.route.taskSet, dual.mu i) := by
    intro tr
    rw [ampReducedCost_def]
    have hexp : expectedRouteCost pgProblem pgTravel tr.route tr.profile tr.leaveTime = 0 := by
      rw [expectedRouteCost_def]
      have h0 : ∀ rec ∈ pgTravel.routeStepRecords tr.route tr.profile tr.leaveTime,
          taskExpectedCost pgProblem rec.task rec.dist = 0 := fun rec _ ↦ by
        rw [taskExpectedCost_def]; simp [pgProblem]
      rw [List.sum_eq_zero (fun x hx ↦ by
        obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hx; exact h0 rec hrec)]
    rw [hexp]; simp [dual]
  have hrc_opt : ampReducedCost pgProblem pgTravel dual trOpt = -10 := by
    rw [hrc_eq trOpt, sum_mu_taskSet_eq_list_of_teamRoute pgProblem pgTravel dual trOpt]
    simp [trOpt, dual, i₀, i₁, i₂]; norm_num
  refine ⟨pgProblem, pgTravel, dual, trStar, trOpt, [i₀], [i₂, i₀], [i₁],
    fun u v huv ↦ by simp [pgTravel, huv],
    ⟨[i₁], rfl⟩,
    fun ⟨s, hs⟩ ↦ by simp [trStar, i₀, i₂] at hs,
    fun i hi hp1 ↦ hi (List.mem_cons_of_mem i₂ hp1),
    ?_, ?_, rfl, rfl,
    fun h ↦ by have ht := congrArg Route.tasks h; simp [trOpt, trStar, i₀, i₂] at ht,
    by rw [hrc_opt]; norm_num,
    fun tr hnotStar hnotOpt ↦ ?_⟩
  · dsimp only [trOpt]
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
    change pgTravel.stepTimingState q₀ stInit i₀ =
      pgTravel.stepTimingState q₀ (pgTravel.stepTimingState q₀ stInit i₂) i₀
    rw [hst_p1, hst_p2_0, hst_p2]
  · simp [dual, i₀, i₂]
  · rw [hrc_opt, hrc_eq tr]
    have hnot_both : ¬ (i₀ ∈ tr.route.taskSet ∧ i₁ ∈ tr.route.taskSet) := by
      rintro ⟨hm0, hm1⟩
      rw [Route.mem_taskSet_iff] at hm0 hm1
      have hnd := (tr.route.isElementary_def).mp tr.isElementary
      let recs := pgTravel.routeStepRecords tr.route tr.profile tr.leaveTime
      have hmap_tasks : recs.map StochasticTravelModel.TaskStepRecord.task = tr.route.tasks := by
        dsimp only [recs]; rw [StochasticTravelModel.routeStepRecords_def]
        exact pgTravel.evalTaskSteps_tasks_map tr.profile
          (StochasticTravelModel.initTimingState pgProblem tr.leaveTime) tr.route.tasks
      have hlen_eq : recs.length = tr.route.tasks.length := by
        simpa using congrArg List.length hmap_tasks
      have hch := (pgEval_minSupport_chain tr.profile
        (StochasticTravelModel.initTimingState pgProblem tr.leaveTime) tr.route.tasks).2
      have hlo := pgRec_qTime_bounds tr.profile
        (StochasticTravelModel.initTimingState pgProblem tr.leaveTime) tr.route.tasks
      have hbounds_rec : ∀ (k : ℕ) (hk : k < tr.route.tasks.length),
          let idx := tr.route.tasks[k]'hk
          let ms := (recs[k]'(hlen_eq ▸ hk)).dist.minSupport
          pgProblem.earliestStart idx + 1 ≤ ms ∧ ms ≤ pgProblem.extLatestFinish idx := by
        intro k hk
        have hkr : k < recs.length := hlen_eq ▸ hk
        have hmem := List.getElem_mem hkr
        have htask : (recs[k]'hkr).task = tr.route.tasks[k]'hk := by
          have hg := congrArg (fun l ↦ l[k]?) hmap_tasks
          simpa [List.getElem?_eq_getElem hkr, List.getElem?_eq_getElem hk] using hg
        have hext := (satisfiesExtTimeWindow_iff_forall_support pgProblem _ _).mp
          (tr.stepRecords_feasible _ hmem).2 _ (recs[k]'hkr).dist.minSupport_mem_support
        have hmem' : recs[k]'hkr ∈ (pgTravel.evalTaskSteps tr.profile
            (StochasticTravelModel.initTimingState pgProblem tr.leaveTime) tr.route.tasks).1 := by
          rw [← StochasticTravelModel.routeStepRecords_def]; exact hmem
        have hlo_k := hlo _ hmem'
        rw [htask] at hlo_k hext
        exact ⟨hlo_k, hext⟩
      have hord : ∀ (a b : ℕ) (ha : a < tr.route.tasks.length) (hb : b < tr.route.tasks.length),
          a < b → (recs[a]'(hlen_eq ▸ ha)).dist.minSupport <
            (recs[b]'(hlen_eq ▸ hb)).dist.minSupport := by
        intro a b ha hb hab
        have hpw := List.isChain_iff_pairwise.mp hch
        rw [← StochasticTravelModel.routeStepRecords_def] at hpw
        have hget := (List.pairwise_iff_getElem.mp hpw) a b
          (by rw [List.length_map, hlen_eq]; exact ha)
          (by rw [List.length_map, hlen_eq]; exact hb) hab
        simp only [List.getElem_map] at hget
        exact hget
      have hlt_task : ∀ (a b : ℕ) (ha : a < tr.route.tasks.length)
          (hb : b < tr.route.tasks.length), a < b →
          pgProblem.earliestStart (tr.route.tasks[a]'ha) + 1 <
            pgProblem.extLatestFinish (tr.route.tasks[b]'hb) := fun a b ha hb hab ↦
        (hbounds_rec a ha).1.trans_lt ((hord a b ha hb hab).trans_le (hbounds_rec b hb).2)
      have hlen_le : tr.route.tasks.length ≤ 3 := by
        have hcard := List.toFinset_card_of_nodup hnd
        have hub : tr.route.tasks.toFinset.card ≤ Fintype.card (Fin pgProblem.numTasks) :=
          Finset.card_le_univ _
        rw [hcard, Fintype.card_fin] at hub
        have hnum : pgProblem.numTasks = 3 := rfl
        omega
      rcases htasks : tr.route.tasks with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩
      · exact tr.route.tasks_ne_nil htasks
      · rw [htasks, List.mem_singleton] at hm0 hm1
        exact absurd (hm0.trans hm1.symm) (by decide)
      · rw [htasks] at hm0 hm1 hnd hlt_task
        have h01 := hlt_task 0 1 (by simp) (by simp) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
        fin_cases x <;> fin_cases y
        all_goals dsimp only at hm0 hm1 hnd h01
        all_goals simp only [i₀, i₁, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_cons, Fin.ext_iff] at hm0 hm1 hnd
        all_goals simp [pgProblem] at h01
        all_goals try omega
        exact hnotStar (Route.ext (by rw [htasks]))
      · rw [htasks] at hm0 hm1 hnd hlt_task
        have h01 := hlt_task 0 1 (by simp) (by simp) (by omega)
        have h12 := hlt_task 1 2 (by simp) (by simp) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01 h12
        fin_cases x <;> fin_cases y <;> fin_cases z
        all_goals dsimp only at hm0 hm1 hnd h01 h12
        all_goals simp only [i₀, i₁, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_cons, Fin.ext_iff] at hm0 hm1 hnd
        all_goals simp [pgProblem] at h01 h12
        all_goals try omega
        exact hnotOpt (Route.ext (by rw [htasks]))
      · rw [htasks] at hlen_le; simp at hlen_le; omega
    have hsum_le : ∑ i ∈ tr.route.taskSet, dual.mu i ≤ 5 := by
      rw [not_and_or] at hnot_both
      rcases hnot_both with hn0 | hn1
      · have hsub : tr.route.taskSet ⊆ ({i₁, i₂} : Finset (Fin pgProblem.numTasks)) := by
          intro x hx; fin_cases x
          · exact absurd hx hn0
          · simp [i₁, i₂]
          · simp [i₁, i₂]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ dual.mu_nonneg x).trans ?_
        rw [Finset.sum_pair (by decide)]; simp [dual, i₁, i₂]
      · have hsub : tr.route.taskSet ⊆ ({i₀, i₂} : Finset (Fin pgProblem.numTasks)) := by
          intro x hx; fin_cases x
          · simp [i₀, i₂]
          · exact absurd hx hn1
          · simp [i₀, i₂]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ dual.mu_nonneg x).trans ?_
        rw [Finset.sum_pair (by decide)]; simp [dual, i₀, i₂]
    linarith

end PrefixGuardCounterexample

end VariableBranching

end Papers.arxiv_2405_20912
