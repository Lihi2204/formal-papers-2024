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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Positivity

/-!
# Problem Formulation, Profiles, Skill Compositions, and Routes

Formalization of the foundational combinatorial structures and deterministic parameters from
Section 2 of Hagn, Kolisch, Dall'Olio, and Weltge
(`arXiv:2405.20912v1`).

## Main declarations

- `Papers.arxiv_2405_20912.TaskRoutingProblem`: problem instance bundling tasks, hierarchical
  skill levels, worker supplies, working profiles, task compatibility, processing times, time
  windows, task weights, time-bin partition of the planning horizon, and service-level / workforce
  quantile parameters.
- `Papers.arxiv_2405_20912.TaskRoutingProblem.cumSupply`: cumulative worker supply
  $N_k = \sum_{l \ge k} N_l^{\mathrm{D}}$.
- `Papers.arxiv_2405_20912.TaskRoutingProblem.earliestPossibleFinish`: earliest possible finish
  time $\mathrm{EF}_i = \mathrm{ES}_i + \min_{q \in \mathcal{Q}_i} p_{i,q}$.
- `Papers.arxiv_2405_20912.IsAssignableSkillComp`,
  `Papers.arxiv_2405_20912.skillCompsOfReq`: assignability of a skill composition vector
  $s \in \mathbb{N}^{|\mathcal{K}|}$ to a working profile $q$ and the finite set $\mathcal{S}_q$.
- `Papers.arxiv_2405_20912.TaskRoutingProblem.DisaggProfile`: disaggregated profiles
  $\mathcal{Q}^{\mathrm{D}}$.
- `Papers.arxiv_2405_20912.Route`, `Papers.arxiv_2405_20912.TaskRoutingProblem.routeProfiles`:
  depot-to-depot task sequences $r = (d, v_1, \dots, v_l, d)$ ($l \ge 1$) and compatible route
  profile intersection $\mathcal{Q}^r$.
- `Papers.arxiv_2405_20912.TaskRoutingProblem.delayPenalty`: quadratic delay penalty function
  $P_i(\cdot)$.

## Source correspondence

- `main.tex` (`\label{section:problem_description}`,
  `\eqref{definition_skill_comp_sum}`, `\eqref{definition_skill_comp_leq}`, `arXiv:2405.20912v1`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Skill Compositions and Working Profiles -/

section SkillCompositions

/-- A skill composition vector `s : Fin K → ℕ` can be assigned to a working profile with cumulative
skill requirements `req : Fin K → ℕ` if the total workers equal `req 0` and for every skill level
`k'`, at least `req k'` workers have skill level `≥ k'`. -/
def IsAssignableSkillComp {K : ℕ} [NeZero K] (req : Fin K → ℕ) (s : Fin K → ℕ) : Prop :=
  (∑ k : Fin K, s k) = req 0 ∧
    ∀ k' : Fin K, req k' ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ k' ≤ k), s k

/-- Definitional unfolding for `IsAssignableSkillComp`. -/
theorem isAssignableSkillComp_def {K : ℕ} [NeZero K] (req s : Fin K → ℕ) :
    IsAssignableSkillComp req s =
      ((∑ k : Fin K, s k) = req 0 ∧
        ∀ k' : Fin K, req k' ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ k' ≤ k), s k) :=
  rfl

instance {K : ℕ} [NeZero K] (req s : Fin K → ℕ) :
    Decidable (IsAssignableSkillComp req s) := by
  unfold IsAssignableSkillComp
  infer_instance

/-- Every coordinate of an assignable skill composition is bounded by `req 0`. -/
theorem IsAssignableSkillComp.le_req_zero {K : ℕ} [NeZero K] {req s : Fin K → ℕ}
    (hs : IsAssignableSkillComp req s) (k : Fin K) :
    s k ≤ req 0 := by
  have hle : s k ≤ ∑ j : Fin K, s j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  exact hle.trans_eq hs.1

/-- The finite set $\mathcal{S}_q$ of all skill compositions assignable to cumulative requirements
`req : Fin K → ℕ`. -/
def skillCompsOfReq {K : ℕ} [NeZero K] (req : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin K ↦ Finset.range (req 0 + 1)).filter
    (fun s ↦ IsAssignableSkillComp req s)

/-- Membership in `skillCompsOfReq` is equivalent to `IsAssignableSkillComp`. -/
@[simp, grind =]
theorem mem_skillCompsOfReq_iff {K : ℕ} [NeZero K] (req s : Fin K → ℕ) :
    s ∈ skillCompsOfReq req ↔ IsAssignableSkillComp req s := by
  simp only [skillCompsOfReq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hs k
  exact Nat.lt_succ_of_le (hs.le_req_zero k)

/-- If `req` is antitone (`req k₁ ≥ req k₂` for `k₁ ≤ k₂`), then the canonical skill composition
concentrating all `req 0` workers at the highest skill level `⟨K - 1, _⟩` is assignable. -/
theorem exists_isAssignableSkillComp_of_antitone {K : ℕ} [NeZero K] {req : Fin K → ℕ}
    (hant : Antitone req) :
    ∃ s : Fin K → ℕ, IsAssignableSkillComp req s := by
  have hK : 0 < K := NeZero.pos K
  let top : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  refine ⟨fun k ↦ if k = top then req 0 else 0, ?_, ?_⟩
  · rw [Finset.sum_eq_single top]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact absurd (Finset.mem_univ top) hnot
  · intro k'
    have htop_mem : top ∈ Finset.univ.filter (fun k : Fin K ↦ k' ≤ k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, top, Fin.le_iff_val_le_val]
      omega
    have hsum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k' ≤ k),
          if k = top then req 0 else 0) = req 0 := by
      rw [Finset.sum_eq_single top]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hnot
        exact absurd htop_mem hnot
    rw [hsum]
    exact hant (Fin.zero_le k')

/-- Under `Antitone req`, `skillCompsOfReq req` is nonempty. -/
theorem skillCompsOfReq_nonempty {K : ℕ} [NeZero K] {req : Fin K → ℕ} (hant : Antitone req) :
    (skillCompsOfReq req).Nonempty := by
  obtain ⟨s, hs⟩ := exists_isAssignableSkillComp_of_antitone hant
  exact ⟨s, (mem_skillCompsOfReq_iff req s).mpr hs⟩

end SkillCompositions

/-! ### Routes -/

section Routes

/-- A depot-to-depot task sequence $r = (d, v_1, \dots, v_l, d)$ with $l \ge 1$ tasks. -/
@[ext]
structure Route (n : ℕ) where
  /-- Ordered list of visited tasks $(v_1, \dots, v_l)$. -/
  tasks : List (Fin n)
  /-- Every route visits at least one task ($l \ge 1$). -/
  tasks_ne_nil : tasks ≠ []

/-- The finite set $\mathcal{I}^r$ of tasks visited by route `r`. -/
def Route.taskSet {n : ℕ} (r : Route n) : Finset (Fin n) :=
  r.tasks.toFinset

/-- Membership in `r.taskSet` is membership in `r.tasks`. -/
@[simp, grind =]
theorem Route.mem_taskSet_iff {n : ℕ} (r : Route n) (i : Fin n) :
    i ∈ r.taskSet ↔ i ∈ r.tasks :=
  List.mem_toFinset

/-- Every route has a nonempty task set $\mathcal{I}^r$. -/
theorem Route.taskSet_nonempty {n : ℕ} (r : Route n) : r.taskSet.Nonempty := by
  cases h : r.tasks with
  | nil => exact absurd h r.tasks_ne_nil
  | cons hd tl =>
    refine ⟨hd, ?_⟩
    simp [Route.taskSet, h]

/-- A route is elementary if it visits each task at most once (`r.tasks.Nodup`). -/
def Route.IsElementary {n : ℕ} (r : Route n) : Prop :=
  r.tasks.Nodup

/-- Definitional unfolding for `Route.IsElementary`. -/
theorem Route.isElementary_def {n : ℕ} (r : Route n) :
    r.IsElementary = r.tasks.Nodup :=
  rfl

instance {n : ℕ} (r : Route n) : Decidable r.IsElementary := by
  unfold Route.IsElementary
  infer_instance

end Routes

/-! ### Problem Specification -/

/-- Complete deterministic specification of a team formation and routing instance with
hierarchical skill levels and discrete time bins. -/
structure TaskRoutingProblem where
  /-- Number of tasks $|\mathcal{I}|$. -/
  numTasks : ℕ
  /-- Number of hierarchical skill levels $K$. -/
  numSkills : ℕ
  /-- At least one skill level exists ($K \ge 1$). -/
  [numSkills_neZero : NeZero numSkills]
  /-- Number of working profiles $|\mathcal{Q}|$. -/
  numProfiles : ℕ
  /-- Number of time bins $m = |\mathcal{B}|$. -/
  numBins : ℕ
  /-- At least one time bin exists ($m \ge 1$). -/
  [numBins_neZero : NeZero numBins]
  /-- Available workers $N_k^{\mathrm{D}} > 0$ at each exact skill level $k$. -/
  supply : Fin numSkills → ℕ
  /-- Strict positivity of exact-level worker supplies. -/
  supply_pos : ∀ k : Fin numSkills, 0 < supply k
  /-- Aggregated skill requirements $\xi_{q,k}$ (workers of skill level $\ge k$) for profile $q$. -/
  req : Fin numProfiles → Fin numSkills → ℕ
  /-- Higher skill levels have non-increasing cumulative requirements
  ($\xi_{q, k_1} \ge \xi_{q, k_2}$ for $k_1 \le k_2$). -/
  req_antitone : ∀ q : Fin numProfiles, Antitone (req q)
  /-- Compatible working profiles $\mathcal{Q}_i \subseteq \mathcal{Q}$ for task $i$. -/
  compatProfiles : Fin numTasks → Finset (Fin numProfiles)
  /-- Each task has at least one compatible working profile. -/
  compatProfiles_nonempty : ∀ i : Fin numTasks, (compatProfiles i).Nonempty
  /-- Processing time $p_{i,q} > 0$ of task $i$ under profile $q$. -/
  procTime : Fin numTasks → Fin numProfiles → ℕ
  /-- Processing times are strictly positive. -/
  procTime_pos : ∀ (i : Fin numTasks) (q : Fin numProfiles), 0 < procTime i q
  /-- Earliest start time $\mathrm{ES}_i$ of task $i$. -/
  earliestStart : Fin numTasks → ℕ
  /-- Latest finish time $\mathrm{LF}_i$ of task $i$. -/
  latestFinish : Fin numTasks → ℕ
  /-- Extended latest finish time $\mathrm{LF}_i^{\mathrm{e}}$ of task $i$. -/
  extLatestFinish : Fin numTasks → ℕ
  /-- $\mathrm{ES}_i \le \mathrm{LF}_i$ for every task $i$. -/
  es_le_lf : ∀ i : Fin numTasks, earliestStart i ≤ latestFinish i
  /-- $\mathrm{LF}_i \le \mathrm{LF}_i^{\mathrm{e}}$ for every task $i$. -/
  lf_le_ext : ∀ i : Fin numTasks, latestFinish i ≤ extLatestFinish i
  /-- Importance weight $w_i \ge 0$ of task $i$. -/
  weight : Fin numTasks → ℝ
  /-- Task weights are nonnegative. -/
  weight_nonneg : ∀ i : Fin numTasks, 0 ≤ weight i
  /-- Discretized planning horizon $\mathcal{T}$. -/
  horizon : Finset ℕ
  /-- Time bins $\mathcal{B}_b \subseteq \mathcal{T}$ partitioning $\mathcal{T}$. -/
  binSet : Fin numBins → Finset ℕ
  /-- Total map sending a time step $t$ to its time-bin index $k(t)$. -/
  binOf : ℕ → Fin numBins
  /-- Each time bin is a subset of the planning horizon $\mathcal{T}$. -/
  binSet_subset : ∀ b : Fin numBins, binSet b ⊆ horizon
  /-- On $\mathcal{T}$, membership in $\mathcal{B}_b$ agrees with `binOf t = b`. -/
  mem_binSet_iff : ∀ t ∈ horizon, ∀ b : Fin numBins, t ∈ binSet b ↔ binOf t = b
  /-- Minimum service level $\alpha \in [0, 1]$ for task chance constraints. -/
  minServiceLevel : ℝ
  /-- $\alpha \ge 0$. -/
  alpha_nonneg : 0 ≤ minServiceLevel
  /-- $\alpha \le 1$. -/
  alpha_le_one : minServiceLevel ≤ 1
  /-- Quantile level $\gamma \in [0, 1]$ used in master problem workforce constraints. -/
  workforceQuantile : ℝ
  /-- $\gamma \ge 0$. -/
  gamma_nonneg : 0 ≤ workforceQuantile
  /-- $\gamma \le 1$. -/
  gamma_le_one : workforceQuantile ≤ 1

scoped instance instNeZeroNumSkills (P : TaskRoutingProblem) : NeZero P.numSkills :=
  P.numSkills_neZero

scoped instance instNeZeroNumBins (P : TaskRoutingProblem) : NeZero P.numBins :=
  P.numBins_neZero

namespace TaskRoutingProblem

variable (P : TaskRoutingProblem)

/-- Cumulative available workforce $N_k = \sum_{l \ge k} N_l^{\mathrm{D}}$ of skill level at
least $k$. -/
def cumSupply (k : Fin P.numSkills) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l), P.supply l

/-- Definitional unfolding for `TaskRoutingProblem.cumSupply`. -/
theorem cumSupply_def (k : Fin P.numSkills) :
    P.cumSupply k = ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l), P.supply l :=
  rfl

/-- Cumulative supply $N_k$ is antitone in $k$. -/
theorem cumSupply_antitone : Antitone P.cumSupply := by
  intro k₁ k₂ hk
  unfold cumSupply
  apply Finset.sum_le_sum_of_subset
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact hk.trans hl

/-- Cumulative supply $N_k$ is strictly positive for every skill level $k$. -/
theorem cumSupply_pos (k : Fin P.numSkills) : 0 < P.cumSupply k := by
  unfold cumSupply
  exact Finset.sum_pos (fun l _ ↦ P.supply_pos l) ⟨k, by simp⟩

/-- Earliest possible finish time $\mathrm{EF}_i = \mathrm{ES}_i + \min_{q \in \mathcal{Q}_i}
p_{i,q}$ of task $i$. -/
def earliestPossibleFinish (i : Fin P.numTasks) : ℕ :=
  P.earliestStart i + (P.compatProfiles i).inf' (P.compatProfiles_nonempty i) (P.procTime i)

/-- Definitional unfolding for `TaskRoutingProblem.earliestPossibleFinish`. -/
theorem earliestPossibleFinish_def (i : Fin P.numTasks) :
    P.earliestPossibleFinish i =
      P.earliestStart i +
        (P.compatProfiles i).inf' (P.compatProfiles_nonempty i) (P.procTime i) :=
  rfl

/-- For any compatible profile $q \in \mathcal{Q}_i$,
$\mathrm{EF}_i \le \mathrm{ES}_i + p_{i,q}$. -/
theorem earliestPossibleFinish_le (i : Fin P.numTasks) {q : Fin P.numProfiles}
    (hq : q ∈ P.compatProfiles i) :
    P.earliestPossibleFinish i ≤ P.earliestStart i + P.procTime i q := by
  unfold earliestPossibleFinish
  exact Nat.add_le_add_left (Finset.inf'_le (f := P.procTime i) hq) _

/-- Finite set $\mathcal{S}_q$ of skill compositions assignable to profile $q$. -/
def skillComps (q : Fin P.numProfiles) : Finset (Fin P.numSkills → ℕ) :=
  skillCompsOfReq (P.req q)

/-- Definitional unfolding for `TaskRoutingProblem.skillComps`. -/
theorem skillComps_def (q : Fin P.numProfiles) :
    P.skillComps q = skillCompsOfReq (P.req q) :=
  rfl

/-- Membership characterization for `TaskRoutingProblem.skillComps`. -/
@[simp, grind =]
theorem mem_skillComps_iff (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) :
    s ∈ P.skillComps q ↔ IsAssignableSkillComp (P.req q) s :=
  mem_skillCompsOfReq_iff (P.req q) s

/-- Every profile $q$ admits at least one assignable skill composition. -/
theorem skillComps_nonempty (q : Fin P.numProfiles) : (P.skillComps q).Nonempty :=
  skillCompsOfReq_nonempty (P.req_antitone q)

/-- Disaggregated working profiles $\mathcal{Q}^{\mathrm{D}} = \{(q, s) : q \in \mathcal{Q},
s \in \mathcal{S}_q\}$. -/
abbrev DisaggProfile : Type :=
  (q : Fin P.numProfiles) × ↥(P.skillComps q)

/-- The set $\mathcal{Q}^r = \bigcap_{i \in \mathcal{I}^r} \mathcal{Q}_i$ of profiles compatible
with every task on route `r`. -/
def routeProfiles (r : Route P.numTasks) : Finset (Fin P.numProfiles) :=
  r.taskSet.inf' r.taskSet_nonempty P.compatProfiles

/-- A profile $q$ belongs to $\mathcal{Q}^r$ iff $q \in \mathcal{Q}_i$ for every
$i \in \mathcal{I}^r$. -/
@[simp, grind =]
theorem mem_routeProfiles_iff (r : Route P.numTasks) (q : Fin P.numProfiles) :
    q ∈ P.routeProfiles r ↔ ∀ i ∈ r.taskSet, q ∈ P.compatProfiles i := by
  simp [routeProfiles, Finset.mem_inf']

/-- Locations in the routing network: `none` denotes the central depot $d$, and `some i`
denotes task $i \in \mathcal{I}$. -/
abbrev Location : Type :=
  Option (Fin P.numTasks)

/-- The set $E = \{(u, v) : u, v \in \mathcal{I} \cup \{d\}, u \neq v\}$ of directed arcs between
distinct locations. -/
def arcSet : Finset (P.Location × P.Location) :=
  Finset.univ.filter (fun e ↦ e.1 ≠ e.2)

/-- Membership in `arcSet` characterizes distinct pairs of locations. -/
@[simp, grind =]
theorem mem_arcSet_iff (u v : P.Location) :
    (u, v) ∈ P.arcSet ↔ u ≠ v := by
  simp [arcSet]

/-- Quadratic delay penalty $P_i(t) = \max(0, t - \mathrm{LF}_i)^2$ for finishing task $i$ at
time $t$. -/
def delayPenalty (i : Fin P.numTasks) (t : ℕ) : ℝ :=
  if P.latestFinish i < t then ((t - P.latestFinish i : ℕ) : ℝ) ^ 2 else 0

/-- Definitional unfolding for `TaskRoutingProblem.delayPenalty`. -/
theorem delayPenalty_def (i : Fin P.numTasks) (t : ℕ) :
    P.delayPenalty i t =
      if P.latestFinish i < t then ((t - P.latestFinish i : ℕ) : ℝ) ^ 2 else 0 :=
  rfl

/-- `delayPenalty` vanishes when $t \le \mathrm{LF}_i$. -/
@[simp]
theorem delayPenalty_of_le (i : Fin P.numTasks) {t : ℕ} (ht : t ≤ P.latestFinish i) :
    P.delayPenalty i t = 0 := by
  simp [delayPenalty, Nat.not_lt.mpr ht]

/-- `delayPenalty` equals $(t - \mathrm{LF}_i)^2$ when $t > \mathrm{LF}_i$. -/
@[simp]
theorem delayPenalty_of_lt (i : Fin P.numTasks) {t : ℕ} (ht : P.latestFinish i < t) :
    P.delayPenalty i t = ((t - P.latestFinish i : ℕ) : ℝ) ^ 2 := by
  simp [delayPenalty, ht]

/-- `delayPenalty` is always nonnegative. -/
theorem delayPenalty_nonneg (i : Fin P.numTasks) (t : ℕ) : 0 ≤ P.delayPenalty i t := by
  unfold delayPenalty
  split_ifs
  · positivity
  · exact le_rfl

/-- `delayPenalty` is monotone non-decreasing in the finish time $t$. -/
theorem delayPenalty_monotone (i : Fin P.numTasks) : Monotone (P.delayPenalty i) := by
  intro t₁ t₂ ht
  unfold delayPenalty
  split_ifs with h₁ h₂ h₂
  · have hsub : t₁ - P.latestFinish i ≤ t₂ - P.latestFinish i := Nat.sub_le_sub_right ht _
    have hcast : ((t₁ - P.latestFinish i : ℕ) : ℝ) ≤ ((t₂ - P.latestFinish i : ℕ) : ℝ) := by
      exact_mod_cast hsub
    have hnonneg : (0 : ℝ) ≤ ((t₁ - P.latestFinish i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact pow_le_pow_left₀ hnonneg hcast 2
  · omega
  · positivity
  · exact le_rfl

end TaskRoutingProblem

end Papers.arxiv_2405_20912
