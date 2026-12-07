module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v4), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.Geometry

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Safe Reward Balancing (RB-S), Cumulative Adjustments, and Hierarchical MDPs

Formalization of Safe Reward Balancing (RB-S), classic and geometric safety invariants,
cumulative reward-transformation adjustments, and exact finite-step convergence on hierarchical
MDPs from Section 4, Appendix B.2, and Appendix C.2 of *MDP Geometry, Normalization and Reward
Balancing Solvers* (`arXiv:2407.06712v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.06712».shiftRewards`, `Papers.«arxiv-2407.06712».shiftRewardsMax`:
  constant action-reward shifts and initial shift by the global maximum reward.
* `Papers.«arxiv-2407.06712».isEpsOptimalLe_of_ge_of_nonpos`,
  `Papers.«arxiv-2407.06712».isEpsOptimalPolicy_of_gt_of_nonpos`,
  `Papers.«arxiv-2407.06712».isEpsOptimalPolicy_of_rMax_div_lt`: approximate optimality of
  statewise reward-maximizing policies on MDPs with nonpositive rewards.
* `Papers.«arxiv-2407.06712».rbsDelta`, `Papers.«arxiv-2407.06712».rbsUpdatePolicy`,
  `Papers.«arxiv-2407.06712».rbsStep`, `Papers.«arxiv-2407.06712».rbsSeq`,
  `Papers.«arxiv-2407.06712».rbsGreedyPolicy`: Safe Reward Balancing state updates, implicit
  policies, single-step and iterated reward sequences, and greedy output policies.
* `Papers.«arxiv-2407.06712».policyVal_le_neg_rbsDelta`,
  `Papers.«arxiv-2407.06712».optVal_le_neg_rbsDelta`,
  `Papers.«arxiv-2407.06712».rbsStep_nonpos`, `Papers.«arxiv-2407.06712».rbsSeq_nonpos`,
  `Papers.«arxiv-2407.06712».rbsDelta_hyperplane_geometry`: classic MDP value safety, reward
  nonpositivity preservation, and single-state supporting-hyperplane geometry.
* `Papers.«arxiv-2407.06712».rbsCumDelta`,
  `Papers.«arxiv-2407.06712».rbsSeq_eq_transformReward_rbsCumDelta`,
  `Papers.«arxiv-2407.06712».affineEquivalent_rbsSeq`: cumulative RB-S adjustments and affine
  equivalence of `rbsSeq` to the initial reward vector.
* `Papers.«arxiv-2407.06712».IsHierarchicalMDP`,
  `Papers.«arxiv-2407.06712».rbsSeq_stateMaxReward_eq_zero_of_isHierarchicalMDP`,
  `Papers.«arxiv-2407.06712».isNormalMDP_rbsSeq_of_isHierarchicalMDP`,
  `Papers.«arxiv-2407.06712».isOptimalPolicy_rbsGreedyPolicy_of_isHierarchicalMDP`: hierarchical
  MDPs and exact convergence in at most `C` iterations.

## Source correspondence

* Section 4 (`main.tex`, lines 359–396): initial constant shift,
  Lemma 4.1 (`lem:approxite_solution`), and Algorithm 1 (`alg:simple_vf_alg`, RB-S).
* Section 4 & Appendix B.2 (lines 400–409, 667–681): Definition 4.2 (hierarchical MDPs) and
  Theorem 4.3 (`thm:hier_conv`).
* Appendix C.2 (lines 1042–1075): classic MDP value upper bound, Proposition C.1
  (`prop:nonpositive`), and Figure 3 (`fig:rbs_action_choice`) hyperplane geometry.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Initial Constant Reward Shift and Approximate Optimality Lemma -/

section InitialShiftAndApprox

variable {S A : Type*}

/-- Subtract a constant `c` from every action reward: `r' a = r a - c`. -/
def shiftRewards (r : A → ℝ) (c : ℝ) : A → ℝ := fun a ↦ r a - c

lemma shiftRewards_def (r : A → ℝ) (c : ℝ) :
    shiftRewards r c = fun a ↦ r a - c := by
  ext a
  simp [shiftRewards]

@[simp, grind =]
lemma shiftRewards_apply (r : A → ℝ) (c : ℝ) (a : A) :
    shiftRewards r c a = r a - c := by
  simp [shiftRewards]

/-- Initial shift of an action-reward vector by its global maximum reward so that all shifted
rewards are nonpositive and at least one action has zero reward. -/
noncomputable def shiftRewardsMax [Fintype A] [Nonempty A] (r : A → ℝ) : A → ℝ :=
  shiftRewards r (Finset.univ.sup' Finset.univ_nonempty r)

lemma shiftRewardsMax_def [Fintype A] [Nonempty A] (r : A → ℝ) :
    shiftRewardsMax r = shiftRewards r (Finset.univ.sup' Finset.univ_nonempty r) := by
  ext a
  simp [shiftRewardsMax]

@[simp, grind =]
lemma shiftRewardsMax_apply [Fintype A] [Nonempty A] (r : A → ℝ) (a : A) :
    shiftRewardsMax r a = r a - Finset.univ.sup' Finset.univ_nonempty r := by
  simp [shiftRewardsMax]

/-- Shifting every action reward by the global maximum produces nonpositive rewards. -/
lemma shiftRewardsMax_nonpos [Fintype A] [Nonempty A] (r : A → ℝ) (a : A) :
    shiftRewardsMax r a ≤ 0 := by
  rw [shiftRewardsMax_apply, sub_nonpos]
  exact Finset.le_sup' r (Finset.mem_univ a)

/-- Shifting every action reward by the global maximum leaves at least one zero-reward action. -/
lemma exists_shiftRewardsMax_eq_zero [Fintype A] [Nonempty A] (r : A → ℝ) :
    ∃ a : A, shiftRewardsMax r a = 0 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  exact ⟨a, by rw [shiftRewardsMax_apply, ha, sub_self]⟩

/-- Constant reward shifts agree with $\mathcal{L}^\Delta$ for constant
$\Delta = -c / (1 - \gamma)$. -/
theorem shiftRewards_eq_transformReward [Fintype S] (st : A → S) (P : A → PMF S) {γ : ℝ}
    (hγ : γ ≠ 1) (r : A → ℝ) (c : ℝ) :
    shiftRewards r c = transformReward st P γ (Function.const S (-c / (1 - γ))) r := by
  ext a
  rw [shiftRewards_apply, transformReward_apply]
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  simp only [Function.const_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  field_simp [h1γ]
  ring

/-- Constant reward shifts preserve action advantages with respect to any policy. -/
theorem advantage_shiftRewards [Fintype S] (st : A → S) (P : A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A → ℝ) (c : ℝ) (a : A) (π : Policy st) :
    advantage P (shiftRewards r c) st hγ₀ hγ₁ a π = advantage P r st hγ₀ hγ₁ a π := by
  rw [shiftRewards_eq_transformReward st P hγ₁.ne r c]
  exact advantage_transformReward P r hγ₀ hγ₁ _ a π

/-- Constant reward shifts preserve exact policy optimality. -/
theorem isOptimalPolicy_shiftRewards_iff [Fintype S] (st : A → S) (P : A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A → ℝ) (c : ℝ) (π : Policy st) :
    IsOptimalPolicy P (shiftRewards r c) hγ₀ hγ₁ π ↔ IsOptimalPolicy P r hγ₀ hγ₁ π := by
  rw [shiftRewards_eq_transformReward st P hγ₁.ne r c]
  exact isOptimalPolicy_congr_affineEquivalent ⟨_, rfl⟩ π

/-- Constant reward shifts preserve strict $\epsilon$-optimality. -/
theorem isEpsOptimalPolicy_shiftRewards_iff [Fintype S] [Fintype A]
    {st : A → S} (hst : Function.Surjective st) (P : A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : A → ℝ) (c ε : ℝ) (π : Policy st) :
    IsEpsOptimalPolicy P (shiftRewards r c) hst hγ₀ hγ₁ ε π ↔
      IsEpsOptimalPolicy P r hst hγ₀ hγ₁ ε π := by
  rw [shiftRewards_eq_transformReward st P hγ₁.ne r c]
  exact isEpsOptimalPolicy_transformReward_iff hst _ r ε π

/-- Constant reward shifts preserve non-strict $\epsilon$-optimality. -/
theorem isEpsOptimalLe_shiftRewards_iff [Fintype S] [Fintype A]
    {st : A → S} (hst : Function.Surjective st) (P : A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : A → ℝ) (c ε : ℝ) (π : Policy st) :
    IsEpsOptimalLe P (shiftRewards r c) hst hγ₀ hγ₁ ε π ↔
      IsEpsOptimalLe P r hst hγ₀ hγ₁ ε π := by
  simp only [isEpsOptimalLe_iff, shiftRewards_eq_transformReward st P hγ₁.ne r c,
    optVal_transformReward, policyVal_transformReward, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Statewise reward-maximizing policies are `(-rMin / (1 - γ))`-optimal (non-strict) when all
action rewards are nonpositive and every state has maximum reward at least `rMin`. -/
theorem isEpsOptimalLe_of_ge_of_nonpos [Fintype S] [Fintype A] {st : A → S}
    (hst : Function.Surjective st) (P : A → PMF S) {r : A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {rMin : ℝ} (hr_nonpos : ∀ a : A, r a ≤ 0)
    (hr_ge : ∀ s : S, rMin ≤ stateMaxReward st hst r s) (π : Policy st)
    (hπ : ∀ s : S, r (π s) = stateMaxReward st hst r s) :
    IsEpsOptimalLe P r hst hγ₀ hγ₁ (-rMin / (1 - γ)) π := by
  rw [isEpsOptimalLe_iff]
  intro s
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
  have hopt_nonpos : optVal st P r hst hγ₀ hγ₁ s ≤ 0 := by
    rw [← hopt]
    exact policyVal_nonpos_of_nonpos P r hγ₀ hγ₁ πopt hr_nonpos s
  have hpi_ge : rMin / (1 - γ) ≤ policyVal P r hγ₀ hγ₁ π s :=
    div_one_sub_le_policyVal_of_ge P r hγ₀ hγ₁ π (fun s' ↦ (hr_ge s').trans_eq (hπ s').symm) s
  linarith [neg_div (1 - γ) rMin]

/-- Statewise reward-maximizing policies are strictly `(-rMin / (1 - γ))`-optimal when all action
rewards are nonpositive and every state has maximum reward strictly above `rMin`. -/
theorem isEpsOptimalPolicy_of_gt_of_nonpos [Fintype S] [Fintype A] {st : A → S}
    (hst : Function.Surjective st) (P : A → PMF S) {r : A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {rMin : ℝ} (hr_nonpos : ∀ a : A, r a ≤ 0)
    (hr_gt : ∀ s : S, rMin < stateMaxReward st hst r s) (π : Policy st)
    (hπ : ∀ s : S, r (π s) = stateMaxReward st hst r s) :
    IsEpsOptimalPolicy P r hst hγ₀ hγ₁ (-rMin / (1 - γ)) π := by
  rw [isEpsOptimalPolicy_iff]
  intro s
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
  have hopt_nonpos : optVal st P r hst hγ₀ hγ₁ s ≤ 0 := by
    rw [← hopt]
    exact policyVal_nonpos_of_nonpos P r hγ₀ hγ₁ πopt hr_nonpos s
  have hpi_lt : rMin / (1 - γ) < policyVal P r hγ₀ hγ₁ π s :=
    div_one_sub_lt_policyVal_of_gt P r hγ₀ hγ₁ π (fun s' ↦ (hr_gt s').trans_eq (hπ s').symm) s
  linarith [neg_div (1 - γ) rMin]

/-- When all rewards are nonpositive and `rMax / (1 - γ) < ε`, any statewise reward-maximizing
policy is strictly `ε`-optimal. -/
theorem isEpsOptimalPolicy_of_rMax_div_lt [Fintype S] [Nonempty S] [Fintype A] {st : A → S}
    (hst : Function.Surjective st) (P : A → PMF S) {r : A → ℝ} {γ ε : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hr_nonpos : ∀ a : A, r a ≤ 0)
    (hstop : rMax st hst r / (1 - γ) < ε) (π : Policy st)
    (hπ : ∀ s : S, r (π s) = stateMaxReward st hst r s) :
    IsEpsOptimalPolicy P r hst hγ₀ hγ₁ ε π := by
  have hle := isEpsOptimalLe_of_ge_of_nonpos hst P hγ₀ hγ₁ hr_nonpos
    (neg_rMax_le_stateMaxReward hst r) π hπ
  rw [isEpsOptimalLe_iff] at hle
  rw [isEpsOptimalPolicy_iff]
  intro s
  have hs := hle s
  rw [neg_neg] at hs
  exact hs.trans_lt hstop

end InitialShiftAndApprox

/-! ### 2. Safe Reward Balancing (RB-S), Safety Bounds, and Cumulative Adjustments -/

section SafeRewardBalancing

/-- For `0 ≤ γ < 1`, every self-loop denominator `1 - γ * P(s | a)` is strictly positive. -/
lemma one_sub_gamma_mul_toReal_pos {S A : Type*} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : A → PMF S) (a : A) (s : S) : 0 < 1 - γ * (P a s).toReal := by
  have hp1 : (P a s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P a) s)
  have hmul : γ * (P a s).toReal ≤ γ := by simpa using mul_le_mul_of_nonneg_left hp1 hγ₀
  linarith

variable {S A : Type*} [Fintype A]

/-- Safe Reward Balancing state update magnitude
$\delta_s = -\max_{a : \mathrm{st}(a) = s} r^a / (1 - \gamma P(s \mid a))$. -/
noncomputable def rbsDelta (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    (γ : ℝ) (r : A → ℝ) (s : S) : ℝ := by
  classical
  exact -((Finset.univ.filter (fun a : A ↦ st a = s)).sup'
    (state_fiber_nonempty st hst s) (fun a ↦ r a / (1 - γ * (P a s).toReal)))

lemma rbsDelta_def (st : A → S) (P : A → PMF S) (hst : Function.Surjective st) (γ : ℝ)
    (r : A → ℝ) :
    rbsDelta st P hst γ r = fun s ↦ by
      classical
      exact -((Finset.univ.filter (fun a : A ↦ st a = s)).sup'
        (state_fiber_nonempty st hst s) (fun a ↦ r a / (1 - γ * (P a s).toReal))) := by
  ext s
  rfl

@[simp, grind =]
lemma rbsDelta_apply (st : A → S) (P : A → PMF S) (hst : Function.Surjective st) (γ : ℝ)
    (r : A → ℝ) (s : S) :
    rbsDelta st P hst γ r s = by
      classical
      exact -((Finset.univ.filter (fun a : A ↦ st a = s)).sup'
        (state_fiber_nonempty st hst s) (fun a ↦ r a / (1 - γ * (P a s).toReal))) := by
  rfl

lemma rbsDelta_eq_sup' [DecidableEq S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) (s : S) :
    rbsDelta st P hst γ r s =
      -((Finset.univ.filter (fun a : A ↦ st a = s)).sup'
        (state_fiber_nonempty st hst s) (fun a ↦ r a / (1 - γ * (P a s).toReal))) := by
  classical
  rw [rbsDelta_apply]
  congr 1
  refine Finset.sup'_congr _ ?_ fun _ _ ↦ rfl
  ext a
  simp

lemma div_le_neg_rbsDelta (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    (γ : ℝ) (r : A → ℝ) {a : A} {s : S} (hsa : st a = s) :
    r a / (1 - γ * (P a s).toReal) ≤ -rbsDelta st P hst γ r s := by
  classical
  rw [rbsDelta_apply, neg_neg]
  have ha : a ∈ Finset.univ.filter (fun b : A ↦ st b = s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsa⟩
  exact Finset.le_sup' (fun b ↦ r b / (1 - γ * (P b s).toReal)) ha

lemma exists_action_rbsDelta_eq (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) (s : S) :
    ∃ a : A, st a = s ∧ r a / (1 - γ * (P a s).toReal) = -rbsDelta st P hst γ r s := by
  classical
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' (state_fiber_nonempty st hst s)
    (fun b ↦ r b / (1 - γ * (P b s).toReal))
  refine ⟨a, (Finset.mem_filter.mp ha_mem).2, ?_⟩
  rw [rbsDelta_apply, neg_neg, ha_eq]

/-- Implicit deterministic policy $\pi_t$ choosing an action attaining the RB-S ratio maximum at
every state. -/
noncomputable def rbsUpdatePolicy (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) : Policy st :=
  ⟨fun s ↦ (exists_action_rbsDelta_eq st P hst γ r s).choose,
    fun s ↦ (exists_action_rbsDelta_eq st P hst γ r s).choose_spec.1⟩

lemma rbsUpdatePolicy_apply_eq (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) (s : S) :
    r (rbsUpdatePolicy st P hst γ r s) /
        (1 - γ * (P (rbsUpdatePolicy st P hst γ r s) s).toReal) =
      -rbsDelta st P hst γ r s :=
  (exists_action_rbsDelta_eq st P hst γ r s).choose_spec.2

lemma rbsUpdatePolicy_reward_eq (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : A → ℝ) (s : S) :
    r (rbsUpdatePolicy st P hst γ r s) =
      -(1 - γ * (P (rbsUpdatePolicy st P hst γ r s) s).toReal) * rbsDelta st P hst γ r s := by
  have hden := (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P (rbsUpdatePolicy st P hst γ r s) s).ne'
  have heq := rbsUpdatePolicy_apply_eq st P hst γ r s
  field_simp [hden] at heq
  linarith

/-- One Safe Reward Balancing step $r_{t+1} = \mathcal{L}^{\Delta_t} r_t$. -/
noncomputable def rbsStep [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) : A → ℝ :=
  transformReward st P γ (rbsDelta st P hst γ r) r

lemma rbsStep_def [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) :
    rbsStep st P hst γ r = transformReward st P γ (rbsDelta st P hst γ r) r := by
  ext a
  simp [rbsStep]

@[simp, grind =]
lemma rbsStep_apply [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) (a : A) :
    rbsStep st P hst γ r a =
      transformReward st P γ (rbsDelta st P hst γ r) r a := by
  simp [rbsStep]

/-- Iterated RB-S reward sequence $r_t = (\mathrm{rbsStep})^t(r_0)$ starting from $r_0$. -/
noncomputable def rbsSeq [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : A → ℝ :=
  (rbsStep st P hst γ)^[t] r₀

lemma rbsSeq_def [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsSeq st P hst γ r₀ t = (rbsStep st P hst γ)^[t] r₀ := by
  ext a
  simp [rbsSeq]

@[simp, grind =]
lemma rbsSeq_zero [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) :
    rbsSeq st P hst γ r₀ 0 = r₀ := by
  simp [rbsSeq]

@[simp, grind =]
lemma rbsSeq_succ [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsSeq st P hst γ r₀ (t + 1) = rbsStep st P hst γ (rbsSeq st P hst γ r₀ t) := by
  rw [rbsSeq_def, Function.iterate_succ_apply', rbsSeq_def]

/-- Greedy output policy selecting an action attaining `stateMaxReward` at step `t`. -/
noncomputable def rbsGreedyPolicy [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : Policy st :=
  ⟨fun s ↦ (exists_action_stateMaxReward_eq hst (rbsSeq st P hst γ r₀ t) s).choose,
    fun s ↦ (exists_action_stateMaxReward_eq hst (rbsSeq st P hst γ r₀ t) s).choose_spec.1⟩

lemma rbsGreedyPolicy_reward_eq [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) (s : S) :
    rbsSeq st P hst γ r₀ t (rbsGreedyPolicy st P hst γ r₀ t s) =
      stateMaxReward st hst (rbsSeq st P hst γ r₀ t) s :=
  (exists_action_stateMaxReward_eq hst (rbsSeq st P hst γ r₀ t) s).choose_spec.2

/-- When all action rewards are nonpositive, every policy's value at state `s` is bounded above by
the discounted reward collected before leaving `s`: `V^π(s) ≤ r(π s) / (1 - γ P(s | π s))`. -/
theorem policyVal_le_div_one_sub_gamma_mul_of_nonpos {S A : Type*} [Fintype S] {st : A → S}
    (P : A → PMF S) {r : A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ a : A, r a ≤ 0) (π : Policy st) (s : S) :
    policyVal P r hγ₀ hγ₁ π s ≤ r (π s) / (1 - γ * (P (π s) s).toReal) := by
  classical
  have hbell := policyVal_eq_bellman P r hγ₀ hγ₁ π s
  have hsplit : ∑ s' : S, (P (π s) s').toReal * policyVal P r hγ₀ hγ₁ π s' =
      (P (π s) s).toReal * policyVal P r hγ₀ hγ₁ π s +
        ∑ s' ∈ Finset.univ.erase s, (P (π s) s').toReal * policyVal P r hγ₀ hγ₁ π s' :=
    (Finset.add_sum_erase Finset.univ
      (fun s' ↦ (P (π s) s').toReal * policyVal P r hγ₀ hγ₁ π s') (Finset.mem_univ s)).symm
  have htail : γ * ∑ s' ∈ Finset.univ.erase s,
      (P (π s) s').toReal * policyVal P r hγ₀ hγ₁ π s' ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hγ₀ (Finset.sum_nonpos fun s' _ ↦
      mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (policyVal_nonpos_of_nonpos P r hγ₀ hγ₁ π hr s'))
  have hden := one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P (π s) s
  rw [le_div_iff₀ hden]
  rw [hsplit] at hbell
  linarith

/-- Classic MDP safety bound: when `∀ a, r a ≤ 0`, every policy satisfies
`V^π(s) ≤ -rbsDelta st P hst γ r s`. -/
theorem policyVal_le_neg_rbsDelta [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) (π : Policy st) (s : S) :
    policyVal P r hγ₀ hγ₁ π s ≤ -rbsDelta st P hst γ r s :=
  (policyVal_le_div_one_sub_gamma_mul_of_nonpos P hγ₀ hγ₁ hr π s).trans
    (div_le_neg_rbsDelta st P hst γ r (π.apply_st s))

/-- Classic MDP safety bound for optimal values: when `∀ a, r a ≤ 0`,
`optVal st P r hst hγ₀ hγ₁ s ≤ -rbsDelta st P hst γ r s`. -/
theorem optVal_le_neg_rbsDelta [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) (s : S) :
    optVal st P r hst hγ₀ hγ₁ s ≤ -rbsDelta st P hst γ r s := by
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
  rw [← hopt]
  exact policyVal_le_neg_rbsDelta st P hst hγ₀ hγ₁ hr πopt s

/-- Optimal values remain nonpositive after an RB-S update whenever rewards are nonpositive. -/
theorem optVal_rbsStep_nonpos [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) (s : S) :
    optVal st P (rbsStep st P hst γ r) hst hγ₀ hγ₁ s ≤ 0 := by
  rw [rbsStep_def, optVal_transformReward, Pi.add_apply]
  linarith [optVal_le_neg_rbsDelta st P hst hγ₀ hγ₁ hr s]

lemma rbsDelta_nonneg (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) (s : S) :
    0 ≤ rbsDelta st P hst γ r s := by
  classical
  rw [rbsDelta_apply, neg_nonneg]
  refine Finset.sup'_le _ _ fun a _ ↦ ?_
  exact div_nonpos_of_nonpos_of_nonneg (hr a) (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s).le

lemma rbsDelta_eq_zero_of_stateMaxReward_eq_zero (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) {s : S}
    (hs : stateMaxReward st hst r s = 0) :
    rbsDelta st P hst γ r s = 0 := by
  apply le_antisymm _ (rbsDelta_nonneg st P hst hγ₀ hγ₁ hr s)
  obtain ⟨a, hsa, ha0⟩ := exists_action_stateMaxReward_eq hst r s
  rw [hs] at ha0
  have hle := div_le_neg_rbsDelta st P hst γ r hsa
  rw [ha0, zero_div] at hle
  linarith

lemma stateMaxReward_eq_zero_of_rbsDelta_eq_zero (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) {s : S}
    (hd : rbsDelta st P hst γ r s = 0) :
    stateMaxReward st hst r s = 0 := by
  apply le_antisymm
  · exact (stateMaxReward_le_iff hst r s 0).mpr fun a _ ↦ hr a
  · obtain ⟨a, hsa, ha_eq⟩ := exists_action_rbsDelta_eq st P hst γ r s
    rw [hd, neg_zero, div_eq_zero_iff] at ha_eq
    have hden := (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s).ne'
    have ha0 : r a = 0 := ha_eq.resolve_right hden
    have hle := le_stateMaxReward hst r a
    rwa [hsa, ha0] at hle

/-- Single-step nonpositivity invariant: `rbsStep` preserves `∀ a, r a ≤ 0`. -/
theorem rbsStep_nonpos [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) (a : A) :
    rbsStep st P hst γ r a ≤ 0 := by
  classical
  rw [rbsStep_apply, transformReward_apply]
  let Δ := rbsDelta st P hst γ r
  have hΔ_nonneg : ∀ s' : S, 0 ≤ Δ s' := rbsDelta_nonneg st P hst hγ₀ hγ₁ hr
  have hsplit : ∑ s' : S, (P a s').toReal * Δ s' =
      (P a (st a)).toReal * Δ (st a) +
        ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * Δ s' :=
    (Finset.add_sum_erase Finset.univ (fun s' ↦ (P a s').toReal * Δ s')
      (Finset.mem_univ (st a))).symm
  have htail_nonneg : 0 ≤ γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * Δ s' :=
    mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hΔ_nonneg s'))
  have hden := one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)
  have hdiv := div_le_neg_rbsDelta st P hst γ r (s := st a) rfl
  have hmain : r a + (1 - γ * (P a (st a)).toReal) * Δ (st a) ≤ 0 := by
    have hmul : r a ≤ -Δ (st a) * (1 - γ * (P a (st a)).toReal) :=
      (div_le_iff₀ hden).mp hdiv
    linarith
  change r a - (γ * ∑ s' : S, (P a s').toReal * Δ s' - Δ (st a)) ≤ 0
  rw [hsplit]
  linarith

/-- Iterated nonpositivity invariant: `rbsSeq st P hst γ r₀ t a ≤ 0` for all `t` and `a` whenever
`∀ a, r₀ a ≤ 0`. -/
theorem rbsSeq_nonpos [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) (a : A) :
    rbsSeq st P hst γ r₀ t a ≤ 0 := by
  induction t generalizing a with
  | zero => exact hr₀ a
  | succ t ih =>
    rw [rbsSeq_succ]
    exact rbsStep_nonpos st P hst hγ₀ hγ₁ ih a

/-- Geometric hyperplane interpretation of `rbsDelta`: the single-state pseudo-policy vector
supported at `s` with value `-rbsDelta st P hst γ r s` keeps every action at `s` on or below the
hyperplane, is incident to `rbsUpdatePolicy st P hst γ r s`, and vanishes on the self-loop origin
points `selfLoopVec γ s' 0` for `s' ≠ s`. -/
theorem rbsDelta_hyperplane_geometry [Fintype S] [DecidableEq S] (st : A → S)
    (P : A → PMF S) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : A → ℝ) (s : S) :
    let v : S → ℝ := fun s' ↦ if s' = s then -rbsDelta st P hst γ r s else 0
    (∀ a : A, st a = s → actionVec st P r γ a ⬝ᵥ policyVec v ≤ 0) ∧
      actionVec st P r γ (rbsUpdatePolicy st P hst γ r s) ⬝ᵥ policyVec v = 0 ∧
      (∀ s' : S, s' ≠ s → selfLoopVec γ s' 0 ⬝ᵥ policyVec v = 0) := by
  intro v
  have hsum : ∀ a : A, ∑ s' : S, (P a s').toReal * v s' =
      -(P a s).toReal * rbsDelta st P hst γ r s := fun a ↦ by
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [v, hs'])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [v]
  refine ⟨fun a hsa ↦ ?_, ?_, fun s' hs' ↦ ?_⟩
  · rw [actionVec_dotProduct_policyVec, advantageVal_def, hsa, hsum a]
    simp only [v, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hden := one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s
    have hdiv := div_le_neg_rbsDelta st P hst γ r hsa
    have hmul : r a ≤ -rbsDelta st P hst γ r s * (1 - γ * (P a s).toReal) :=
      (div_le_iff₀ hden).mp hdiv
    have hring : -rbsDelta st P hst γ r s * (1 - γ * (P a s).toReal) =
        -(γ * (-(P a s).toReal * rbsDelta st P hst γ r s) - -rbsDelta st P hst γ r s) := by ring
    linarith
  · rw [actionVec_dotProduct_policyVec, advantageVal_def,
      (rbsUpdatePolicy st P hst γ r).apply_st s, hsum]
    simp only [v, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [rbsUpdatePolicy_reward_eq st P hst hγ₀ hγ₁ r s]
    ring
  · rw [selfLoopVec_dotProduct_policyVec]
    simp [v, hs']

/-- Cumulative RB-S adjustment vector $\sum_{k=0}^{t-1} \Delta_k$ accumulated over `t` steps. -/
noncomputable def rbsCumDelta [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : S → ℝ :=
  ∑ k ∈ Finset.range t, rbsDelta st P hst γ (rbsSeq st P hst γ r₀ k)

lemma rbsCumDelta_def [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsCumDelta st P hst γ r₀ t =
      ∑ k ∈ Finset.range t, rbsDelta st P hst γ (rbsSeq st P hst γ r₀ k) := by
  rfl

lemma rbsCumDelta_apply [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) (s : S) :
    rbsCumDelta st P hst γ r₀ t s =
      ∑ k ∈ Finset.range t, rbsDelta st P hst γ (rbsSeq st P hst γ r₀ k) s := by
  rw [rbsCumDelta_def, Finset.sum_apply]

@[simp, grind =]
lemma rbsCumDelta_zero [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) :
    rbsCumDelta st P hst γ r₀ 0 = 0 := by
  simp [rbsCumDelta_def]

@[simp, grind =]
lemma rbsCumDelta_succ [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsCumDelta st P hst γ r₀ (t + 1) =
      rbsCumDelta st P hst γ r₀ t + rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t) := by
  rw [rbsCumDelta_def, Finset.sum_range_succ, ← rbsCumDelta_def]

/-- After `t` RB-S steps, `rbsSeq` equals `transformReward` applied to `r₀` with `rbsCumDelta`. -/
theorem rbsSeq_eq_transformReward_rbsCumDelta [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsSeq st P hst γ r₀ t = transformReward st P γ (rbsCumDelta st P hst γ r₀ t) r₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rbsSeq_succ, rbsStep_def]
    nth_rw 2 [ih]
    rw [transformReward_add, rbsCumDelta_succ, add_comm]

/-- Every iterate of `rbsSeq` is affine equivalent to the initial reward vector `r₀`. -/
theorem affineEquivalent_rbsSeq [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    AffineEquivalent st P γ r₀ (rbsSeq st P hst γ r₀ t) :=
  ⟨rbsCumDelta st P hst γ r₀ t, rbsSeq_eq_transformReward_rbsCumDelta st P hst γ r₀ t⟩

/-- Policy values at step `t` of RB-S shift by `rbsCumDelta`:
$V_t^\pi = V_0^\pi + \sum_{k=0}^{t-1} \Delta_k$. -/
theorem policyVal_rbsSeq [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (t : ℕ) (π : Policy st) :
    policyVal P (rbsSeq st P hst γ r₀ t) hγ₀ hγ₁ π =
      policyVal P r₀ hγ₀ hγ₁ π + rbsCumDelta st P hst γ r₀ t := by
  rw [rbsSeq_eq_transformReward_rbsCumDelta, policyVal_transformReward]

/-- Optimal values at step `t` of RB-S shift by `rbsCumDelta`:
$V_t^* = V_0^* + \sum_{k=0}^{t-1} \Delta_k$. -/
theorem optVal_rbsSeq [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ) (t : ℕ) :
    optVal st P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ =
      optVal st P r₀ hst hγ₀ hγ₁ + rbsCumDelta st P hst γ r₀ t := by
  rw [rbsSeq_eq_transformReward_rbsCumDelta, optVal_transformReward]

/-- Action advantages with respect to any policy are invariant along `rbsSeq`. -/
theorem advantage_rbsSeq [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (t : ℕ) (a : A) (π : Policy st) :
    advantage P (rbsSeq st P hst γ r₀ t) st hγ₀ hγ₁ a π = advantage P r₀ st hγ₀ hγ₁ a π :=
  advantage_congr_affineEquivalent (affineEquivalent_rbsSeq st P hst γ r₀ t) a π

/-- Exact policy optimality is invariant along `rbsSeq`. -/
theorem isOptimalPolicy_rbsSeq_iff [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (t : ℕ) (π : Policy st) :
    IsOptimalPolicy P (rbsSeq st P hst γ r₀ t) hγ₀ hγ₁ π ↔ IsOptimalPolicy P r₀ hγ₀ hγ₁ π :=
  isOptimalPolicy_congr_affineEquivalent (affineEquivalent_rbsSeq st P hst γ r₀ t) π

/-- Non-strict $\epsilon$-optimality is invariant along `rbsSeq`. -/
theorem isEpsOptimalLe_rbsSeq_iff [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (t : ℕ) (ε : ℝ) (π : Policy st) :
    IsEpsOptimalLe P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ ε π ↔
      IsEpsOptimalLe P r₀ hst hγ₀ hγ₁ ε π := by
  simp only [isEpsOptimalLe_iff, optVal_rbsSeq, policyVal_rbsSeq, Pi.add_apply,
    add_sub_add_right_eq_sub]

/-- Strict $\epsilon$-optimality is invariant along `rbsSeq`. -/
theorem isEpsOptimalPolicy_rbsSeq_iff [Fintype S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (t : ℕ) (ε : ℝ) (π : Policy st) :
    IsEpsOptimalPolicy P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ ε π ↔
      IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε π := by
  rw [rbsSeq_eq_transformReward_rbsCumDelta]
  exact isEpsOptimalPolicy_transformReward_iff hst _ r₀ ε π

end SafeRewardBalancing

/-! ### 3. Hierarchical MDPs and Finite-Step Exact Convergence -/

section HierarchicalMDPs

/-- An MDP is hierarchical via class assignment `cls : S → ℕ` if every action transitions only
back to its own state `st a` or to states of strictly lower class. -/
def IsHierarchicalMDP {S A : Type*} (st : A → S) (P : A → PMF S) (cls : S → ℕ) : Prop :=
  ∀ a : A, ∀ s' : S, s' ≠ st a → (P a s').toReal ≠ 0 → cls s' < cls (st a)

lemma isHierarchicalMDP_def {S A : Type*} (st : A → S) (P : A → PMF S) (cls : S → ℕ) :
    IsHierarchicalMDP st P cls =
      ∀ a : A, ∀ s' : S, s' ≠ st a → (P a s').toReal ≠ 0 → cls s' < cls (st a) := by
  simp only [IsHierarchicalMDP]

@[simp, grind =]
lemma isHierarchicalMDP_iff {S A : Type*} (st : A → S) (P : A → PMF S) (cls : S → ℕ) :
    IsHierarchicalMDP st P cls ↔
      ∀ a : A, ∀ s' : S, s' ≠ st a → (P a s').toReal ≠ 0 → cls s' < cls (st a) := by
  simp only [IsHierarchicalMDP]

variable {S A : Type*} [Fintype S] [Fintype A]

private noncomputable def hierRank (cls : S → ℕ) (s : S) : ℕ := by
  classical
  exact ((Finset.univ.image cls).filter (fun c : ℕ ↦ c < cls s)).card

private lemma hierRank_lt_of_cls_lt (cls : S → ℕ) {s₁ s₂ : S} (h : cls s₁ < cls s₂) :
    hierRank cls s₁ < hierRank cls s₂ := by
  classical
  unfold hierRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc ↦ ?_, ?_⟩)
  · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc1, hc2.trans h⟩
  · intro heq
    have hmem : cls s₁ ∈ (Finset.univ.image cls).filter (fun c : ℕ ↦ c < cls s₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s₁, Finset.mem_univ s₁, rfl⟩, h⟩
    rw [← heq] at hmem
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hmem).2

private lemma hierRank_lt_image_card (cls : S → ℕ) (s : S) :
    hierRank cls s < (Finset.univ.image cls).card := by
  classical
  unfold hierRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc ↦ ?_, ?_⟩)
  · exact (Finset.mem_filter.mp hc).1
  · intro heq
    have hmem : cls s ∈ Finset.univ.image cls := Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
    rw [← heq] at hmem
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hmem).2

private lemma hierRank_le_cls (cls : S → ℕ) (s : S) : hierRank cls s ≤ cls s := by
  classical
  unfold hierRank
  have hsub : (Finset.univ.image cls).filter (fun c : ℕ ↦ c < cls s) ⊆ Finset.range (cls s) :=
    fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma rbsSeq_hier_rank_zero (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (cls : S → ℕ) (hhier : IsHierarchicalMDP st P cls)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) :
    ∀ t : ℕ, ∀ s : S, hierRank cls s < t →
      stateMaxReward st hst (rbsSeq st P hst γ r₀ t) s = 0 := by
  intro t
  induction t with
  | zero =>
    intro s hs
    exact absurd hs (Nat.not_lt_zero _)
  | succ t ih =>
    intro s hs
    classical
    have hdelta_prev : ∀ s' : S, hierRank cls s' < t →
        rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t) s' = 0 := fun s' hs' ↦
      rbsDelta_eq_zero_of_stateMaxReward_eq_zero st P hst hγ₀ hγ₁
        (rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t) (ih s' hs')
    have hstep_act : ∀ a : A, st a = s →
        rbsSeq st P hst γ r₀ (t + 1) a =
          rbsSeq st P hst γ r₀ t a +
            (1 - γ * (P a s).toReal) * rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t) s := by
      intro a hsa
      rw [rbsSeq_succ, rbsStep_apply, transformReward_apply, hsa]
      let Δ := rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t)
      have hsplit : ∑ s' : S, (P a s').toReal * Δ s' =
          (P a s).toReal * Δ s + ∑ s' ∈ Finset.univ.erase s, (P a s').toReal * Δ s' :=
        (Finset.add_sum_erase Finset.univ (fun s' ↦ (P a s').toReal * Δ s')
          (Finset.mem_univ s)).symm
      have hzero : ∑ s' ∈ Finset.univ.erase s, (P a s').toReal * Δ s' = 0 := by
        refine Finset.sum_eq_zero fun s' hs' ↦ ?_
        have hne : s' ≠ st a := hsa ▸ Finset.ne_of_mem_erase hs'
        by_cases hp : (P a s').toReal = 0
        · rw [hp, zero_mul]
        · have hrk : hierRank cls s' < hierRank cls s :=
            hierRank_lt_of_cls_lt cls (hsa ▸ hhier a s' hne hp)
          have hlt_t : hierRank cls s' < t := Nat.lt_of_lt_of_le hrk (Nat.lt_succ_iff.mp hs)
          change (P a s').toReal * rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t) s' = 0
          rw [hdelta_prev s' hlt_t, mul_zero]
      change rbsSeq st P hst γ r₀ t a - (γ * ∑ s' : S, (P a s').toReal * Δ s' - Δ s) = _
      rw [hsplit, hzero, add_zero]
      ring
    apply le_antisymm
    · exact (stateMaxReward_le_iff hst _ s 0).mpr fun a _ ↦
        rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ (t + 1) a
    · obtain ⟨a, hsa, ha_eq⟩ := exists_action_rbsDelta_eq st P hst γ (rbsSeq st P hst γ r₀ t) s
      have hden := (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s).ne'
      have ha_rew : rbsSeq st P hst γ r₀ t a =
          -(1 - γ * (P a s).toReal) * rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t) s := by
        field_simp [hden] at ha_eq
        linarith
      have hnew0 : rbsSeq st P hst γ r₀ (t + 1) a = 0 := by
        rw [hstep_act a hsa, ha_rew]
        ring
      have hle := le_stateMaxReward hst (rbsSeq st P hst γ r₀ (t + 1)) a
      rwa [hsa, hnew0] at hle

/-- On a hierarchical MDP with `C = (Finset.univ.image cls).card` occupied hierarchy classes,
every state has maximum reward `0` after `t ≥ C` RB-S iterations. -/
theorem rbsSeq_stateMaxReward_eq_zero_of_isHierarchicalMDP (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (cls : S → ℕ) (hhier : IsHierarchicalMDP st P cls)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {t : ℕ} (ht : (Finset.univ.image cls).card ≤ t) (s : S) :
    stateMaxReward st hst (rbsSeq st P hst γ r₀ t) s = 0 :=
  rbsSeq_hier_rank_zero st P hst cls hhier hγ₀ hγ₁ hr₀ t s
    ((hierRank_lt_image_card cls s).trans_le ht)

/-- When `∀ s, cls s < C` on a hierarchical MDP, every state has maximum reward `0` after `t ≥ C`
RB-S iterations. -/
theorem rbsSeq_stateMaxReward_eq_zero_of_lt_card (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (cls : S → ℕ) (hhier : IsHierarchicalMDP st P cls)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {C : ℕ} (hC : ∀ s : S, cls s < C) {t : ℕ} (ht : C ≤ t) (s : S) :
    stateMaxReward st hst (rbsSeq st P hst γ r₀ t) s = 0 :=
  rbsSeq_hier_rank_zero st P hst cls hhier hγ₀ hγ₁ hr₀ t s
    ((hierRank_le_cls cls s).trans_lt ((hC s).trans_le ht))

/-- After `C = (Finset.univ.image cls).card` RB-S iterations on a hierarchical MDP, the RB-S
update vector vanishes identically. -/
theorem rbsDelta_rbsSeq_eq_zero_of_isHierarchicalMDP (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (cls : S → ℕ) (hhier : IsHierarchicalMDP st P cls)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {t : ℕ} (ht : (Finset.univ.image cls).card ≤ t) :
    rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t) = 0 := by
  ext s
  exact rbsDelta_eq_zero_of_stateMaxReward_eq_zero st P hst hγ₀ hγ₁
    (rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t)
    (rbsSeq_stateMaxReward_eq_zero_of_isHierarchicalMDP st P hst cls hhier hγ₀ hγ₁ hr₀ ht s)

/-- After `C = (Finset.univ.image cls).card` RB-S iterations on a hierarchical MDP, the
transformed MDP is normal (`optVal = 0`). -/
theorem isNormalMDP_rbsSeq_of_isHierarchicalMDP (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (cls : S → ℕ) (hhier : IsHierarchicalMDP st P cls)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {t : ℕ} (ht : (Finset.univ.image cls).card ≤ t) :
    IsNormalMDP st P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ := by
  rw [isNormalMDP_iff_forall_nonpos_and_exists_zero]
  refine ⟨rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t, fun s ↦ ?_⟩
  obtain ⟨a, hsa, ha⟩ := exists_action_stateMaxReward_eq hst (rbsSeq st P hst γ r₀ t) s
  rw [rbsSeq_stateMaxReward_eq_zero_of_isHierarchicalMDP st P hst cls hhier hγ₀ hγ₁ hr₀ ht s] at ha
  exact ⟨a, hsa, ha⟩

/-- After `C = (Finset.univ.image cls).card` RB-S iterations on a hierarchical MDP, the greedy
policy `rbsGreedyPolicy` is an exact optimal policy for `r₀`. -/
theorem isOptimalPolicy_rbsGreedyPolicy_of_isHierarchicalMDP (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (cls : S → ℕ) (hhier : IsHierarchicalMDP st P cls)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {t : ℕ} (ht : (Finset.univ.image cls).card ≤ t) :
    IsOptimalPolicy P r₀ hγ₀ hγ₁ (rbsGreedyPolicy st P hst γ r₀ t) := by
  have hnorm := isNormalMDP_rbsSeq_of_isHierarchicalMDP st P hst cls hhier hγ₀ hγ₁ hr₀ ht
  have hopt_t : IsOptimalPolicy P (rbsSeq st P hst γ r₀ t) hγ₀ hγ₁
      (rbsGreedyPolicy st P hst γ r₀ t) := by
    refine isOptimalPolicy_of_isNormalMDP_of_reward_eq_zero st P _ hst hγ₀ hγ₁ hnorm _ fun s ↦ ?_
    rw [rbsGreedyPolicy_reward_eq,
      rbsSeq_stateMaxReward_eq_zero_of_isHierarchicalMDP st P hst cls hhier hγ₀ hγ₁ hr₀ ht s]
  exact (isOptimalPolicy_rbsSeq_iff st P hst hγ₀ hγ₁ r₀ t _).mp hopt_t

end HierarchicalMDPs

end Papers.arxiv_2407_06712
