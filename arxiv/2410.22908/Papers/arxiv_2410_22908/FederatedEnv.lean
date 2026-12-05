module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.MDP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated MDP Heterogeneity, Performance-Difference Lemmas, and Regret Reduction

This module formalizes the heterogeneous federated MDP model (Assumptions A-1 and A-2),
Russo's performance-difference lemma and its TV/`ℓ₁` upper and lower bounds, the occupancy
measure heterogeneity bound, and the reduction from federated regret to common regret
(`arXiv:2410.22908`, Sections 3.2, 4, and Appendix E).

## Main definitions

* `FederatedMDP`: `M`-agent federated environment satisfying Assumptions A-1 (`assum:lhg1`)
  and A-2 (`assum:lhg2`).
* `FederatedMDP.agentMDP`, `FederatedMDP.commonMDP`: agent-specific and common MDPs.
* `FederatedMDP.federatedRegret`, `FederatedMDP.commonRegret`: federated and common regret.

## Main results

* `EpisodicMDP.performance_difference`: **Lemma E.8** (`lem:performance-difference-russo`).
* `EpisodicMDP.performance_difference_l1`, `EpisodicMDP.abs_performance_difference_tv`:
  **Corollary E.2** (`cor:performance-difference-tv`).
* `FederatedMDP.l1_kernel_diff_le_two_mul`, `FederatedMDP.tv_kernel_diff_le`: **Lemma E.1**
  (`lem:tvbound`, sharp repaired `2 ε_p` `ℓ₁` bound and `ε_p` TV bound), paired with
  `l1_kernel_diff_literal_counterexample`.
* `FederatedMDP.diff_occMeasure_le`: **Lemma E.2** (`lem:diff_stat_dist`).
* `exists_mdp_performance_difference_lb`: **Lemma E.9** (`lem:performance-difference-lb`).
* `FederatedMDP.federatedRegret_le_commonRegret_add`: federated-to-common regret reduction.
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators

namespace EpisodicMDP

variable {S A : Type*} [Fintype S] [Fintype A] {H : ℕ}

/-- **Lemma E.8 (`lem:performance-difference-russo`, Lemma 3 of Russo 2019)**:
Exact performance difference between two MDPs `M₁` and `M₂` under a shared deterministic
policy `π`. -/
theorem performance_difference (M₁ M₂ : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S) :
    M₁.valueFunc π 0 s₀ - M₂.valueFunc π 0 s₀ =
      ∑ h : Fin H, pmfExpect (M₁.stateDist π s₀ h.castSucc) (fun s ↦
        (M₁.reward h s (π h s) - M₂.reward h s (π h s)) +
          (pmfExpect (M₁.kernel h s (π h s)) (M₂.valueFunc π h.succ) -
           pmfExpect (M₂.kernel h s (π h s)) (M₂.valueFunc π h.succ))) := by
  refine M₁.telescope_stateDist π s₀
    (fun h s ↦ M₁.valueFunc π h s - M₂.valueFunc π h s)
    (fun h s ↦ (M₁.reward h s (π h s) - M₂.reward h s (π h s)) +
      (pmfExpect (M₁.kernel h s (π h s)) (M₂.valueFunc π h.succ) -
       pmfExpect (M₂.kernel h s (π h s)) (M₂.valueFunc π h.succ)))
    (fun s ↦ by simp)
    (fun h s ↦ ?_)
  rw [M₁.valueFunc_castSucc, M₂.valueFunc_castSucc, qFunc_eq_bellman, qFunc_eq_bellman,
    pmfExpect_sub]
  ring

/-- **Corollary E.1 (`cor:performance-difference-tv`)**:
Value difference bound from `ℓ₁`-distance of kernels, reward difference, and value bound `c`. -/
theorem performance_difference_l1 (M₁ M₂ : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    {ε_p ε_r c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ h s a, |M₁.reward h s a - M₂.reward h s a| ≤ ε_r)
    (hv2 : ∀ h s, |M₂.valueFunc π h s| ≤ c)
    (hp : ∀ h s a, pmfL1Dist (M₁.kernel h s a) (M₂.kernel h s a) ≤ ε_p) :
    M₁.valueFunc π 0 s₀ - M₂.valueFunc π 0 s₀ ≤ ε_p * c * H + ε_r * H := by
  rw [M₁.performance_difference M₂ π s₀]
  calc
    ∑ h : Fin H, pmfExpect (M₁.stateDist π s₀ h.castSucc) (fun s ↦
        (M₁.reward h s (π h s) - M₂.reward h s (π h s)) +
          (pmfExpect (M₁.kernel h s (π h s)) (M₂.valueFunc π h.succ) -
           pmfExpect (M₂.kernel h s (π h s)) (M₂.valueFunc π h.succ)))
        ≤ ∑ _h : Fin H, (ε_r + ε_p * c) := by
      refine Finset.sum_le_sum fun h _ ↦ pmfExpect_le_const _ fun s ↦ ?_
      have h1 : M₁.reward h s (π h s) - M₂.reward h s (π h s) ≤ ε_r :=
        (le_abs_self _).trans (hr h s (π h s))
      have h2 : pmfExpect (M₁.kernel h s (π h s)) (M₂.valueFunc π h.succ) -
          pmfExpect (M₂.kernel h s (π h s)) (M₂.valueFunc π h.succ) ≤ ε_p * c := by
        calc
          _ ≤ |pmfExpect (M₁.kernel h s (π h s)) (M₂.valueFunc π h.succ) -
                pmfExpect (M₂.kernel h s (π h s)) (M₂.valueFunc π h.succ)| := le_abs_self _
          _ ≤ pmfL1Dist (M₁.kernel h s (π h s)) (M₂.kernel h s (π h s)) * c :=
            abs_pmfExpect_sub_le_l1 _ _ _ (hv2 h.succ)
          _ ≤ ε_p * c := mul_le_mul_of_nonneg_right (hp h s (π h s)) hc
      linarith
    _ = ε_p * c * H + ε_r * H := by simp; ring

/-- Sharp TV-distance variant of Corollary E.1 for nonnegative value functions in `[0, c]`:
gives `|V^{(1),π}_1 - V^{(2),π}_1| ≤ ε_p * c * H + ε_r * H` when TV distance is `≤ ε_p`. -/
theorem abs_performance_difference_tv (M₁ M₂ : EpisodicMDP S A H) (π : Policy S A H) (s₀ : S)
    {ε_p ε_r c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ h s a, |M₁.reward h s a - M₂.reward h s a| ≤ ε_r)
    (hv1 : ∀ h s, M₁.valueFunc π h s ≤ c)
    (hv2 : ∀ h s, M₂.valueFunc π h s ≤ c)
    (hp : ∀ h s a, pmfTVDist (M₁.kernel h s a) (M₂.kernel h s a) ≤ ε_p) :
    |M₁.valueFunc π 0 s₀ - M₂.valueFunc π 0 s₀| ≤ ε_p * c * H + ε_r * H := by
  have hone : ∀ (N₁ N₂ : EpisodicMDP S A H),
      (∀ h s a, |N₁.reward h s a - N₂.reward h s a| ≤ ε_r) →
      (∀ h s, N₂.valueFunc π h s ≤ c) →
      (∀ h s a, pmfTVDist (N₁.kernel h s a) (N₂.kernel h s a) ≤ ε_p) →
      N₁.valueFunc π 0 s₀ - N₂.valueFunc π 0 s₀ ≤ ε_p * c * H + ε_r * H := by
    intro N₁ N₂ hr' hv2' hp'
    rw [N₁.performance_difference N₂ π s₀]
    calc
      ∑ h : Fin H, pmfExpect (N₁.stateDist π s₀ h.castSucc) (fun s ↦
          (N₁.reward h s (π h s) - N₂.reward h s (π h s)) +
            (pmfExpect (N₁.kernel h s (π h s)) (N₂.valueFunc π h.succ) -
             pmfExpect (N₂.kernel h s (π h s)) (N₂.valueFunc π h.succ)))
          ≤ ∑ _h : Fin H, (ε_r + ε_p * c) := by
        refine Finset.sum_le_sum fun h _ ↦ pmfExpect_le_const _ fun s ↦ ?_
        have h1 : N₁.reward h s (π h s) - N₂.reward h s (π h s) ≤ ε_r :=
          (le_abs_self _).trans (hr' h s (π h s))
        have h2 : pmfExpect (N₁.kernel h s (π h s)) (N₂.valueFunc π h.succ) -
            pmfExpect (N₂.kernel h s (π h s)) (N₂.valueFunc π h.succ) ≤ ε_p * c := by
          calc
            _ ≤ |pmfExpect (N₁.kernel h s (π h s)) (N₂.valueFunc π h.succ) -
                  pmfExpect (N₂.kernel h s (π h s)) (N₂.valueFunc π h.succ)| := le_abs_self _
            _ ≤ pmfTVDist (N₁.kernel h s (π h s)) (N₂.kernel h s (π h s)) * c :=
              abs_pmfExpect_sub_le_tv_of_mem_Icc _ _ _ (N₂.valueFunc_nonneg π h.succ) (hv2' h.succ)
            _ ≤ ε_p * c := mul_le_mul_of_nonneg_right (hp' h s (π h s)) hc
        linarith
      _ = ε_p * c * H + ε_r * H := by simp; ring
  rw [abs_le]
  refine ⟨?_, hone M₁ M₂ hr hv2 hp⟩
  have hrev := hone M₂ M₁ (fun h s a ↦ by simpa [abs_sub_comm] using hr h s a) hv1
    (fun h s a ↦ by simpa [pmfTVDist_comm] using hp h s a)
  linarith

end EpisodicMDP

/-! ### Federated MDP Model and Heterogeneity Assumptions A-1 and A-2 -/

/-- A federated episodic tabular RL environment with `M` agents satisfying
Assumptions A-1 (`assum:lhg1`) and A-2 (`assum:lhg2`). -/
@[ext]
structure FederatedMDP (S A : Type*) [Fintype S] [Fintype A] (H M : ℕ) where
  /-- Common transition kernel `P_h^c(· | s, a)`. -/
  commonKernel : Fin H → S → A → PMF S
  /-- Individual transition kernels `P_h^{ind, i}(· | s, a)`. -/
  indivKernel : Fin M → Fin H → S → A → PMF S
  /-- Kernel heterogeneity parameter `ε_p ∈ [0, 1)`. -/
  epsP : ℝ
  epsP_nonneg : 0 ≤ epsP
  epsP_lt_one : epsP < 1
  /-- Agent-specific deterministic rewards `r_h^i(s, a) ∈ [0, 1]`. -/
  agentReward : Fin M → Fin H → S → A → ℝ
  agentReward_nonneg : ∀ i h s a, 0 ≤ agentReward i h s a
  agentReward_le_one : ∀ i h s a, agentReward i h s a ≤ 1
  /-- Reward heterogeneity parameter `ε_r ∈ [0, 1)`. -/
  epsR : ℝ
  epsR_nonneg : 0 ≤ epsR
  epsR_lt_one : epsR < 1
  /-- Assumption A-2 (`assum:lhg2`): `|r_h^i(s, a) - r_h^j(s, a)| ≤ ε_r`. -/
  reward_heterogeneity : ∀ i j h s a, |agentReward i h s a - agentReward j h s a| ≤ epsR

namespace FederatedMDP

variable {S A : Type*} [Fintype S] [Fintype A] {H M : ℕ}

/-- Agent `i`'s transition kernel `P_h^i = (1 - ε_p) P_h^c + ε_p P_h^{ind, i}` (Assumption A-1). -/
noncomputable def agentKernel (E : FederatedMDP S A H M) (i : Fin M) (h : Fin H) (s : S) (a : A) :
    PMF S :=
  pmfMixture (E.commonKernel h s a) (E.indivKernel i h s a) E.epsP E.epsP_nonneg
    (le_of_lt E.epsP_lt_one)

/-- Pointwise mixture identity of Assumption A-1 (`assum:lhg1`). -/
theorem agentKernel_toReal (E : FederatedMDP S A H M) (i : Fin M) (h : Fin H) (s : S) (a : A)
    (s' : S) :
    (E.agentKernel i h s a s').toReal =
      (1 - E.epsP) * (E.commonKernel h s a s').toReal +
        E.epsP * (E.indivKernel i h s a s').toReal :=
  pmfMixture_toReal _ _ E.epsP_nonneg (le_of_lt E.epsP_lt_one) s'

/-- Agent `i`'s episodic MDP `M^i`. -/
noncomputable def agentMDP (E : FederatedMDP S A H M) (i : Fin M) : EpisodicMDP S A H where
  kernel := E.agentKernel i
  reward := E.agentReward i
  reward_nonneg := E.agentReward_nonneg i
  reward_le_one := E.agentReward_le_one i

@[simp]
theorem agentMDP_kernel (E : FederatedMDP S A H M) (i : Fin M) :
    (E.agentMDP i).kernel = E.agentKernel i := by rfl

@[simp]
theorem agentMDP_reward (E : FederatedMDP S A H M) (i : Fin M) :
    (E.agentMDP i).reward = E.agentReward i := by rfl

/-- Common reward `r_h^c(s, a) = (1 / M) ∑_{i=1}^M r_h^i(s, a)` (Eq. (16)). -/
noncomputable def commonReward (E : FederatedMDP S A H M) (h : Fin H) (s : S) (a : A) : ℝ :=
  (∑ i : Fin M, E.agentReward i h s a) / (M : ℝ)

/-- Common MDP `M^c` (Eq. (16)). -/
noncomputable def commonMDP (E : FederatedMDP S A H M) (hM : 0 < M) : EpisodicMDP S A H where
  kernel := E.commonKernel
  reward := E.commonReward
  reward_nonneg := fun h s a ↦
    div_nonneg (Finset.sum_nonneg fun i _ ↦ E.agentReward_nonneg i h s a) (Nat.cast_nonneg M)
  reward_le_one := fun h s a ↦ by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [commonReward, div_le_one hMpos]
    calc
      ∑ i : Fin M, E.agentReward i h s a ≤ ∑ _i : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ E.agentReward_le_one i h s a
      _ = (M : ℝ) := by simp

@[simp]
theorem commonMDP_kernel (E : FederatedMDP S A H M) (hM : 0 < M) :
    (E.commonMDP hM).kernel = E.commonKernel := by rfl

@[simp]
theorem commonMDP_reward (E : FederatedMDP S A H M) (hM : 0 < M) :
    (E.commonMDP hM).reward = E.commonReward := by rfl

/-- Distance between an agent's reward and the common reward is at most `ε_r`. -/
theorem abs_agentReward_sub_commonReward_le (E : FederatedMDP S A H M) (hM : 0 < M)
    (i : Fin M) (h : Fin H) (s : S) (a : A) :
    |E.agentReward i h s a - E.commonReward h s a| ≤ E.epsR := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrew : E.agentReward i h s a - E.commonReward h s a =
      (∑ j : Fin M, (E.agentReward i h s a - E.agentReward j h s a)) / (M : ℝ) := by
    rw [commonReward, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hMpos)]
  rw [hrew, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
  calc
    |∑ j : Fin M, (E.agentReward i h s a - E.agentReward j h s a)|
        ≤ ∑ j : Fin M, |E.agentReward i h s a - E.agentReward j h s a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin M, E.epsR := Finset.sum_le_sum fun j _ ↦ E.reward_heterogeneity i j h s a
    _ = E.epsR * (M : ℝ) := by simp [mul_comm]

/-- **Lemma E.1 (`lem:tvbound`, sharp repaired `ℓ₁`-norm bound)**:
Under Assumption A-1, `‖P_h^c(·|s,a) - P_h^i(·|s,a)‖₁ ≤ 2 ε_p`. -/
theorem l1_kernel_diff_le_two_mul (E : FederatedMDP S A H M) (i : Fin M) (h : Fin H)
    (s : S) (a : A) :
    pmfL1Dist (E.commonKernel h s a) (E.agentKernel i h s a) ≤ 2 * E.epsP := by
  have hterm : ∀ s' : S,
      |(E.commonKernel h s a s').toReal - (E.agentKernel i h s a s').toReal| =
        E.epsP * |(E.commonKernel h s a s').toReal - (E.indivKernel i h s a s').toReal| := by
    intro s'
    rw [E.agentKernel_toReal]
    have hdiff : (E.commonKernel h s a s').toReal -
        ((1 - E.epsP) * (E.commonKernel h s a s').toReal +
          E.epsP * (E.indivKernel i h s a s').toReal) =
        E.epsP * ((E.commonKernel h s a s').toReal - (E.indivKernel i h s a s').toReal) := by
      ring
    rw [hdiff, abs_mul, abs_of_nonneg E.epsP_nonneg]
  calc
    pmfL1Dist (E.commonKernel h s a) (E.agentKernel i h s a)
        = E.epsP * pmfL1Dist (E.commonKernel h s a) (E.indivKernel i h s a) := by
      simp [pmfL1Dist_eq_sum, hterm, Finset.mul_sum]
    _ ≤ E.epsP * 2 := mul_le_mul_of_nonneg_left (pmfL1Dist_le_two _ _) E.epsP_nonneg
    _ = 2 * E.epsP := mul_comm _ _

/-- **Lemma E.1 (`lem:tvbound`, TV-distance form)**:
Under Assumption A-1, `‖P_h^c(·|s,a) - P_h^i(·|s,a)‖_TV ≤ ε_p`. -/
theorem tv_kernel_diff_le (E : FederatedMDP S A H M) (i : Fin M) (h : Fin H)
    (s : S) (a : A) :
    pmfTVDist (E.commonKernel h s a) (E.agentKernel i h s a) ≤ E.epsP := by
  rw [pmfTVDist_eq_half_l1]
  linarith [E.l1_kernel_diff_le_two_mul i h s a]

/-- Pairwise TV distance between two agents' kernels is at most `ε_p` under Assumption A-1. -/
theorem tv_agentKernel_diff_le (E : FederatedMDP S A H M) (i j : Fin M) (h : Fin H)
    (s : S) (a : A) :
    pmfTVDist (E.agentKernel i h s a) (E.agentKernel j h s a) ≤ E.epsP := by
  have hterm : ∀ s' : S,
      |(E.agentKernel i h s a s').toReal - (E.agentKernel j h s a s').toReal| =
        E.epsP * |(E.indivKernel i h s a s').toReal - (E.indivKernel j h s a s').toReal| := by
    intro s'
    rw [E.agentKernel_toReal, E.agentKernel_toReal]
    have hdiff : ((1 - E.epsP) * (E.commonKernel h s a s').toReal +
          E.epsP * (E.indivKernel i h s a s').toReal) -
        ((1 - E.epsP) * (E.commonKernel h s a s').toReal +
          E.epsP * (E.indivKernel j h s a s').toReal) =
        E.epsP * ((E.indivKernel i h s a s').toReal - (E.indivKernel j h s a s').toReal) := by
      ring
    rw [hdiff, abs_mul, abs_of_nonneg E.epsP_nonneg]
  rw [pmfTVDist_eq_half_l1]
  have hl1 : pmfL1Dist (E.agentKernel i h s a) (E.agentKernel j h s a) ≤ 2 * E.epsP := by
    calc
      pmfL1Dist (E.agentKernel i h s a) (E.agentKernel j h s a)
          = E.epsP * pmfL1Dist (E.indivKernel i h s a) (E.indivKernel j h s a) := by
        simp [pmfL1Dist_eq_sum, hterm, Finset.mul_sum]
      _ ≤ E.epsP * 2 := mul_le_mul_of_nonneg_left (pmfL1Dist_le_two _ _) E.epsP_nonneg
      _ = 2 * E.epsP := mul_comm _ _
  linarith

/-- **Lemma E.2 (`lem:diff_stat_dist`)**:
For any policy `π`, starting state `s₀`, `(s, a, h)`, and agents `(i, j)`,
`|d_{s₀, h}^{i, π}(s, a) - d_{s₀, h}^{j, π}(s, a)| ≤ ε_p H`. -/
theorem diff_occMeasure_le (E : FederatedMDP S A H M) (π : Policy S A H) (s₀ : S)
    (h : Fin H) (s : S) (a : A) (i j : Fin M) :
    |(E.agentMDP i).occMeasure π s₀ h s a - (E.agentMDP j).occMeasure π s₀ h s a| ≤
      E.epsP * (H : ℝ) := by
  classical
  let indReward : Fin H → S → A → ℝ := fun h' s' a' ↦
    if h' = h ∧ s' = s ∧ a' = a then 1 else 0
  have hind0 : ∀ h' s' a', 0 ≤ indReward h' s' a' := fun h' s' a' ↦ by
    dsimp [indReward]; split_ifs <;> norm_num
  have hind1 : ∀ h' s' a', indReward h' s' a' ≤ 1 := fun h' s' a' ↦ by
    dsimp [indReward]; split_ifs <;> norm_num
  let M₁ : EpisodicMDP S A H := ⟨E.agentKernel i, indReward, hind0, hind1⟩
  let M₂ : EpisodicMDP S A H := ⟨E.agentKernel j, indReward, hind0, hind1⟩
  have hval_occ : ∀ (k : Fin M) (Mk : EpisodicMDP S A H),
      Mk.kernel = E.agentKernel k → Mk.reward = indReward →
      Mk.valueFunc π 0 s₀ = (E.agentMDP k).occMeasure π s₀ h s a := by
    intro k Mk hker hrew
    rw [Mk.valueFunc_zero_eq_trajExpect π s₀]
    have hsum :
        pmfExpect (Mk.trajPMF π s₀) (fun τ ↦ ∑ h' : Fin H, Mk.reward h' (τ h') (π h' (τ h'))) =
          ∑ h' : Fin H, pmfExpect (Mk.stateDist π s₀ h'.castSucc)
            (fun s' ↦ Mk.reward h' s' (π h' s')) := by
      simp only [pmfExpect_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      have hm := Mk.trajPMF_map_eval π s₀ h'
      have hex := pmfExpect_map (Mk.trajPMF π s₀) (fun τ ↦ τ h')
        (fun s' ↦ Mk.reward h' s' (π h' s'))
      rw [hm] at hex
      exact hex.symm
    rw [hsum, hrew]
    have hsingle : (∑ h' : Fin H, pmfExpect (Mk.stateDist π s₀ h'.castSucc)
        (fun s' ↦ indReward h' s' (π h' s'))) =
        pmfExpect (Mk.stateDist π s₀ h.castSucc) (fun s' ↦ indReward h s' (π h s')) := by
      refine Finset.sum_eq_single h (fun h' _ hne ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ h) hm)
      have hzero : (fun s' ↦ indReward h' s' (π h' s')) = fun _ ↦ 0 := by
        ext s'; simp [indReward, hne]
      rw [hzero, pmfExpect_const]
    rw [hsingle]
    have hsd : Mk.stateDist π s₀ h.castSucc = (E.agentMDP k).stateDist π s₀ h.castSucc :=
      EpisodicMDP.stateDist_congr_kernel hker π s₀ h.castSucc
    rw [hsd, pmfExpect_eq_sum]
    rw [Finset.sum_eq_single s]
    · by_cases ha : a = π h s
      · rw [(E.agentMDP k).occMeasure_eq_of_eq π s₀ h s a ha]
        simp [indReward, ha]
      · rw [(E.agentMDP k).occMeasure_eq_zero_of_ne π s₀ h s a ha]
        have hne : π h s ≠ a := Ne.symm ha
        simp [indReward, hne]
    · intro s' _ hne; simp [indReward, hne]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  have hv1 : M₁.valueFunc π 0 s₀ = (E.agentMDP i).occMeasure π s₀ h s a :=
    hval_occ i M₁ rfl rfl
  have hv2 : M₂.valueFunc π 0 s₀ = (E.agentMDP j).occMeasure π s₀ h s a :=
    hval_occ j M₂ rfl rfl
  have hv_le_one : ∀ (N : EpisodicMDP S A H), N.reward = indReward →
      ∀ (h' : Fin (H + 1)) (s' : S), N.valueFunc π h' s' ≤ 1 := by
    intro N hrew h' s'
    have haux : ∀ (k : Fin (H + 1)) (x : S),
        N.valueFunc π k x ≤ if k.1 ≤ h.1 then 1 else 0 := by
      refine Fin.reverseInduction ?_ ?_
      · intro x
        rw [N.valueFunc_last]
        split_ifs <;> norm_num
      · intro j ih x
        rw [N.valueFunc_castSucc, N.qFunc_eq_bellman, hrew]
        by_cases hstep : j = h
        · subst hstep
          have hnot : ¬ (j.succ.1 ≤ j.1) := by simp
          have hle_ind : indReward j x (π j x) ≤ 1 := hind1 _ _ _
          have hex : pmfExpect (N.kernel j x (π j x)) (N.valueFunc π j.succ) ≤ 0 :=
            pmfExpect_le_const _ fun y ↦ by simpa [hnot] using ih y
          have hcond : j.castSucc.1 ≤ j.1 := by simp
          simp only [hcond, ↓reduceIte]
          linarith
        · have hzero : indReward j x (π j x) = 0 := by simp [indReward, hstep]
          rw [hzero, zero_add]
          have hiff : (j.succ.1 ≤ h.1) ↔ (j.castSucc.1 ≤ h.1) := by
            simp only [Fin.val_succ, Fin.val_castSucc]
            have hne : j.1 ≠ h.1 := fun heq ↦ hstep (Fin.ext heq)
            omega
          refine pmfExpect_le_const _ fun y ↦ ?_
          have hy := ih y
          by_cases hj : j.castSucc.1 ≤ h.1
          · have hj' : j.succ.1 ≤ h.1 := hiff.mpr hj
            simp only [hj, hj', ↓reduceIte] at hy ⊢
            exact hy
          · have hj' : ¬ (j.succ.1 ≤ h.1) := fun hc ↦ hj (hiff.mp hc)
            simp only [hj, hj', ↓reduceIte] at hy ⊢
            exact hy
    exact (haux h' s').trans (by split_ifs <;> norm_num)
  rw [← hv1, ← hv2]
  have hres := EpisodicMDP.abs_performance_difference_tv M₁ M₂ π s₀
    (ε_p := E.epsP) (ε_r := 0) (c := 1) zero_le_one
    (fun h' s' a' ↦ by simp [M₁, M₂])
    (hv_le_one M₁ rfl) (hv_le_one M₂ rfl)
    (fun h' s' a' ↦ E.tv_agentKernel_diff_le i j h' s' a')
  simpa using hres

/-- Value difference between agent `i`'s MDP and the common MDP is at most
`ε_p H² + ε_r H`. -/
theorem abs_agentValue_sub_commonValue_le (E : FederatedMDP S A H M) (hM : 0 < M)
    (i : Fin M) (π : Policy S A H) (s₀ : S) :
    |(E.agentMDP i).valueFunc π 0 s₀ - (E.commonMDP hM).valueFunc π 0 s₀| ≤
      E.epsP * (H : ℝ) ^ 2 + E.epsR * (H : ℝ) := by
  have h := EpisodicMDP.abs_performance_difference_tv (E.agentMDP i) (E.commonMDP hM) π s₀
    (ε_p := E.epsP) (ε_r := E.epsR) (c := (H : ℝ)) (Nat.cast_nonneg H)
    (fun h' s' a' ↦ E.abs_agentReward_sub_commonReward_le hM i h' s' a')
    (fun h' s' ↦ (E.agentMDP i).valueFunc_le_horizon π h' s')
    (fun h' s' ↦ (E.commonMDP hM).valueFunc_le_horizon π h' s')
    (fun h' s' a' ↦ by
      rw [pmfTVDist_comm]
      exact E.tv_kernel_diff_le i h' s' a')
  linarith [sq (H : ℝ)]

/-- Federated regret `R(T)` of a policy sequence `{π_t}` with initial states `{s_{t,1}^i}`
(Eq. (5)). -/
noncomputable def federatedRegret (E : FederatedMDP S A H M) (T : ℕ)
    (sInit : Fin T → Fin M → S) (πSeq : Fin T → Policy S A H) : ℝ :=
  sSup (Set.range fun π : Policy S A H ↦
    (∑ i : Fin M, ∑ t : Fin T,
      ((E.agentMDP i).valueFunc π 0 (sInit t i) -
       (E.agentMDP i).valueFunc (πSeq t) 0 (sInit t i))) / (M : ℝ))

/-- Common regret `R^c(T)` in the common MDP `M^c` (Eq. (17)). -/
noncomputable def commonRegret [Nonempty A] (E : FederatedMDP S A H M) (hM : 0 < M) (T : ℕ)
    (sInit : Fin T → Fin M → S) (πSeq : Fin T → Policy S A H) : ℝ :=
  (∑ t : Fin T, ∑ i : Fin M,
    ((E.commonMDP hM).optValueFunc 0 (sInit t i) -
     (E.commonMDP hM).valueFunc (πSeq t) 0 (sInit t i))) / (M : ℝ)

theorem commonRegret_eq [Nonempty A] (E : FederatedMDP S A H M) (hM : 0 < M) (T : ℕ)
    (sInit : Fin T → Fin M → S) (πSeq : Fin T → Policy S A H) :
    E.commonRegret hM T sInit πSeq =
      (∑ t : Fin T, ∑ i : Fin M,
        ((E.commonMDP hM).optValueFunc 0 (sInit t i) -
         (E.commonMDP hM).valueFunc (πSeq t) 0 (sInit t i))) / (M : ℝ) := by
  unfold commonRegret; rfl

/-- Reduction of federated regret to common regret (Section 4 proof sketch & Appendix D.3):
`R(T) ≤ R^c(T) + 2 T ε_p H² + 2 T ε_r H`. -/
theorem federatedRegret_le_commonRegret_add [Nonempty A] (E : FederatedMDP S A H M) (hM : 0 < M)
    (T : ℕ) (sInit : Fin T → Fin M → S) (πSeq : Fin T → Policy S A H) :
    E.federatedRegret T sInit πSeq ≤
      E.commonRegret hM T sInit πSeq +
        2 * (T : ℝ) * E.epsP * (H : ℝ) ^ 2 + 2 * (T : ℝ) * E.epsR * (H : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold federatedRegret commonRegret
  have hne : (Set.range fun π : Policy S A H ↦
      (∑ i : Fin M, ∑ t : Fin T,
        ((E.agentMDP i).valueFunc π 0 (sInit t i) -
         (E.agentMDP i).valueFunc (πSeq t) 0 (sInit t i))) / (M : ℝ)).Nonempty :=
    ⟨_, ⟨fun _ _ ↦ Classical.arbitrary A, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨π, rfl⟩
  dsimp only
  rw [Finset.sum_comm]
  have hterm : ∀ (t : Fin T) (i : Fin M),
      (E.agentMDP i).valueFunc π 0 (sInit t i) -
        (E.agentMDP i).valueFunc (πSeq t) 0 (sInit t i) ≤
      ((E.commonMDP hM).optValueFunc 0 (sInit t i) -
        (E.commonMDP hM).valueFunc (πSeq t) 0 (sInit t i)) +
        (2 * E.epsP * (H : ℝ) ^ 2 + 2 * E.epsR * (H : ℝ)) := by
    intro t i
    have h1 := (abs_le.mp (E.abs_agentValue_sub_commonValue_le hM i π (sInit t i))).2
    have h2 := (abs_le.mp (E.abs_agentValue_sub_commonValue_le hM i (πSeq t) (sInit t i))).1
    have hopt := (E.commonMDP hM).valueFunc_le_optValueFunc π 0 (sInit t i)
    linarith
  have hsum :
      ∑ t : Fin T, ∑ i : Fin M,
        ((E.agentMDP i).valueFunc π 0 (sInit t i) -
          (E.agentMDP i).valueFunc (πSeq t) 0 (sInit t i)) ≤
      (∑ t : Fin T, ∑ i : Fin M,
        ((E.commonMDP hM).optValueFunc 0 (sInit t i) -
          (E.commonMDP hM).valueFunc (πSeq t) 0 (sInit t i))) +
      (T : ℝ) * (M : ℝ) * (2 * E.epsP * (H : ℝ) ^ 2 + 2 * E.epsR * (H : ℝ)) := by
    calc
      ∑ t : Fin T, ∑ i : Fin M,
          ((E.agentMDP i).valueFunc π 0 (sInit t i) -
            (E.agentMDP i).valueFunc (πSeq t) 0 (sInit t i))
          ≤ ∑ t : Fin T, ∑ i : Fin M,
              (((E.commonMDP hM).optValueFunc 0 (sInit t i) -
                (E.commonMDP hM).valueFunc (πSeq t) 0 (sInit t i)) +
                (2 * E.epsP * (H : ℝ) ^ 2 + 2 * E.epsR * (H : ℝ))) :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hterm t i
      _ = (∑ t : Fin T, ∑ i : Fin M,
            ((E.commonMDP hM).optValueFunc 0 (sInit t i) -
              (E.commonMDP hM).valueFunc (πSeq t) 0 (sInit t i))) +
          (T : ℝ) * (M : ℝ) * (2 * E.epsP * (H : ℝ) ^ 2 + 2 * E.epsR * (H : ℝ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hMpos)
  rw [add_div] at hdiv
  have hcancel : (T : ℝ) * (M : ℝ) * (2 * E.epsP * (H : ℝ) ^ 2 + 2 * E.epsR * (H : ℝ)) / (M : ℝ) =
      2 * (T : ℝ) * E.epsP * (H : ℝ) ^ 2 + 2 * (T : ℝ) * E.epsR * (H : ℝ) := by
    field_simp [ne_of_gt hMpos]
  linarith

end FederatedMDP

/-! ### Lower Bound Lemma (Lemma E.9) and Lemma E.1 Counterexample -/

/-- Auxiliary polynomial lower bound `(1 - x)^H ≥ 1 - H x + (1/3) H (H - 1) x²` for `H ≥ 2`
and `0 ≤ x ≤ 1 / H`. -/
private theorem one_sub_pow_ge_quad :
    ∀ (H : ℕ), 2 ≤ H → ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / (H : ℝ) →
      1 - (H : ℝ) * x + (H : ℝ) * ((H : ℝ) - 1) / 3 * x ^ 2 ≤ (1 - x) ^ H := by
  intro H hH
  induction H with
  | zero => omega
  | succ k ih =>
    intro x hx0 hxk
    by_cases hk : k = 1
    · subst hk
      have hsq : (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 := by ring
      rw [hsq]
      nlinarith [sq_nonneg x]
    · have hk2 : 2 ≤ k := by omega
      have hxk' : x ≤ 1 / (k : ℝ) := by
        refine hxk.trans ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        exact one_div_le_one_div_of_le hkpos (by exact_mod_cast Nat.le_succ k)
      have hih := ih hk2 hx0 hxk'
      have hx1 : 0 ≤ 1 - x := by
        have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast Nat.succ_pos k
        linarith
      have hmul := mul_le_mul_of_nonneg_left hih hx1
      rw [← pow_succ'] at hmul
      refine le_trans ?_ hmul
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_factor : (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 3 * (1 - x) -
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 3 ≥ 0 := by
        have h1subx : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 - x := by
          have : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hk1pos]
            push_cast; ring
          linarith
        have hnonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 3 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith
        have hstep := mul_le_mul_of_nonneg_left h1subx hnonneg
        have halg : (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 3 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) -
            ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 3 =
            (2 * (k : ℝ)) / (3 * ((k + 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hk1pos]
          push_cast; ring
        have hpos : 0 ≤ (2 * (k : ℝ)) / (3 * ((k + 1 : ℕ) : ℝ)) := by positivity
        linarith
      have hexpand :
          (1 - x) * (1 - (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 3 * x ^ 2) -
          (1 - ((k + 1 : ℕ) : ℝ) * x +
            ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 3 * x ^ 2) =
          x ^ 2 * ((k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 3 * (1 - x) -
            ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 3) := by
        push_cast; ring
      nlinarith [sq_nonneg x]

/-- **Lemma E.9 (`lem:performance-difference-lb`)**:
For every horizon `H ≥ 2` and `0 < ε_p < 2 / H`, there exist two MDPs `M₁, M₂` on `Bool` states
and `Unit` action with the same rewards, `‖P_h^1 - P_h^2‖₁ ≤ ε_p`, and a policy `π` such that
`V_1^{1, π}(true) - V_1^{2, π}(true) ≥ (1 / 12) ε_p H²`. -/
theorem exists_mdp_performance_difference_lb {H : ℕ} (hH : 2 ≤ H)
    {ε_p : ℝ} (hε0 : 0 < ε_p) (hεH : ε_p < 2 / (H : ℝ)) :
    ∃ (M₁ M₂ : EpisodicMDP Bool Unit H) (π : Policy Bool Unit H),
      M₁.reward = M₂.reward ∧
      (∀ h s a, pmfL1Dist (M₁.kernel h s a) (M₂.kernel h s a) ≤ ε_p) ∧
      (1 / 12 : ℝ) * ε_p * (H : ℝ) ^ 2 ≤
        M₁.valueFunc π 0 true - M₂.valueFunc π 0 true := by
  let p : ℝ := ε_p / 2
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hpH : p < 1 / (H : ℝ) := by
    have hhalf : (2 / (H : ℝ)) / 2 = 1 / (H : ℝ) := by ring
    dsimp [p]; linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : p ≤ 1 := by
    have h1 : (1 : ℝ) / (H : ℝ) ≤ 1 := by
      rw [div_le_one hHpos]; exact_mod_cast (show 1 ≤ H by omega)
    linarith
  let rew : Fin H → Bool → Unit → ℝ := fun _ s _ ↦ if s then 1 else 0
  have hrew0 : ∀ h s a, 0 ≤ rew h s a := fun _ s _ ↦ by dsimp [rew]; split_ifs <;> norm_num
  have hrew1 : ∀ h s a, rew h s a ≤ 1 := fun _ s _ ↦ by dsimp [rew]; split_ifs <;> norm_num
  let k₁ : Fin H → Bool → Unit → PMF Bool := fun _ s _ ↦ PMF.pure s
  let k₂ : Fin H → Bool → Unit → PMF Bool := fun _ s _ ↦
    if s then pmfMixture (PMF.pure true) (PMF.pure false) p (le_of_lt hp0) hp1
    else PMF.pure false
  let M₁ : EpisodicMDP Bool Unit H := ⟨k₁, rew, hrew0, hrew1⟩
  let M₂ : EpisodicMDP Bool Unit H := ⟨k₂, rew, hrew0, hrew1⟩
  let π : Policy Bool Unit H := fun _ _ ↦ ()
  refine ⟨M₁, M₂, π, rfl, ?_, ?_⟩
  · intro h s a
    cases s with
    | false =>
      simp [M₁, M₂, k₁, k₂, le_of_lt hε0]
    | true =>
      have htr : (k₂ h true a true).toReal = 1 - p := by
        simpa [k₂, PMF.pure_apply] using
          pmfMixture_toReal (PMF.pure true) (PMF.pure false) (le_of_lt hp0) hp1 true
      have hfa : (k₂ h true a false).toReal = p := by
        simpa [k₂, PMF.pure_apply] using
          pmfMixture_toReal (PMF.pure true) (PMF.pure false) (le_of_lt hp0) hp1 false
      have h1t : (k₁ h true a true).toReal = 1 := by simp [k₁, PMF.pure_apply]
      have h1f : (k₁ h true a false).toReal = 0 := by simp [k₁, PMF.pure_apply]
      simp only [M₁, M₂, pmfL1Dist_eq_sum, Fintype.sum_bool, h1t, h1f, htr, hfa]
      rw [show (1 : ℝ) - (1 - p) = p by ring, zero_sub, abs_neg, abs_of_pos hp0]
      dsimp [p]; linarith
  · have hv1 : ∀ (h : Fin (H + 1)), M₁.valueFunc π h true = ((H - h.1 : ℕ) : ℝ) := by
      refine Fin.reverseInduction ?_ ?_
      · simp
      · intro j ih
        rw [M₁.valueFunc_castSucc, M₁.qFunc_eq_bellman]
        simp only [M₁, k₁, rew, ↓reduceIte, pmfExpect_pure, ih, Fin.val_succ, Fin.val_castSucc]
        have hsub : H - j.1 = (H - (j.1 + 1)) + 1 := by omega
        rw [hsub]; push_cast; ring
    have hv2_false : ∀ (h : Fin (H + 1)), M₂.valueFunc π h false = 0 := by
      refine Fin.reverseInduction ?_ ?_
      · simp
      · intro j ih
        rw [M₂.valueFunc_castSucc, M₂.qFunc_eq_bellman]
        simp only [M₂, k₂, rew, Bool.false_eq_true, ↓reduceIte, pmfExpect_pure, ih, add_zero]
    have hv2_true : ∀ (h : Fin (H + 1)),
        M₂.valueFunc π h true = (1 - (1 - p) ^ (H - h.1)) / p := by
      refine Fin.reverseInduction ?_ ?_
      · simp
      · intro j ih
        rw [M₂.valueFunc_castSucc, M₂.qFunc_eq_bellman]
        have htr : (k₂ j true () true).toReal = 1 - p := by
          simpa [k₂, PMF.pure_apply] using
            pmfMixture_toReal (PMF.pure true) (PMF.pure false) (le_of_lt hp0) hp1 true
        have hfa : (k₂ j true () false).toReal = p := by
          simpa [k₂, PMF.pure_apply] using
            pmfMixture_toReal (PMF.pure true) (PMF.pure false) (le_of_lt hp0) hp1 false
        have hex : pmfExpect (M₂.kernel j true (π j true)) (M₂.valueFunc π j.succ) =
            (1 - p) * ((1 - (1 - p) ^ (H - (j.1 + 1))) / p) := by
          simp only [pmfExpect_eq_sum, Fintype.sum_bool, M₂, π, htr, hfa, hv2_false j.succ, ih,
            Fin.val_succ, mul_zero, add_zero]
        rw [hex]
        have hr1 : M₂.reward j true (π j true) = 1 := rfl
        have hsub : H - j.castSucc.1 = (H - (j.1 + 1)) + 1 := by
          rw [Fin.val_castSucc]; omega
        rw [hr1, hsub]
        field_simp [ne_of_gt hp0]
        ring
    have hV1 : M₁.valueFunc π 0 true = (H : ℝ) := by simpa using hv1 0
    have hV2 : M₂.valueFunc π 0 true = (1 - (1 - p) ^ H) / p := by simpa using hv2_true 0
    rw [hV1, hV2]
    have hquad := one_sub_pow_ge_quad H hH (le_of_lt hp0) (le_of_lt hpH)
    have hnum : (H : ℝ) * ((H : ℝ) - 1) / 3 * p ^ 2 ≤ (H : ℝ) * p - 1 + (1 - p) ^ H := by
      linarith
    have hdiv : (H : ℝ) * ((H : ℝ) - 1) / 3 * p ≤ (H : ℝ) - (1 - (1 - p) ^ H) / p := by
      have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hp0)
      have hl : (H : ℝ) * ((H : ℝ) - 1) / 3 * p ^ 2 / p = (H : ℝ) * ((H : ℝ) - 1) / 3 * p := by
        field_simp [ne_of_gt hp0]
      have hr : ((H : ℝ) * p - 1 + (1 - p) ^ H) / p = (H : ℝ) - (1 - (1 - p) ^ H) / p := by
        field_simp [ne_of_gt hp0]; ring
      linarith
    have hH2 : (H : ℝ) / 2 ≤ (H : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith
    have hfinal : (1 / 12 : ℝ) * ε_p * (H : ℝ) ^ 2 ≤ (H : ℝ) * ((H : ℝ) - 1) / 3 * p := by
      have hstep : (H : ℝ) * ((H : ℝ) / 2) ≤ (H : ℝ) * ((H : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hH2 (le_of_lt hHpos)
      have hstep2 := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ p / 3)
      have hl : (H : ℝ) * ((H : ℝ) / 2) * (p / 3) = (1 / 12 : ℝ) * ε_p * (H : ℝ) ^ 2 := by
        dsimp [p]; ring
      have hr : (H : ℝ) * ((H : ℝ) - 1) * (p / 3) = (H : ℝ) * ((H : ℝ) - 1) / 3 * p := by ring
      linarith
    exact hfinal.trans hdiv

/-- **Formalization Note Counterexample (Lemma E.1 `lem:tvbound`)**:
There exists a federated MDP satisfying Assumption A-1 with `ε_p = 1 / 2` such that the literal
`ℓ₁`-norm `‖P^c - P^i‖₁` equals `2 ε_p = 1 > ε_p`. -/
theorem l1_kernel_diff_literal_counterexample :
    ∃ (E : FederatedMDP Bool Unit 1 1),
      E.epsP = 1 / 2 ∧
      E.epsP < pmfL1Dist (E.commonKernel 0 true ()) (E.agentKernel 0 0 true ()) := by
  let E : FederatedMDP Bool Unit 1 1 :=
    { commonKernel := fun _ _ _ ↦ PMF.pure true
      indivKernel := fun _ _ _ _ ↦ PMF.pure false
      epsP := 1 / 2
      epsP_nonneg := by norm_num
      epsP_lt_one := by norm_num
      agentReward := fun _ _ _ _ ↦ 0
      agentReward_nonneg := fun _ _ _ _ ↦ le_rfl
      agentReward_le_one := fun _ _ _ _ ↦ by norm_num
      epsR := 0
      epsR_nonneg := le_rfl
      epsR_lt_one := by norm_num
      reward_heterogeneity := fun _ _ _ _ _ ↦ by norm_num }
  refine ⟨E, rfl, ?_⟩
  have htr : (E.agentKernel 0 0 true () true).toReal = 1 / 2 := by
    rw [E.agentKernel_toReal]; simp [E, PMF.pure_apply]; norm_num
  have hfa : (E.agentKernel 0 0 true () false).toReal = 1 / 2 := by
    rw [E.agentKernel_toReal]; simp [E, PMF.pure_apply]
  have hct : (E.commonKernel 0 true () true).toReal = 1 := by simp [E, PMF.pure_apply]
  have hcf : (E.commonKernel 0 true () false).toReal = 0 := by simp [E, PMF.pure_apply]
  simp only [pmfL1Dist_eq_sum, Fintype.sum_bool, hct, hcf, htr, hfa]
  change (1 / 2 : ℝ) < |1 - 1 / 2| + |0 - 1 / 2|
  norm_num

end Papers.arxiv_2410_22908
